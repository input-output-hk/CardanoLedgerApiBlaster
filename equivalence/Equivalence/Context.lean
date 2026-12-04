import Equivalence.ContextSyntax
import Equivalence.Ledger

/-!
Builds raw Plutus Data encodings for V3 spending contexts and transaction fields.
Provides address, value, interval, input and output constructors for context profiles.
Unpacks the shared spending frame and supplies a concrete ledger-model-valid example.
-/

namespace Equivalence.Context

open CardanoLedgerApi
open CardanoLedgerApi.IsData.Class (toTerm)
open PlutusCore.Data (Data)
open PlutusCore.ByteString (ByteString)
open PlutusCore.UPLC.Term (Term Program)

def pubKeyAddress (key : ByteString) : Data :=
  .Constr 0 [.Constr 0 [.B key], .Constr 1 []]

def scriptAddress (hash : ByteString) : Data :=
  .Constr 0 [.Constr 1 [.B hash], .Constr 1 []]

def outputReference (txId : ByteString) (index : Int := 0) : Data :=
  .Constr 0 [.B txId, .I index]

/-- V3 output encoding; values and reference scripts retain arbitrary raw Data.
    A supplied datum is inline; absence uses the no-datum constructor. -/
def txOutput (address value : Data) (datum : Option Data := none)
    (referenceScript : Data := .Constr 1 []) : Data :=
  .Constr 0 [address, value, match datum with
    | some d => .Constr 2 [d]
    | none => .Constr 0 [], referenceScript]

def txInput (reference output : Data) : Data := .Constr 0 [reference, output]

def lovelace (quantity : Int) : Data := .Map [(.B "", .Map [(.B "", .I quantity)])]

/-- The unused redeemer entries form a tail after the current spending entry.
    Validity auditing checks uniqueness and ordering of the resulting map. -/
def withSpendingRedeemer (reference redeemer txInfo : Data) : Data :=
  match txInfo with
  | .Constr tag fields => .Constr tag (fields.modify 9 fun entries =>
      match entries with
      | .Map entries =>
        let purpose := Data.Constr 1 [reference]
        .Map ((purpose, redeemer) :: entries)
      | other => other)
  | other => other

/-- V3 spending ScriptContext, with a present spending datum. -/
def spendingContext (txInfo redeemer reference datum : Data) : Data :=
  .Constr 0 [withSpendingRedeemer reference redeemer txInfo, redeemer,
    .Constr 1 [reference, .Constr 0 [datum]]]

def spendingRedeemerEntry (reference redeemer : Data) : Data × Data :=
  (.Constr 1 [reference], redeemer)

private def singleRedeemerContext (txInfo redeemer purpose : Data) : Data :=
  let tx := match txInfo with
    | .Constr tag fields => .Constr tag (fields.set 9 (.Map [(purpose, redeemer)]))
    | other => other
  .Constr 0 [tx, redeemer, purpose]

def mintingContext (txInfo redeemer : Data) (currencySymbol : ByteString) : Data :=
  singleRedeemerContext txInfo redeemer (.Constr 0 [.B currencySymbol])

def mintValue (currencySymbol token : ByteString) (quantity : Int) : Data :=
  .Map [(.B currencySymbol, .Map [(.B token, .I quantity)])]

def withdrawalContext (txInfo redeemer credential : Data) : Data :=
  singleRedeemerContext txInfo redeemer (.Constr 2 [credential])

/-- Add entries before the current spending entry in an encoded context. -/
def prependEarlierRedeemers (raw : Data) (earlier : List (Data × Data)) : Data :=
  match raw with
  | .Constr tag (.Constr txTag fields :: rest) =>
    .Constr tag (.Constr txTag (fields.modify 9 fun
      | .Map entries => .Map (earlier ++ entries)
      | other => other) :: rest)
  | other => other

/-- Ledger-shaped finite, inclusive lower and exclusive upper interval bounds. -/
def range (lower upper : Int) : Data := .Constr 0 [
  .Constr 0 [.Constr 1 [.I lower], .Constr 1 []],
  .Constr 0 [.Constr 1 [.I upper], .Constr 0 []]]

/-- Unrestricted unused fields for raw-context exploration. Defaults reproduce
    the minimal context; arbitrary Data need not have ledger encodings. -/
structure RawUnusedTxInfo where
  referenceInputs : Data := .List []
  outputs : Data := .List []
  fee : Data := .I 0
  mint : Data := .Map []
  certificates : Data := .List []
  withdrawals : Data := .Map []
  redeemers : Data := .Map []
  datums : Data := .Map []
  txId : Data := .B "tx"
  votes : Data := .Map []
  proposals : Data := .List []
  treasury : Data := .Constr 1 []
  donation : Data := .Constr 1 []

/-- V3 TxInfo field order shared by the context domains. -/
def RawUnusedTxInfo.txInfo (unused : RawUnusedTxInfo) (inputs signatories : List Data)
    (lower upper : Int) : Data :=
  context_tx_info% unused inputs unused.outputs signatories (range lower upper)

/-- Common decoded frame for the structured V3 spending profiles.
    Profile-specific input/output shapes and bounds are checked separately. -/
structure SpendingFrame where
  inputs : List Data
  outputs : List Data
  signers : List Data
  validRange : Data
  reference : Data
  datum : Data
  redeemer : Data
  unused : RawUnusedTxInfo
  earlierRedeemers : List (Data × Data)

/-- Transform the typed ledger context before encoding NEW's arguments. -/
abbrev Converter := Ledger.ScriptContext → Ledger.ScriptContext

/-- Encode the transformed context so kernel reduction can pass it to native replay. -/
def convertedContextData (convert : Converter) (raw : Data) : Option Data :=
  (Ledger.decode raw).map (CardanoLedgerApi.IsData.Class.IsData.toData ∘ convert)

/-- Change the current redeemer and its corresponding transaction map entry. -/
def mapRedeemer (f : Data → Data) (ctx : Ledger.ScriptContext) : Ledger.ScriptContext :=
  let purpose := ctx.scriptContextScriptInfo.toScriptPurpose
  let redeemer := f ctx.scriptContextRedeemer
  let tx := ctx.scriptContextTxInfo
  -- Ledger-valid keys are unique. Reuse the tail after the current entry.
  let rec replace : V3.Contexts.RedeemerMap → V3.Contexts.RedeemerMap
    | [] => []
    | entry :: rest =>
      if entry.1 == purpose then (entry.1, redeemer) :: rest
      else entry :: replace rest
  { ctx with
    scriptContextRedeemer := redeemer
    scriptContextTxInfo := { tx with txInfoRedeemers := replace tx.txInfoRedeemers } }

/-- Change the current spending datum and store it inline on the spent input. -/
def mapDatum (f : Data → Data) (ctx : Ledger.ScriptContext) : Ledger.ScriptContext :=
  match ctx.scriptContextScriptInfo with
  | .SpendingScript reference (some datum) =>
    let datum := f datum
    let tx := ctx.scriptContextTxInfo
    let inputs := tx.txInfoInputs.map fun input =>
      if input.txInInfoOutRef == reference then
        let resolved := { input.txInInfoResolved with txOutDatum := .OutputDatum datum }
        { input with txInInfoResolved := resolved }
      else input
    { ctx with
      scriptContextScriptInfo := .SpendingScript reference (some datum)
      scriptContextTxInfo := { tx with txInfoInputs := inputs } }
  | _ => ctx

/-- Split the redeemer map at the current entry, preserving both sides.
    Preserve malformed non-map fields, as spendingContext does. -/
def unpackSpendingContext : Data → Option SpendingFrame
  | .Constr 0 [.Constr 0 [.List inputs, referenceInputs, .List outputs, fee, mint,
      certificates, withdrawals, validRange, .List signers, redeemers, datums,
      txId, votes, proposals, treasury, donation], redeemer,
      .Constr 1 [reference, .Constr 0 [datum]]] => do
    let (earlierRedeemers, redeemers) ← match redeemers with
      | .Map entries => do
        let (earlier, currentAndLater) := entries.span (fun (purpose, _) => purpose != .Constr 1 [reference])
        let (_, value) :: later := currentAndLater | none
        if value == redeemer then some (earlier, .Map later) else none
      | raw => some ([], raw)
    return {
      inputs := inputs, outputs := outputs, signers := signers, validRange := validRange
      reference := reference, datum := datum, redeemer := redeemer, earlierRedeemers := earlierRedeemers
      unused := {
        referenceInputs := referenceInputs, fee := fee, mint := mint
        certificates := certificates, withdrawals := withdrawals, redeemers := redeemers
        datums := datums, txId := txId, votes := votes, proposals := proposals
        treasury := treasury, donation := donation } }
  | _ => none

/-- The initial common spending domain leaves these auxiliary fields empty.
    The current and earlier spending redeemers are carried separately. -/
def RawUnusedTxInfo.sharedDefaults : RawUnusedTxInfo := {}

private def v2Reference : Data → Option Data
  | .Constr 0 [.B txId, .I index] => some (.Constr 0 [.Constr 0 [.B txId], .I index])
  | _ => none

private def v2Input : Data → Option Data
  | .Constr 0 [reference, output] => do
    return txInput (← v2Reference reference) output
  | _ => none

private def v2Redeemer : Data × Data → Option (Data × Data)
  | (.Constr 1 [reference], value) => do
    return (.Constr 1 [← v2Reference reference], value)
  | _ => none

private def encodeV2TxInfo (inputs outputs signers : List Data) (range : Data) (u : RawUnusedTxInfo)
    (fee : Int) (mint : List (Data × Data)) (txId : ByteString) (redeemers : List (Data × Data)) : Data :=
  .Constr 0 [
    .List inputs, u.referenceInputs, .List outputs, lovelace fee,
    .Map ((.B "", .Map [(.B "", .I 0)]) :: mint), u.certificates,
    u.withdrawals, range, .List signers, .Map redeemers, u.datums, .Constr 0 [.B txId]]

private def v2TxInfo (inputs outputs signers : List Data) (range : Data) (u : RawUnusedTxInfo)
    (redeemers : List (Data × Data)) : Option Data := do
  let .I fee := u.fee | none
  let .Map mint := u.mint | none
  let .B txId := u.txId | none
  let inputs ← inputs.mapM v2Input
  return encodeV2TxInfo inputs outputs signers range u fee mint txId redeemers

/-- Encode the same structured spend for V2. Outputs, signers, validity range,
    datum witnesses and payloads retain their common encodings. -/
def SpendingFrame.v2Arguments (frame : SpendingFrame) : Option (List Term) := do
  let u := frame.unused
  let d := RawUnusedTxInfo.sharedDefaults
  unless u.referenceInputs == d.referenceInputs && u.certificates == d.certificates &&
      u.withdrawals == d.withdrawals && u.redeemers == d.redeemers &&
      u.votes == d.votes && u.proposals == d.proposals &&
      u.treasury == d.treasury && u.donation == d.donation do none
  let .I fee := u.fee | none
  let .Map mint := u.mint | none
  let .B txId := u.txId | none
  let inputs ← frame.inputs.mapM v2Input
  let reference ← v2Reference frame.reference
  let earlier ← frame.earlierRedeemers.mapM v2Redeemer
  let purpose := Data.Constr 1 [reference]
  let tx := encodeV2TxInfo inputs frame.outputs frame.signers frame.validRange u fee mint txId
    (earlier ++ [(purpose, frame.redeemer)])
  return [.Const (.Data frame.datum), .Const (.Data frame.redeemer),
    .Const (.Data (.Constr 0 [tx, purpose]))]

def v2Arguments : List Term → Option (List Term)
  | [.Const (.Data raw)] => (unpackSpendingContext raw).bind SpendingFrame.v2Arguments
  | _ => none

def validV2SpendingArguments (args : List Term) : Bool :=
  match v2Arguments args with
  | some [.Const (.Data datum), .Const (.Data redeemer), .Const (.Data raw)] =>
    (CardanoLedgerApi.IsData.Class.IsData.fromData raw).any
      (fun ctx => CardanoLedgerApi.V2.Contexts.validSpendingContext ⟨datum, redeemer, ctx⟩)
  | _ => false

/-- Both projections must be valid in their ledger models before checking acceptance. -/
def validSharedArguments (args : List Term) : Bool :=
  Ledger.validArguments args && validV2SpendingArguments args

def spendingArguments (v3 : Bool) (args : List Term) : List Term :=
  if v3 then args else (v2Arguments args).getD []

private def v2MintingArguments : List Term → Option (List Term)
  | [.Const (.Data (.Constr 0 [.Constr 0 [.List inputs, .List [], .List outputs, fee, mint,
      .List [], .Map [], range, .List signers, .Map [(purpose, value)], datums, txId,
      .Map [], .List [], .Constr 1 [], .Constr 1 []], redeemer, .Constr 0 [.B symbol]]))] => do
    let key := Data.Constr 0 [.B symbol]
    unless purpose == key && value == redeemer do none
    let tx ← v2TxInfo inputs outputs signers range { fee, mint, datums, txId } [(key, redeemer)]
    return [.Const (.Data redeemer), .Const (.Data (.Constr 0 [tx, key]))]
  | _ => none

def validMintingArguments (useV2 useV3 : Bool) (args : List Term) : Bool :=
  (!useV3 || (match args with
    | [.Const (.Data raw)] => (Ledger.decode raw).any CardanoLedgerApi.V3.Contexts.validMintingContext
    | _ => false)) &&
  (!useV2 || (match v2MintingArguments args with
    | some [.Const (.Data redeemer), .Const (.Data raw)] =>
      (CardanoLedgerApi.IsData.Class.IsData.fromData raw).any
        (fun ctx => CardanoLedgerApi.V2.Contexts.validMintingContext ⟨redeemer, ctx⟩)
    | _ => false))

def mintingArguments (v3 : Bool) (args : List Term) : List Term :=
  if v3 then args else (v2MintingArguments args).getD []

private def v2WithdrawalArguments : List Term → Option (List Term)
  | [.Const (.Data (.Constr 0 [.Constr 0 [.List inputs, .List [], .List outputs, fee, mint,
      .List [], .Map [(credential, .I amount)], range, .List signers, .Map [(purpose, value)],
      datums, txId, .Map [], .List [], .Constr 1 [], .Constr 1 []], redeemer,
      .Constr 2 [ownCredential]]))] => do
    unless credential == ownCredential && purpose == .Constr 2 [credential] && value == redeemer do none
    let stakingCredential := Data.Constr 0 [credential]
    let key := Data.Constr 2 [stakingCredential]
    let withdrawals := Data.Map [(stakingCredential, .I amount)]
    let tx ← v2TxInfo inputs outputs signers range { fee, mint, withdrawals, datums, txId }
      [(key, redeemer)]
    return [.Const (.Data redeemer), .Const (.Data (.Constr 0 [tx, key]))]
  | _ => none

def validWithdrawalArguments (useV2 useV3 : Bool) (args : List Term) : Bool :=
  (!useV3 || (match args with
    | [.Const (.Data raw)] => (Ledger.decode raw).any CardanoLedgerApi.V3.Contexts.validRewardingContext
    | _ => false)) &&
  (!useV2 || (match v2WithdrawalArguments args with
    | some [.Const (.Data redeemer), .Const (.Data raw)] =>
      (CardanoLedgerApi.IsData.Class.IsData.fromData raw).any
        (fun ctx => CardanoLedgerApi.V2.Contexts.validRewardingContext ⟨redeemer, ctx⟩)
    | _ => false))

def withdrawalArguments (v3 : Bool) (args : List Term) : List Term :=
  if v3 then args else (v2WithdrawalArguments args).getD []

private def projectReference (reference : V3.TxOutRef) : V2.TxOutRef :=
  ⟨reference.txOutRefId, reference.txOutRefIdx⟩

private def projectPurpose : V3.Contexts.ScriptPurpose → Option V2.Contexts.ScriptPurpose
  | .Spending reference => some (.Spending (projectReference reference))
  | .Minting symbol => some (.Minting symbol)
  | .Rewarding credential => some (.Rewarding (.StakingHash credential))
  | _ => none

private def projectTxInfo (tx : V3.Contexts.TxInfo) : Option V2.Contexts.TxInfo := do
  -- The supported projection has no V3 certificate or governance fields.
  unless tx.txInfoTxCerts.isEmpty && tx.txInfoVotes == [] &&
      tx.txInfoProposalProcedures.isEmpty && tx.txInfoCurrentTreasuryAmount == .Constr 1 [] &&
      tx.txInfoTreasuryDonation == .Constr 1 [] do none
  let projectInput := fun (input : V3.Contexts.TxInInfo) =>
    (⟨projectReference input.txInInfoOutRef, input.txInInfoResolved⟩ : V2.Contexts.TxInInfo)
  let redeemers ← tx.txInfoRedeemers.mapM fun (purpose, value) => do
    return (← projectPurpose purpose, value)
  return {
    txInfoInputs := tx.txInfoInputs.map projectInput
    txInfoReferenceInputs := tx.txInfoReferenceInputs.map projectInput
    txInfoOutputs := tx.txInfoOutputs
    txInfoFee := V2.lovelaceValue tx.txInfoFee
    txInfoMint := List.append (V2.lovelaceValue 0) tx.txInfoMint
    txInfoDCert := []
    txInfoWdrl := tx.txInfoWdrl.map fun (credential, amount) => (.StakingHash credential, amount)
    txInfoValidRange := tx.txInfoValidRange
    txInfoSignatories := tx.txInfoSignatories
    txInfoRedeemers := redeemers
    txInfoData := tx.txInfoData
    txInfoId := tx.txInfoId }

/-- Check the transformed context in NEW's ledger model and encode its arguments. -/
def convertedArguments (purpose : String) (v3 : Bool) (convert : Converter) :
    List Term → Option (List Term)
  | [.Const (.Data raw)] => do
    let ctx := convert (← Ledger.decode raw)
    if v3 then
      let valid := if purpose == "mint" then V3.Contexts.validMintingContext ctx
        else if purpose == "withdraw" then V3.Contexts.validRewardingContext ctx
        else V3.Contexts.validSpendingContext ctx
      if valid then some [toTerm ctx] else none
    else
      let tx ← projectTxInfo ctx.scriptContextTxInfo
      let target ← projectPurpose ctx.scriptContextScriptInfo.toScriptPurpose
      let v2 := (⟨tx, target⟩ : V2.Contexts.ScriptContext)
      let redeemer := ctx.scriptContextRedeemer
      match ctx.scriptContextScriptInfo with
      | .SpendingScript _ (some datum) =>
        let input : V2.Contexts.SpendingInput := ⟨datum, redeemer, v2⟩
        if purpose == "spend" && V2.Contexts.validSpendingContext input then
          some (V2.Contexts.spendingInputs input) else none
      | .MintingScript _ =>
        let input : V2.Contexts.MintingInput := ⟨redeemer, v2⟩
        if purpose == "mint" && V2.Contexts.validMintingContext input then
          some (V2.Contexts.mintingInputs input) else none
      | .RewardingScript _ =>
        let input : V2.Contexts.RewardingInput := ⟨redeemer, v2⟩
        if purpose == "withdraw" && V2.Contexts.validRewardingContext input then
          some (V2.Contexts.rewardingInputs input) else none
      | _ => none
  | _ => none

/-- One concrete member of the generic valid-context domain. These choices
    witness nonemptiness; they impose no restrictions on the symbolic domain. -/
def genericValidContext : Data :=
  let reference := outputReference ⟨String.mk (List.replicate 32 'r')⟩
  let address := scriptAddress ⟨String.mk (List.replicate 28 's')⟩
  let receiver := pubKeyAddress ⟨String.mk (List.replicate 28 'p')⟩
  let input := txInput reference (txOutput address (lovelace 10000000) (some (.I 0)))
  let output := txOutput receiver (lovelace 9999999)
  let tx := ({ fee := .I 1, outputs := .List [output] } : RawUnusedTxInfo).txInfo
    [input] [] 0 3000000
  spendingContext tx (.Constr 0 []) reference (.I 0)

def setField (value : Data) (index : Nat) (field : Data) : Data :=
  match value with
  | .Constr tag fields => .Constr tag (fields.set index field)
  | other => other

end Equivalence.Context
