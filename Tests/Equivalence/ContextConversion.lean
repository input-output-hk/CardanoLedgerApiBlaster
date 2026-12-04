import Tests.Equivalence.Support
import Tests.Equivalence.ConversionFixture
import Equivalence.Pretty

namespace Tests.Equivalence.ContextConversion

open Lean Support

private def converter (declaration : Name) : _root_.Equivalence.Checker.ContextConversion :=
  ⟨`Tests.Equivalence.ConversionFixture, declaration⟩

private def guarded (argument expected : String) : String :=
  let condition := s!"[[(builtin equalsData) {argument}] (con data ({expected}))]"
  s!"(force [[[(force (builtin ifThenElse)) {condition}] (delay (con unit ()))] (delay (error))])"

private def validator (v2 : Bool) (expected : String) (checkDatum : Bool) : String :=
  if v2 then
    let argument := if checkDatum then "d" else "r"
    s!"(program 1.0.0 (lam d (lam r (lam c {guarded argument expected}))))"
  else
    let path := if checkDatum then [2, 1, 0] else [1]
    s!"(program 1.1.0 (lam c {guarded (contextFieldTerm path) expected}))"

private def compare (convert : Option _root_.Equivalence.Checker.ContextConversion)
    (oldV2 := true) (checkDatum := false) : IO Json :=
  let language := fun v2 => if v2 then "PlutusV2" else "PlutusV3"
  let newValue := if checkDatum then "I 700" else "Constr 0 [I 7]"
  runRequest {
    options := {
      languageOld := some (language oldV2), languageNew := some (language (!oldV2))
      bounded := true, steps := if checkDatum then 300 else 100
      datum := if checkDatum then some (.I 7) else none
      equivalence := true, maxInputs := 1, maxOutputs := 0, maxSigners := 0
      newContext := convert }
    old := { source := validator oldV2 "I 7" checkDatum, format := "textual" }
    new := { source := validator (!oldV2) newValue checkDatum, format := "textual" } } 60

#eval show IO Unit from do
  let unchanged ← compare none
  verdict unchanged "bounded_inequivalent"
  let converted ← compare (some (converter `Tests.Equivalence.ConversionFixture.wrapRedeemer))
  verdict converted "bounded_equivalent"
  let w ← field converted ["old_acceptance_witness"]
  expect w ["new_context_valid"] true
  let #[_, oldRedeemer, _] ← IO.ofExcept ((← field w ["arguments", "old"]).getArr?)
    | throw (IO.userError "Expected three OLD arguments")
  let #[newContext] ← IO.ofExcept ((← field w ["arguments", "new"]).getArr?)
    | throw (IO.userError "Expected one NEW argument")
  let encode := PlutusCore.Data.toDetailedJson
  expect oldRedeemer [] (encode (.I 7))
  expect (← dataField newContext [1]) [] (encode (.Constr 0 [.I 7]))

#eval show IO Unit from do
  let converted ← compare (some (converter `Tests.Equivalence.ConversionFixture.wrapRedeemer)) false
  verdict converted "bounded_equivalent"
  let w ← field converted ["old_acceptance_witness"]
  expect w ["new_context_valid"] true
  let #[_, newRedeemer, _] ← IO.ofExcept ((← field w ["arguments", "new"]).getArr?)
    | throw (IO.userError "Expected three NEW arguments")
  expect newRedeemer [] (PlutusCore.Data.toDetailedJson (.Constr 0 [.I 7]))

#eval show IO Unit from do
  let raw := _root_.Equivalence.ValidContext.context { scriptIndex := 1 } [{ index := 1 }]
  let some ctx := _root_.Equivalence.Ledger.decode raw
    | throw (IO.userError "Expected a typed spending context")
  let .SpendingScript reference _ := ctx.scriptContextScriptInfo
    | throw (IO.userError "Expected a spending script")
  let current := ctx.scriptContextScriptInfo.toScriptPurpose
  let earlier : CardanoLedgerApi.V3.Contexts.ScriptPurpose :=
    .Spending { reference with txOutRefIdx := reference.txOutRefIdx - 1 }
  let later : CardanoLedgerApi.V3.Contexts.ScriptPurpose :=
    .Spending { reference with txOutRefIdx := reference.txOutRefIdx + 1 }
  let entries : CardanoLedgerApi.V3.Contexts.RedeemerMap :=
    [(earlier, .I 1), (current, ctx.scriptContextRedeemer), (later, .I 2)]
  let before := { ctx with scriptContextTxInfo := { ctx.scriptContextTxInfo with txInfoRedeemers := entries } }
  let after := ConversionFixture.wrapRedeemer before
  let wrapped := PlutusCore.Data.Data.Constr 0 [ctx.scriptContextRedeemer]
  unless after.scriptContextTxInfo.txInfoRedeemers == [(earlier, .I 1), (current, wrapped), (later, .I 2)] do
    throw (IO.userError "Expected the redeemer entries on either side of the current entry to stay intact")

private def compareV3 (declaration : Name) (redeemer : Option PlutusCore.Data.Data := none) : IO Json :=
  let script : _root_.EquivalenceTest.Protocol.Script :=
    { source := "(program 1.1.0 (lam c (con unit ())))", format := "textual" }
  runRequest {
    options := {
      bounded := true, steps := 100, timeout := 5
      maxInputs := 1, maxOutputs := 0, maxSigners := 0
      redeemer
      newContext := some (converter declaration) }
    old := script
    new := script } 30

#eval show IO Unit from do
  let report ← compareV3 `Tests.Equivalence.ConversionFixture.wrapRedeemer
  verdict report "bounded_preserved"
  expect report ["old_acceptance_witness", "new_context_valid"] true

#eval show IO Unit from do
  let unchanged ← compare none (checkDatum := true)
  verdict unchanged "bounded_inequivalent"
  let converted ← compare (some (converter `Tests.Equivalence.ConversionFixture.dollarsToCents))
    (checkDatum := true)
  verdict converted "bounded_equivalent"
  let w ← field converted ["old_acceptance_witness"]
  expect w ["new_context_valid"] true
  let #[oldDatum, _, _] ← IO.ofExcept ((← field w ["arguments", "old"]).getArr?)
    | throw (IO.userError "Expected three OLD arguments")
  let #[newContext] ← IO.ofExcept ((← field w ["arguments", "new"]).getArr?)
    | throw (IO.userError "Expected one NEW argument")
  let encode := PlutusCore.Data.toDetailedJson
  expect oldDatum [] (encode (.I 7))
  expect (← dataField newContext [2, 1, 0]) [] (encode (.I 700))
  let #[spentInput] ← IO.ofExcept ((← field (← dataField newContext [0, 0]) ["list"]).getArr?)
    | throw (IO.userError "Expected one spent input")
  expect (← dataField spentInput [1, 2]) [] (encode (.Constr 2 [.I 700]))

#eval show IO Unit from do
  let invalid ← compare (some (converter `Tests.Equivalence.ConversionFixture.invalid))
  verdict invalid "bounded_inequivalent"
  let w ← witness invalid
  expect w ["new_context_valid"] false
  expect w ["old", "accepts"] true
  expect w ["new", "accepts"] false
  expect w ["new", "kind"] "invalid_context"
  let rendered := (_root_.Equivalence.Pretty.counterexample true w).splitOn "\n"
  check invalid (rendered.contains "  NEW: rejects (converted context failed validation, validator skipped)")
    "Expected the text report to explain why NEW did not run"
  check invalid (rendered.contains "  Shared context ledger validation: valid (ledger model)")
    "Expected the text report to identify which context passed validation"
  let queries ← field invalid ["queries"]
  check invalid (queries.getObjVal? "reverse_no_acceptance_regression").isOk.not
    "Expected native replay to skip the remaining reverse regression query"
  let wrongType ← compare (some (converter `Tests.Equivalence.ConversionFixture.wrongType))
  verdict wrongType "error"
  let error ← IO.ofExcept (wrongType.getObjValAs? String "explanation")
  check wrongType ((error.splitOn "must have type").length > 1) "Expected a converter type error"

#eval show IO Unit from do
  let raw := _root_.Equivalence.ValidContext.context { redeemer := .I 7 }
  let some ctx := _root_.Equivalence.Ledger.decode raw | throw (IO.userError "Expected a spending context")
  for (declaration, compiled) in [
      (`Tests.Equivalence.ConversionFixture.overridden, ConversionFixture.overridden),
      (`Tests.Equivalence.ConversionFixture.indirectOverride, ConversionFixture.indirectOverride),
      (`Tests.Equivalence.ConversionFixture.localCompilerRewrite, ConversionFixture.localCompilerRewrite)] do
    unless (compiled ctx).scriptContextTxInfo.txInfoInputs.isEmpty do
      throw (IO.userError s!"Expected the compiled replacement for {declaration} to clear the inputs")
  for (declaration, redeemer) in [
      (`Tests.Equivalence.ConversionFixture.overridden, some (.I 7)),
      (`Tests.Equivalence.ConversionFixture.indirectOverride, some (.I 7)),
      (`Tests.Equivalence.ConversionFixture.localCompilerRewrite, some (.I 7)),
      (`Tests.Equivalence.ConversionFixture.localCompilerRewrite, none)] do
    let report ← compareV3 declaration redeemer
    verdict report "bounded_preserved"
    expect report ["old_acceptance_witness", "new_context_valid"] true
    expect report ["old_acceptance_witness", "new", "accepts"] true

#eval show IO Unit from do
  let report ← compareV3 `Tests.Equivalence.ConversionFixture.noncomputableRedeemer
  verdict report "error"
  let explanation ← IO.ofExcept (report.getObjValAs? String "explanation")
  check report ((explanation.splitOn "Classical.choice").length > 1)
    "Expected converter validation to identify the noncomputable dependency"
  let proofOnly ← compareV3 `Tests.Equivalence.ConversionFixture.proofOnly
  verdict proofOnly "bounded_preserved"

end Tests.Equivalence.ContextConversion
