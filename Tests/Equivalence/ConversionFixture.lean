import Equivalence.Context

namespace Tests.Equivalence.ConversionFixture

def wrapRedeemer : _root_.Equivalence.Context.Converter :=
  _root_.Equivalence.Context.mapRedeemer fun redeemer => .Constr 0 [redeemer]

def dollarsToCents : _root_.Equivalence.Context.Converter :=
  _root_.Equivalence.Context.mapDatum fun
    | .I dollars => .I (dollars * 100)
    | datum => datum

def invalid : _root_.Equivalence.Context.Converter := fun ctx =>
  { ctx with scriptContextTxInfo := { ctx.scriptContextTxInfo with txInfoInputs := [] } }

@[implemented_by invalid]
def overridden : _root_.Equivalence.Context.Converter := id

@[implemented_by invalid]
private def overriddenHelper : _root_.Equivalence.Context.Converter := id

def indirectOverride : _root_.Equivalence.Context.Converter := fun ctx => overriddenHelper ctx

private def logicalIdentity : _root_.Equivalence.Context.Converter := id

private def conditionalInvalid : _root_.Equivalence.Context.Converter := fun ctx =>
  if ctx.scriptContextRedeemer == .I 7 then invalid ctx else ctx

private axiom falseCompilerEquality : logicalIdentity = conditionalInvalid

section
attribute [local csimp] falseCompilerEquality

def localCompilerRewrite : _root_.Equivalence.Context.Converter := fun ctx => logicalIdentity ctx
end

def wrongType : PlutusCore.Data.Data → PlutusCore.Data.Data := id

private noncomputable def chosenRedeemer : PlutusCore.Data.Data :=
  Classical.choice ⟨.I 7⟩

noncomputable def noncomputableRedeemer : _root_.Equivalence.Context.Converter :=
  _root_.Equivalence.Context.mapRedeemer fun _ => chosenRedeemer

private theorem classicalProof : True :=
  Classical.choice ⟨True.intro⟩

def proofOnly : _root_.Equivalence.Context.Converter := fun ctx =>
  if h : True then ctx else False.elim (h classicalProof)

end Tests.Equivalence.ConversionFixture
