import PlutusCore.UPLC

/-!
Executes UPLC programs with the bundled cost model and classifies validator acceptance.
Distinguishes evaluation errors, budget exhaustion and unfinished analysis.
Defines directional acceptance preservation and regression, with supporting lemmas.
-/

namespace Equivalence.Acceptance

open PlutusCore.Default
open PlutusCore.UPLC.CekMachine
open PlutusCore.UPLC.CekValue (CekValue)
open PlutusCore.UPLC.ExBudget (ExBudget)
open PlutusCore.UPLC.Term (Program Term BuiltinFun)

inductive Result where
  | success : CekValue → ExBudget → Result
  | error
  | budgetExhausted
  | unfinished
deriving Repr

private def costedResult (remaining initial : ExBudget) : EvaluationResult → Result
  | .Success value spent => .success value (initial - (remaining - spent))
  | .EvaluationError => .error
  | .BudgetExhausted _ => .budgetExhausted
  | .StepLimitReached _ => .unfinished

/-- Machine charges have already been paid. Check the recorded builtin charges
    against the remaining budget and retain the analysis-limit distinction. -/
def finish (variant : BuiltinSemanticsVariant) (state : State)
    (remaining initial : ExBudget) (calls : List (BuiltinFun × List CekValue)) : Result :=
  costedResult remaining initial
    (EvaluationResult.ofCostedRun remaining (state, builtinCallsCost variant calls))

/-- Check fixed machine charges early, without introducing a symbolic budget
    branch on each input-dependent builtin cost. Builtins are costed at the end. -/
def runWithMachineBudget (variant : BuiltinSemanticsVariant) (state : State)
    (remaining initial : ExBudget) (guard : Nat)
    (calls : List (BuiltinFun × List CekValue)) : Result :=
  match guard, state with
  | _, .Halt _ | _, .Error | 0, _ => finish variant state remaining initial calls
  | fuel + 1, _ =>
    let charge := calculateStepCostr (semVarToCosts variant) state
    if remaining.canAfford charge then
      let calls := match saturatedBuiltin? state with
        | some call => call :: calls
        | none => calls
      runWithMachineBudget variant (step variant state) (remaining - charge) initial fuel calls
    else .budgetExhausted

def runDeferred (variant : BuiltinSemanticsVariant) (state : State)
    (remaining initial : ExBudget) (guard : Nat) : Result :=
  costedResult remaining initial
    (EvaluationResult.ofCostedRun remaining (runStepsWithCost variant state guard))

/-- A componentwise upper bound on machine charges within the analysis guard.
    Return, halt and error transitions cost zero. -/
def machineBudgetBound (variant : BuiltinSemanticsVariant) (guard : Nat) : ExBudget :=
  let costs := semVarToCosts variant
  let charges := [costs.stepCostVar, costs.stepCostConst, costs.stepCostLam,
    costs.stepCostDelay, costs.stepCostForce, costs.stepCostApply,
    costs.stepCostBuiltin, costs.stepCostConstr, costs.stepCostCase]
  let cpu := charges.foldl (fun largest charge => max largest charge.exBudgetCPU.unExCPU) 0
  let memory := charges.foldl (fun largest charge => max largest charge.exBudgetMemory.unExMemory) 0
  ⟨⟨cpu * guard⟩, ⟨memory * guard⟩⟩

/-- Omit machine-budget checks only when the budget covers every possible
    machine charge within the guard. Otherwise check machine charges early.
    Input-dependent builtin costs remain deferred in both paths. -/
def run (variant : BuiltinSemanticsVariant) (state : State)
    (remaining initial : ExBudget) (guard : Nat) : Result :=
  if remaining.canAfford (machineBudgetBound variant guard) then
    runDeferred variant state remaining initial guard
  else runWithMachineBudget variant state remaining initial guard []

/-- Bundled post-Conway semantics and costs use E for V3 and D for V1/V2. -/
def semanticsVariant (v3 : Bool) : BuiltinSemanticsVariant :=
  if v3 then .defaultFunSemanticsVariantE else .defaultFunSemanticsVariantD

def execute (program : Program) (args : List Term) (cpu memory : Nat)
    (v3 : Bool) (guard : Nat := 100000) : Result :=
  let variant := semanticsVariant v3
  let budget : ExBudget := ⟨⟨cpu⟩, ⟨memory⟩⟩
  let costs := semVarToCosts variant
  let startup := costs.startupCost
  if budget.canAfford startup then
    match program with
    | .Program _ body => run variant (initialState (applyParams body args))
        (budget - startup) budget guard
  else .budgetExhausted

/-- V3 requires unit; earlier ledger languages accept any successful return.
    `none` means analysis did not finish, not rejection. -/
def accepts (v3 : Bool) : Result → Option Bool
  | .success (.VCon .Unit) _ => some true
  | .success _ _ => some (!v3)
  | .error | .budgetExhausted => some false
  | .unfinished => none

namespace Observation

/-- A definite OLD rejection or NEW acceptance settles preservation even when
    the other observation is unknown. -/
abbrev Preserved (old new : Option Bool) : Prop :=
  old = some false ∨ new = some true

/-- A regression requires a definite OLD acceptance and NEW rejection. -/
abbrev Regression (old new : Option Bool) : Prop :=
  old = some true ∧ new = some false

end Observation

def Preserved (v3 : Bool) (old new : Result) : Prop :=
  Observation.Preserved (accepts v3 old) (accepts v3 new)

def Regression (v3 : Bool) (old new : Result) : Prop :=
  Observation.Regression (accepts v3 old) (accepts v3 new)

theorem preserved_of_rejected (v3 : Bool) (old new : Result)
    (rejected : accepts v3 old = some false) : Preserved v3 old new :=
  Or.inl rejected

theorem no_regression_of_rejected (v3 : Bool) (old new : Result)
    (rejected : accepts v3 old = some false) : ¬ Regression v3 old new := by
  intro regression
  have accepted := regression.1
  rw [rejected] at accepted
  contradiction

def preserved (v3 : Bool) (old new : Result) : Bool :=
  decide (Observation.Preserved (accepts v3 old) (accepts v3 new))

theorem no_regression_of_preserved (v3 : Bool) (old new : Result)
    (preserved : Preserved v3 old new) : ¬ Regression v3 old new := by
  rcases preserved with rejected | accepted
  · exact no_regression_of_rejected v3 old new rejected
  · intro regression
    have rejected := regression.2
    rw [accepted] at rejected
    contradiction

def regression (v3 : Bool) (old new : Result) : Bool :=
  decide (Observation.Regression (accepts v3 old) (accepts v3 new))

end Equivalence.Acceptance
