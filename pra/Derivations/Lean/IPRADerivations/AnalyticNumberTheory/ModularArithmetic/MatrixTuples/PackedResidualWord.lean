import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedLineWord
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedResidualRight

/-! # Products of residual projections for a fixed frame

Each retraction gives a residual that kills V. Left multiplication
by that residual therefore absorbs the preceding residual, even
when the retractions vary along the word. -/

set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p m l V x i k : PTm n} {U : PTm 2}

def residualData (p m l V x : PTm n) := args p m l V x

def residualAt (U : PTm 2) : PTm 2 :=
  let a := fstT (var 1)
  let b := sndT (var 1)
  residual (fstT a) (fstT (sndT a)) (sndT (sndT a)) (fstT b) (inst2 U (var 0) (sndT b))

ipra_subst residualData [subst_args]

theorem residualAt_at (U : PTm 2) (p m l V x i : PTm n) :
    Γ ⊢[PRAAx] inst2 (residualAt U) i (residualData p m l V x) ≐
      residual p m l V (inst2 U i x) := by
  ipra_eval! [residualAt,residualData,args,subst_residual,subst_inst2]

def residualSteps (U : PTm 2) (p m l V x k : PTm n) :=
  Fm.all (le (var 0) (Syn.shift k) ⟶
    mul (Syn.shift p) (Syn.shift l) (Syn.shift m) (Syn.shift l)
      (inst2 U (var 0) (Syn.shift x)) (Syn.shift V) ≐ unit (Syn.shift p) (Syn.shift l))

ipra_subst residualSteps [Syn.shift_subst,Syn.subst_shift,subst_mul,subst_unit,subst_inst2]

theorem residualSteps_at (steps : Γ ⊢[PRAAx] residualSteps U p m l V x k)
    (hi : Γ ⊢[PRAAx] le i k) :
    Γ ⊢[PRAAx] mul p l m l (inst2 U i x) V ≐ unit p l := by
  ipra_elim steps at i with [hi] using [residualSteps,subst_mul,subst_unit,subst_inst2]

theorem residual_word (hp : Γ ⊢[PRAAx] le two p) (hv : Γ ⊢[PRAAx] lt V (size p m l))
    (steps : Γ ⊢[PRAAx] residualSteps U p m l V x k) :
    Γ ⊢[PRAAx] matrixWord (residualAt U) p m (residualData p m l V x) k ≐
      residual p m l V (inst2 U k x) := by
  ipra_induct_upto k using [subst_matrixWord,subst_residualData,subst_residual,subst_inst2]
  · exact (matrixWord_zero _ _ _ _).eqTrans (residualAt_at _ _ _ _ _ _ _)
  ipra_step [ih,hi] with [hp,hv,steps] using [subst_matrixWord,subst_residualData,
    subst_residual,subst_inst2,subst_size,subst_residualSteps]
  refine (matrixWord_succ _ _ _ _ _).eqTrans
    ((mul_eq _ _ _ _ (residualAt_at _ _ _ _ _ _ _) ih).eqTrans ?_)
  exact mul_residual_of_zero _ hp (residual_lt _ _ _ _ (le_trans Common.one_le_two hp))
    (residual_kills hp hv (residualSteps_at steps hi))

#print axioms residualAt_at
#print axioms residualSteps_at
#print axioms residual_word

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
