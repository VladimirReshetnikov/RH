import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicGauge
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTranslatedBudget

/-! # Integral translates from a common change of basis

For each generator `V`, the integral matrix `(F V) L` intertwines `V`
with the map `F` as soon as `L F = I`. The generator may be supplied
by any program agreeing entrywise with the listed matrix. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalCyclicAction

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open RationalFullRankSolver (fullColumns subst_fullColumns leftInverse subst_leftInverse left_inverse)
open RationalLocalClearing (integralTranslates)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {p F T s f i y : PTm n} {U : PTm 2}

def translateEntry : PTm 2 := entry (var 1) (var 0)

def gaugeBody : PTm 2 :=
  let F := fstT (var 1)
  let s := fstT (sndT (var 1))
  let T := sndT (sndT (var 1))
  matMul (matMul F (entry T (var 0)) s s s) (leftInverse F s s) s s s

def matchesEntries (U : PTm 2) (T s f y : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift f) ⟶
    matEq (inst2 U (var 0) (Syn.shift y)) (entry (Syn.shift T) (var 0)) (Syn.shift s) (Syn.shift s))

ipra_subst matchesEntries [Syn.shift_subst,Syn.subst_shift,subst_matEq,subst_inst2,subst_entry]

theorem translateEntry_at (T i : PTm n) : inst2 translateEntry i T = entry T i := by
  simp [translateEntry,inst2,subst_entry]

theorem gaugeBody_at (F s T i : PTm n) :
    Γ ⊢[PRAAx] inst2 gaugeBody i (pairT F (pairT s T)) ≐
      matMul (matMul F (entry T i) s s s) (leftInverse F s s) s s s := by
  ipra_eval [gaugeBody,subst_entry,subst_matMul,subst_leftInverse]

theorem matchesEntries_at (same : Γ ⊢[PRAAx] matchesEntries U T s f y)
    (hi : Γ ⊢[PRAAx] lt i f) :
    Γ ⊢[PRAAx] matEq (inst2 U i y) (entry T i) s s := by
  ipra_elim same at i with [hi] using [matchesEntries,subst_matEq,subst_inst2,subst_entry]

theorem gauge_intertwine {L V W b : PTm n}
    (inv : Γ ⊢[PRAAx] matEq (matMul L F s b s) (identityMat s) s s)
    (eq : Γ ⊢[PRAAx] matEq V W s s) :
    Γ ⊢[PRAAx] matEq (matMul F V b s s)
      (matMul (matMul (matMul F W b s s) L b s b) F b b s) b s := by
  have cancel := matEq_trans (matMul_congr_right (matMul F W b s s) b s s inv)
    (matMul_id_right _ _ _)
  exact matEq_trans (matMul_congr_right F b s s eq)
    (matEq_symm (matEq_trans (matMul_assoc _ _ _ _ _ _ _) cancel))

theorem translates_of_gauges_eq (rank : Γ ⊢[PRAAx] fullColumns F s s)
    (act : Γ ⊢[PRAAx] integralGauges p F T s f)
    (same : Γ ⊢[PRAAx] matchesEntries U T s f y) :
    Γ ⊢[PRAAx] integralTranslates U gaugeBody p F s s f y (pairT F (pairT s T)) := by
  unfold integralTranslates
  ipra_enter [hi] with [rank,act,same] using [subst_fullColumns,subst_integralGauges,
    subst_matchesEntries,subst_matEq,subst_matMul,subst_integralRect,subst_inst2]
  ipra_rw [gaugeBody_at] using [subst_matEq,subst_matMul,subst_integralRect]
  exact .andI (gauge_intertwine (left_inverse _ _ _ rank) (matchesEntries_at same hi))
    (gauge_at act hi)

theorem translates_of_gauges (rank : Γ ⊢[PRAAx] fullColumns F s s)
    (act : Γ ⊢[PRAAx] integralGauges p F T s f) :
    Γ ⊢[PRAAx] integralTranslates translateEntry gaugeBody p F s s f T (pairT F (pairT s T)) := by
  refine translates_of_gauges_eq rank act ?_
  unfold matchesEntries
  ipra_enter [_hi] using [subst_matEq,subst_entry,subst_inst2]
  rw [translateEntry_at]
  exact matEq_refl _ _ _

#print axioms translates_of_gauges_eq
#print axioms translates_of_gauges

end LeanProofs.IPRA.Analysis.RationalCyclicAction
