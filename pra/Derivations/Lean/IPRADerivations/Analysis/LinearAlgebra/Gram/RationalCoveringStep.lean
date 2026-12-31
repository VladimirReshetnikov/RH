import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalCoveringDescent
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalRoundedLift

/-! # Lift a covering estimate through one projected direction -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 32000

namespace LeanProofs.IPRA.Analysis.RationalCovering

open_ipra
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalArgmin (rationalLE subst_rationalLE)
open RationalBlockTriangular (zeroMat)
open RationalDivision (rationalEq_symm rationalEq_trans)
open RationalGaugeMinimum (shortVector subst_shortVector)
open RationalIntegralBlocks (integerRect subst_integerRect integer_zero)
open RationalMatrixTraceAndProjectors (matSub subst_matSub)
open RationalOrderLaws (rationalLE_of_rationalEq_left)
open RationalOrthogonalBasis (matEq_zero_rows)
open RationalPositiveDefiniteEquivalence (quadForm_zero_vec)
open RationalPositiveDefiniteInverse (quadForm subst_quadForm quadForm_congr_vec)
open RationalProjectionDual (metric roundedLift subst_roundedLift round_step)
open RationalRepresentationOrder (natCode_nonneg_rat)

variable {n : ℕ} {Γ : List (Fm PTm n)} {m t K C B z : PTm n}

def within (m K z B : PTm n) :=
  integerRect z m one ⋏ rationalLE (quadForm (fstT K) (matSub (sndT K) z m one) m) (natCode B)

def rise (m K z : PTm n) :=
  roundedLift (fstT K) (shortVector (fstT K) m) m (sndT K) z

/-- Sum of the one-dimensional budgets 4jC for j = 1, ..., m. -/
def cost (m C : PTm n) := two * (m * succ m) * C

ipra_subst within [subst_integerRect,subst_rationalLE,subst_quadForm,subst_matSub,subst_natCode]
ipra_subst rise [subst_roundedLift,subst_shortVector]
ipra_subst cost

theorem cost_succ (t C : PTm n) :
    Γ ⊢[PRAAx] cost (succ t) C ≐ num 4*(succ t*C) + cost t C := by
  unfold cost
  ipra_ring

theorem within_zero (K B : PTm n) : Γ ⊢[PRAAx] within zero K (zeroMat zero one) B := by
  refine .andI (integer_zero _ _) (rationalLE_of_rationalEq_left (rationalEq_symm ?_) (natCode_nonneg_rat B))
  exact rationalEq_trans (quadForm_congr_vec (matEq_zero_rows _ _ _)) (quadForm_zero_vec _ _)

theorem within_rank (eq : Γ ⊢[PRAAx] m ≐ t) (h : Γ ⊢[PRAAx] within t K z B) :
    Γ ⊢[PRAAx] within m K z B := by
  ipra_rw [eq] using [subst_within]
  exact h

theorem rise_within (hc : Γ ⊢[PRAAx] le one C)
    (g : Γ ⊢[PRAAx] metric (fstT K) (succ t) C)
    (h : Γ ⊢[PRAAx] within t (descend (succ t) K) z (cost t C)) :
    Γ ⊢[PRAAx] within (succ t) K (rise (succ t) K z) (cost (succ t) C) := by
  have rank := (dimension (Common.one_le_succ t) hc g).andE₁
  have small := within_rank (succ_inj ((succ_eq_add_one _).eqTrans rank)) h
  unfold within descend at small
  ipra_rw [fst_pair,snd_pair] at small using [subst_integerRect,subst_rationalLE,
    subst_quadForm,subst_matSub,subst_natCode]
  ipra_rw [cost_succ] using [subst_within]
  exact round_step (sndT K) (Common.one_le_succ t) hc g small

#print axioms cost_succ
#print axioms within_zero
#print axioms rise_within

end LeanProofs.IPRA.Analysis.RationalCovering
