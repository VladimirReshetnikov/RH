import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitDualInversion
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSplitPointPair
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSplitComplement

/-! The support layout and its computed complement are perpendicular.
At every transposed pair of positions either the support digit
or the dual digit lies beyond the end of its word. -/

set_option autoImplicit false
set_option maxHeartbeats 275000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit

open_ipra exports
open SpreadSingular
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum
  (contract subst_contract boundedRange inverseLaw subst_boundedRange subst_inverseLaw)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open SpreadKrylov (cut subst_cut cut_before cut_after)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem disjoint_cell (D : PTm 3) (p N s m u w v l i j : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hw : Γ ⊢[PRAAx] lt w (pw p m))
    (hv : Γ ⊢[PRAAx] lt v (pw p (capacity N s))) (hl : Γ ⊢[PRAAx] lt l s)
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N) :
    let z := shapeData N s m u
    Γ ⊢[PRAAx] cell p N (layout D p N s w z) l i j *
      cell p N (layout (complement D) p N s v z) l j i ≐ zero := by
  intro z
  have pos := le_trans Common.one_le_two hp
  refine (congrMul (layout_cell D p N s w z l i j hp hl hi hj)
    (complement_cell D p N s m u v l i j hp hl hi hj)).eqTrans ?_
  ipra_cases (lt_or_le (inst3 D i j (pairT l z)) m) as [lo,high] with [pos,hw,hv]
  · apply mul_eq_zero_of_right
    ipra_rw [cut_before _ _ lo] using [subst_digit]
    exact coef_high_zero pos hv (le_refl _)
  · exact mul_eq_zero_of_left (coef_high_zero pos hw high)

theorem disjoint_pair (D : PTm 3) (p N s m u w v : PTm n)
    (f : Γ ⊢[PRAAx] field p N) (hw : Γ ⊢[PRAAx] lt w (pw p m))
    (hv : Γ ⊢[PRAAx] lt v (pw p (capacity N s))) :
    let z := shapeData N s m u
    Γ ⊢[PRAAx] tracePair p N s (layout D p N s w z) (layout (complement D) p N s v z) ≐ zero := by
  intro z
  have hp := f.andE₁
  refine at_no_point _ _ _ _ _ f ?_
  unfold onePoint placePoint rowPoint z
  ipra_enter [hl,hi,hj] with [hp,hw,hv] using [subst_cell,subst_layout,subst_shapeData,subst_capacity]
  refine (disjoint_cell _ _ _ _ _ _ _ _ _ _ _ hp hw hv hl hi hj).eqTrans (Prf.eqSymm ?_)
  exact mul_eq_zero_of_right (mul_eq_zero_of_right (mul_zero _))

theorem complement_perpendicular (D : PTm 3) (p N s m u : PTm n) (f : Γ ⊢[PRAAx] field p N) :
    Γ ⊢[PRAAx] perpendicular D (complement D) p N s m (capacity N s) (shapeData N s m u) := by
  unfold perpendicular annihilates
  ipra_enter [hw,hv] with [f] using [subst_field,subst_layout,subst_shapeData,subst_capacity,subst_tracePair]
  exact disjoint_pair _ _ _ _ _ _ _ _ f hw hv

#print axioms disjoint_cell
#print axioms disjoint_pair
#print axioms complement_perpendicular

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
