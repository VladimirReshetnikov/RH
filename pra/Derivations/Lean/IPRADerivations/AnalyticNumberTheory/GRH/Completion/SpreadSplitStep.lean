import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitOrbit
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSingularAffine

/-! Encode a translation by a scalar multiple of a support word.
Read the formula on every digit, including indices outside the
word. Such indices will represent fixed zero entries. -/

set_option autoImplicit false
set_option maxHeartbeats 180000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit

open_ipra exports
open SpreadSingular
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum
  (contract subst_contract boundedRange inverseLaw subst_boundedRange subst_inverseLaw)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def step (p m i k j : PTm n) := plusWord p m i (scaleWord p m j k)

ipra_subst step [subst_plusWord,subst_scaleWord]

theorem step_lt (p m i k j : PTm n) (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] lt (step p m i k j) (pw p m) :=
  padd_lt _ _ _ _ (le_trans Common.one_le_two hp)

theorem read_step (p m i k j d : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hd : Γ ⊢[PRAAx] lt d m) :
    Γ ⊢[PRAAx] digit p (step p m i k j) d ≐ rem (digit p i d + j * digit p k d) p := by
  have pos := le_trans Common.one_le_two hp
  have e := psmul_coef p m j k pos hd
  exact (padd_coef p m i (scaleWord p m j k) pos hd).eqTrans
    (rem_add_congr (Common.pos_of_two_le hp) (.eqRefl _) (rem_eq_of_eq_rem (Common.pos_of_two_le hp) e))

theorem step_digit (p m i k j d : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hi : Γ ⊢[PRAAx] lt i (pw p m)) (hk : Γ ⊢[PRAAx] lt k (pw p m)) :
    Γ ⊢[PRAAx] digit p (step p m i k j) d ≐ rem (digit p i d + j * digit p k d) p := by
  ipra_cases (lt_or_le d m) as [low,high] with [hp,hi,hk]
  · exact read_step _ _ _ _ _ _ hp low
  · have pos := le_trans Common.one_le_two hp
    refine (coef_high_zero pos (step_lt p m i k j hp) high).eqTrans (Prf.eqSymm ?_)
    refine Prf.eqTrans (congrAp2 remF ?_ (.eqRefl _)) (rem_zero _)
    exact (congrAdd (coef_high_zero pos hi high)
      (mul_eq_zero_of_right (coef_high_zero pos hk high))).eqTrans (add_zero _)

theorem step_back (p m i k j : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hi : Γ ⊢[PRAAx] lt i (pw p m)) :
    Γ ⊢[PRAAx] diff p m (step p m i k j) (scaleWord p m j k) ≐ i ⋏
      step p m (diff p m i (scaleWord p m j k)) k j ≐ i := by
  let v := scaleWord p m j k
  have pos := le_trans Common.one_le_two hp
  have e := padd_neg p m pos v
  refine .andI ?_ ?_
  · exact (padd_assoc p m pos i v (pneg p m v)).eqTrans
      ((plus_congr p m (.eqRefl i) e).eqTrans (padd_zero_right p m pos hi))
  · exact (padd_assoc p m pos i (pneg p m v) v).eqTrans
      ((plus_congr p m (.eqRefl i) ((padd_comm p m pos (pneg p m v) v).eqTrans e)).eqTrans
        (padd_zero_right p m pos hi))

#print axioms step_digit
#print axioms step_back

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
