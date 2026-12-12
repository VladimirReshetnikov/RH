import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadTranslatedGram

/-! The covariance test only depends on the squared magnitude of
each cross Gram entry. This allows unit phases in the translation
law and does not require equality of the individual coefficients. -/

set_option autoImplicit false
set_option maxHeartbeats 300000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadTranslatedTable

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalMetric (qnormSq qnormSq_represents comparison_to_cleared)
open ComplexLogarithmRemainder (normSq normSq_eval eval_re_code eval_im_code)
open RationalArgmin (rationalLE)
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_sq)
open LeanProofs.IPRA.Probability.Variance (ad)
open SpreadGramEntries (Coordinates channel)
open SpreadGramDiagonal (magnitude)
open SpreadGramCovariance (data normBody)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem numerator_at (X : Coordinates) (u y : PTm n) :
    Γ ⊢[PRAAx] inst2 (normBody X) u y ≐ normSq (packed X u y) := by
  have mag (f : ZB3) : inst2 (magnitude f) u y = zabs (f.rows.val u y) := by
    simp only [inst2,magnitude,zabs,ad,ZB3.rows,ZB.val,PTm.subst_add,PTm.subst_monus]
  unfold normBody
  rw [inst2_addBody]
  have mul (a : PTm 2) : inst2 (a*a) u y = inst2 a u y*inst2 a u y := by simp [inst2]
  rw [mul,mul,mag,mag]
  apply deriveNat
  simp only [packed,normSq_eval,eval_re_code,eval_im_code,Q.mk_add,map_add,zabs_sq,pow_two]

theorem compare_norm (X : Coordinates) (Y Z Y' Z' L G d g h g' h' x y R i j : PTm n)
    (hY : Γ ⊢[PRAAx] clears X Y L d g x R) (hZ : Γ ⊢[PRAAx] clears X Z L d h x R)
    (hY' : Γ ⊢[PRAAx] clears X Y' L d g' y R) (hZ' : Γ ⊢[PRAAx] clears X Z' L d h' y R)
    (hR : Γ ⊢[PRAAx] le one R) (hi : Γ ⊢[PRAAx] lt i d) (hj : Γ ⊢[PRAAx] lt j d)
    (hh : Γ ⊢[PRAAx] lt h G) (hh' : Γ ⊢[PRAAx] lt h' G)
    (e : Γ ⊢[PRAAx] rationalLE (qnormSq (productAt Y Z L d i j))
      (qnormSq (productAt Y' Z' L d i j))) :
    Γ ⊢[PRAAx] le (inst2 (normBody X) (index G d g i h j) (data G d L x))
      (inst2 (normBody X) (index G d g' i h' j) (data G d L y)) := by
  have h2 := Common.one_le_mul _ _ hR hR
  have u := qnormSq_represents _ _ _ h2 (gram_at X Y Z L G d g h x R i j hY hZ hR hi hj hh)
  have v := qnormSq_represents _ _ _ h2 (gram_at X Y' Z' L G d g' h' y R i j hY' hZ' hR hi hj hh')
  have paid := comparison_to_cleared _ _ _ _ _ _ u v e
  refine le_congr (numerator_at _ _ _).eqSymm (numerator_at _ _ _).eqSymm
    (Common.mul_cancel_le (Common.one_le_mul _ _ h2 h2) ?_)
  exact le_congr (.eqRefl _) (mul_comm _ _) paid

#print axioms compare_norm

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadTranslatedTable
