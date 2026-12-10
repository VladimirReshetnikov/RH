import IPRADerivations.Analysis.Exponential.PositiveAxis.FiniteEstimates.GaussianPositiveExponentialOrder

/-! The finite exponential pays the signed far-cutoff floor charge. -/

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SignedFarCutoffFloorPayment

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianPositiveExponentialOrder (radius_real_representation)
open GaussianPositiveExponentialTermBound (actual_positive_fraction original_term_le term_fraction)
open GaussianRationalHorner (positive_product)
open GaussianRationalPolynomialExponential (scalarSum factorial_positive)
open Products (fact)
open RationalArgmin (rationalLE rationalLE_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- For a window starting at `A`, place ratio `C/U ≤ A^6`, and exponent
`W = a/b ≥ A`, the finite exponential of `W` pays the scaled floor
charge `2*(1+12*C/U)*A^B`. The `(B+7)`-th term suffices once
`26*(B+7)! ≤ A`. -/
theorem signed_floor_charge_le_finite_exponential (A B C U a b K : PTm n)
    (hU : Γ ⊢[PRAAx] le one U) (hb : Γ ⊢[PRAAx] le one b)
    (hC : Γ ⊢[PRAAx] le C (U*pw A (num 6))) (hW : Γ ⊢[PRAAx] le (A*b) a)
    (hK : Γ ⊢[PRAAx] le (succ (num 6+B)) K)
    (hA : Γ ⊢[PRAAx] le (num 26*fact (succ (num 6+B))) A) :
    Γ ⊢[PRAAx] rationalLE (fstT (radiusPoint (two*(U+num 12*C)*pw A B) U))
      (fstT (scalarSum (radiusPoint a b) K)) := by
  let k := num 6+B; let j := succ k; let F := fact j; let P := pw A (num 6); let Q := pw A B
  let T := two*(U+num 12*C)*Q; let D := F*pw b j
  have powP : Γ ⊢[PRAAx] le one P :=
    pw_one_le (le_trans (positive_product _ _ (Common.one_le_succ (num 25)) (factorial_positive j)) hA) (num 6)
  have hC' : Γ ⊢[PRAAx] le C (U*P) := hC; have hA' : Γ ⊢[PRAAx] le (num 26*F) A := hA
  have pp : Γ ⊢[PRAAx] P*Q*A ≐ pw A j :=
    (congrMul (pw_add A (num 6) B).eqSymm (.eqRefl A)).eqTrans (pw_succ A k).eqSymm
  have full : Γ ⊢[PRAAx] le (T*F) (U*pw A j) := by
    dsimp only [T]
    ipra_le 𝔞 U * 𝔞 P * 𝔞 Q * sl hA' + 2 * 𝔞 U * 𝔞 Q * 𝔞 F * sl powP + 24 * 𝔞 Q * 𝔞 F * sl hC' with 𝔞 U * natEq pp
  have arg : Γ ⊢[PRAAx] le (pw A j*pw b j) (pw a j) :=
    le_congr (pw_mul_bases A b j) (.eqRefl _) (pw_le_pw j hW)
  have hD : Γ ⊢[PRAAx] le one D := positive_product _ _ (factorial_positive j) (pw_one_le hb j)
  exact RationalArgmin.transitive
    (rationalLE_congr (.eqRefl _) (congrFst (term_fraction a b j hb)).eqSymm
      (GaussianRationalMetric.comparison_of_cleared (fstT (radiusPoint T U)) (fstT (radiusPoint (pw a j) D))
        T (pw a j) U D hU hD (radius_real_representation _ _ hU) (radius_real_representation _ _ hD)
        (by dsimp only [D]; ipra_le 𝔞 U * sl arg + 𝔞 (pw b j) * sl full)))
    (original_term_le (radiusPoint a b) j K (actual_positive_fraction a b hb) hK)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SignedFarCutoffFloorPayment
