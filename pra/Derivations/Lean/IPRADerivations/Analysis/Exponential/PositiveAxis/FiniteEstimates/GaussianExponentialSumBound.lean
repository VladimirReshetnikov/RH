import IPRADerivations.Analysis.Exponential.PositiveAxis.FiniteEstimates.GaussianPositiveExponentialTermBound
import IPRADerivations.Analysis.FiniteOperations.FiniteProducts.GaussianPositiveScalarProductBound
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.GaussianNaturalFraction

/-! # Radius estimates for finite positive exponential sums

The rectangular product contains all terms through the chosen degree.
The remaining terms are nonnegative. In particular one upper bound for
the partial sum at x gives a squared bound for the partial sum at 2x. -/

set_option autoImplicit false
set_option maxHeartbeats 530000

namespace LeanProofs.IPRA.Analysis.GaussianPositiveExponentialProduct

open_ipra
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianNaturalFraction (radius_add_same)
open GaussianPolynomialDeterminantTerms (one_mul_canonical)
open GaussianPositiveExponentialTermBound (actual_positive_fraction)
open GaussianPositiveRealArithmetic (positive positive_add positive_multiply)
open GaussianPositiveScalarProductBound (product_bound_monotone)
open GaussianRationalFiniteSum (sum_canonical)
open GaussianRationalHorner (qadd qmul_canonical)
open GaussianRationalMetric (bounded subst_bounded)
open GaussianRationalPolynomialExponential (scalarSum scalarBody subst_scalarSum)
open GaussianRationalReciprocal (bound_congr bounded_product qone)
open RationalArgmin (rationalLE_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)} {u v K A B C D U V : PTm n}

theorem bounded_sum (hu : Γ ⊢[PRAAx] positive u) (hv : Γ ⊢[PRAAx] positive v)
    (hb : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le one D)
    (p : Γ ⊢[PRAAx] bounded (scalarSum u K) A B)
    (q : Γ ⊢[PRAAx] bounded (scalarSum v K) C D) :
    Γ ⊢[PRAAx] bounded (scalarSum (qadd u v) K) (A*C) (B*D) := by
  have pu := positive_scalar_sum u K hu
  have pv := positive_scalar_sum v K hv
  have ca := sum_canonical (Γ := Γ) scalarBody (succ K) (qadd u v)
  have cm := qmul_canonical (Γ := Γ) (scalarSum u K) (scalarSum v K)
  have order := rationalLE_congr (.eqRefl _) (real_product _ _ pv.andE₁).eqSymm
    (scalar_sum_submultiplicative u v K hu hv)
  have bound := bounded_product _ _ _ _ _ _ hb hd p q
  exact bound_congr (one_mul_canonical _ ca) (.eqRefl _) (.eqRefl _)
    (product_bound_monotone qone _ _ _ _ (Common.one_le_mul _ _ hb hd) ca cm
      (positive_scalar_sum _ _ (positive_add _ _ hu hv)) (positive_multiply _ _ pu pv).andE₁
      order (bound_congr (one_mul_canonical _ cm).eqSymm (.eqRefl _) (.eqRefl _) bound))

theorem bounded_double (hv : Γ ⊢[PRAAx] le one V) (hb : Γ ⊢[PRAAx] le one B)
    (p : Γ ⊢[PRAAx] bounded (scalarSum (radiusPoint U V) K) A B) :
    Γ ⊢[PRAAx] bounded (scalarSum (radiusPoint (U+U) V) K) (A*A) (B*B) := by
  have hu := actual_positive_fraction U V hv
  ipra_rw [(radius_add_same U U V hv).eqSymm] using [subst_bounded,subst_scalarSum]
  exact bounded_sum hu hu hb hb p p

#print axioms bounded_sum
#print axioms bounded_double

end LeanProofs.IPRA.Analysis.GaussianPositiveExponentialProduct
