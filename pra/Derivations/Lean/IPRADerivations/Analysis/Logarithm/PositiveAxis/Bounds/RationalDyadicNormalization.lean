import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalDyadicReciprocal
import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.Estimates.RationalProductNormalization

/-! # A rational product with dyadically normalized factors

The factors may be norms computed in different fields. The same
exponent e enters the separate bounds and the final recovery. -/

set_option autoImplicit false
set_option maxHeartbeats 780000

namespace LeanProofs.IPRA.Analysis.RationalDyadicRounding

open_ipra
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bound_congr bounded_product)
open RationalAlgebra (multiply_associative multiply_congr)
open RationalArithmetic (multiply)
open RationalFiniteProduct (product)
open RationalGaussianEmbedding (embed embed_multiply)
open RationalPrimeValuation (nonzero)
open RationalProductNormalization (factorCaps positiveRatios reciprocalCaps scaledProduct
  scaled_product_recover_code scaled_product_bound)
open RationalScalarPowerGaussianEmbedding (power)

variable {n : ℕ} {Γ : List (Fm PTm n)} {e N x R : PTm n} {f a b : PTm 2}

def normalized (R : PTm n) (f a b : PTm 2) (e N x : PTm n) :=
  multiply R (scaledProduct f (scalar a b) e N x)

theorem ratio_liveness (pos : Γ ⊢[PRAAx] positiveRatios a b N x) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      nonzero (inst2 (scalar a b) (var 0) (Syn.shift x))) := by
  ipra_enter [hi]
  have ab := pos.allOpen.wk.impE hi
  simp only [inst2,subst_scalar]
  exact scalar_nonzero ab.andE₁ ab.andE₂

theorem ratio_reciprocals (pos : Γ ⊢[PRAAx] positiveRatios a b N x) :
    Γ ⊢[PRAAx] reciprocalCaps (scalar a b) a b N x := by
  unfold reciprocalCaps
  ipra_enter [hi]
  have ab := pos.allOpen.wk.impE hi
  simp only [inst2,subst_scalar]
  exact reciprocal_bound ab.andE₁ ab.andE₂

theorem normalized_bound {U V : PTm n} (hV : Γ ⊢[PRAAx] le one V)
    (hR : Γ ⊢[PRAAx] bounded (embed R) U V)
    (pos : Γ ⊢[PRAAx] positiveRatios a b N x) (caps : Γ ⊢[PRAAx] factorCaps f a b e N x) :
    Γ ⊢[PRAAx] bounded (embed (normalized R f a b e N x)) U V := by
  have bound := scaled_product_bound pos caps (ratio_reciprocals pos)
  exact bound_congr (embed_multiply _ _).eqSymm (Common.mul_one_right U) (Common.mul_one_right V)
    (bounded_product _ _ _ _ _ _ hV (le_refl one) hR bound)

theorem normalized_recover (R : PTm n) (f : PTm 2) (e : PTm n)
    (pos : Γ ⊢[PRAAx] positiveRatios a b N x) :
    Γ ⊢[PRAAx] multiply (normalized R f a b e N x) (power (product (scalar a b) N x) e) ≐
      multiply R (product f N x) :=
  (multiply_associative _ _ _).eqTrans
    (multiply_congr (.eqRefl R) (scaled_product_recover_code (ratio_liveness pos)))

#print axioms ratio_liveness
#print axioms ratio_reciprocals
#print axioms normalized_bound
#print axioms normalized_recover

end LeanProofs.IPRA.Analysis.RationalDyadicRounding
