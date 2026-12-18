import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalChainValuation
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCalibratedDeterminants
import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.FactorOperations.RationalQuotientProduct

/-! # Exact scalar reduction of a pair of calibrated volumes

If the products of normalization constants coincide, the quotient is
the scalar ratio to the common dimension times the product of the
step ratios. This holds as a rational identity before taking valuations. -/

set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 23000

namespace LeanProofs.IPRA.Analysis

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.PhiLower (prime_two)
open RationalArgmin (rationalEq)
open RationalArithmetic (multiply)
open RationalDividedPowers (shuffle distributed power_rationalEq_congr)
open RationalDivision (divide divide_multiply_right divide_of_product divide_rationalEq_congr
  multiply_rationalEq_congr rationalEq_of_eq rationalEq_refl rationalEq_symm rationalEq_trans)
open RationalLiftChainExchange (ratProd triProd nonzero_ratProd)
open RationalLiftChainExchange renaming inst1 → readAt, subst_inst1 → subst_readAt
open RationalPrimeValuation (nonzero)
open RationalProductValues (regular pointwiseQuotient product_of_quotients)
open RationalScalarPowerGaussianEmbedding (power)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B D E T : PTm 2} {m x y z c e : PTm n}

namespace RationalChainVolume

theorem common_normalization {a b : PTm n} (c : PTm n)
    (ha : Γ ⊢[PRAAx] nonzero a) (he : Γ ⊢[PRAAx] nonzero e)
    (same : Γ ⊢[PRAAx] rationalEq a b) :
    Γ ⊢[PRAAx] divide c a ≐ multiply (divide c e) (divide e b) :=
  (divide_rationalEq_congr ha (restore_factor c he) same).eqTrans (divide_multiply_right _ _ _)

theorem quotient_volume (c k : PTm n) (ha : Γ ⊢[PRAAx] regular A m x)
    (hb : Γ ⊢[PRAAx] regular B m y) (he : Γ ⊢[PRAAx] nonzero e) (hr : Γ ⊢[PRAAx] regular E m y)
    (same : Γ ⊢[PRAAx] rationalEq (ratProd A m x) (ratProd B m y))
    (h : Γ ⊢[PRAAx] pointwiseQuotient D E T m x y z) :
    Γ ⊢[PRAAx] rationalEq (divide (volume A D c k m x) (volume B E e k m y))
      (multiply (power (divide c e) k) (ratProd T m z)) := by
  have u := common_normalization c (nonzero_ratProd _ _ _ ha) he same
  have p := (power_rationalEq_congr k (rationalEq_of_eq u)).eqTrans (distributed _ _ _)
  have nz := (value_volume (k := k) prime_two hb hr he (rationalEq_refl _)).andE₁
  exact divide_of_product nz (rationalEq_of_eq
    ((multiply_rationalEq_congr (rationalEq_of_eq p) (product_of_quotients h hr)).eqTrans
      (shuffle _ _ _ _)))

end RationalChainVolume

namespace RationalPulledMetric

open RationalChainVolume (individual volume)
open RationalScaledProducts (factors normalized_product)

theorem individual_scaled (A S : PTm 2) (d q : PTm 1) (m x : PTm n) :
    Γ ⊢[PRAAx] individual A S (scaledDet A S d q) d (readAt q x) m x := by
  unfold individual factors
  ipra_enter [_hi] using [subst_readAt]
  rw [scaledDet_at]
  exact rationalEq_refl _

theorem normalized_amount (S : PTm 2) (C : PTm 3) (d q Z : PTm 1)
    (ha : Γ ⊢[PRAAx] regular A m x) :
    Γ ⊢[PRAAx] levelAmount S C d q Z m x ≐ volume A (scaledDet A S d q)
      (multiply (readAt Z x) (triProd C zero m x)) (readAt d x) m x :=
  normalized_product _ (individual_scaled A S d q m x) (nonzero_ratProd _ _ _ ha)

#print axioms RationalChainVolume.common_normalization
#print axioms RationalChainVolume.quotient_volume
#print axioms individual_scaled
#print axioms normalized_amount

end RationalPulledMetric
end LeanProofs.IPRA.Analysis
