import IPRADerivations.Analysis.Polynomials.RootFinding.Reconstruction.MonicReduction.GaussianRationalMonicProductRemainder
import IPRADerivations.Analysis.Polynomials.RootFinding.Reconstruction.RootProducts.GaussianPowerFactorDerivativeProduct

/-! # The actual reduced cyclotomic derivative and cofactor multiply to the order -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianPowerFactorDerivativeRemainder

open_ipra
open GaussianPowerFactorDerivativeProduct
  (derivativeProductQuotient derivative_product_quotient_length derivative_product_evaluation subst_derivativeProductQuotient)
open GaussianPowerFactorMonicQuotient (cofactor cofactor_length zeroRemainder subst_cofactor subst_zeroRemainder)
open GaussianRationalEulerDerivative (eulerCoefficients euler_length subst_eulerCoefficients)
open GaussianRationalHorner (evaluate canonical canonical_congr)
open GaussianRationalMonicProductRemainder
  (productDecomposition reducedProductRemainder reduced_product_coefficients)
open GaussianRationalMonicReduction
  (singleton singleton_length singleton_lookup constant constant_length constant_evaluation subst_singleton subst_constant)
open GaussianRationalPolynomialProduct (product_evaluation)
open GaussianRationalNaturalScale (naturalPoint subst_naturalPoint)
open GaussianRationalSyntheticDivision (qone qadd_congr canonicalCoefficients subst_qone)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "entry" => Foundations.MasterCertificate.entry
local notation "length" => Foundations.SequenceComposition.length
local notation "subst_entry" => Foundations.MasterCertificate.subst_entry
local notation "subst_length" => Foundations.SequenceComposition.subst_length

private theorem singleton_canonical (a : PTm n) (h : Γ ⊢[PRAAx] canonical a) :
    Γ ⊢[PRAAx] canonicalCoefficients (singleton a) := by
  unfold canonicalCoefficients
  ipra_enter [hi] with [h] using [subst_entry, subst_length, subst_singleton, GaussianRationalHorner.subst_canonical]
  let a₁ := Syn.shift a
  let i : PTm (n+1) := var 0
  have j : _ ⊢[PRAAx] i ≐ zero := le_antisymm
    ((succ_monus_succ _ _).eqSymm.eqTrans (lt_congr (.eqRefl _) (singleton_length a₁) hi)) (zero_le _)
  exact canonical_congr ((Foundations.SequenceComposition.entry_congr (.eqRefl _) j).eqTrans (singleton_lookup a₁)) h

/-- The existing monic reductions of `X F′` and the computed power-factor
cofactor multiply modulo F to the literal constant `k+1` at every stored row. -/
theorem derivative_product_remainder_coefficients (F m k : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hF : Γ ⊢[PRAAx] length F ≐ succ m) (lead : Γ ⊢[PRAAx] entry F zero ≐ qone)
    (hZero : Γ ⊢[PRAAx] zeroRemainder F m k) :
    let R := reducedProductRemainder F (eulerCoefficients F m) (cofactor F m k) m m (succ (succ k))
    let C := constant (naturalPoint (succ k)) m
    Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift m) ⟶ entry (Syn.shift R) (var 0) ≐ entry (Syn.shift C) (var 0)) := by
  let X := eulerCoefficients F m
  let H := cofactor F m k
  let M := succ (succ k)
  let K := succ k
  let W := derivativeProductQuotient H M K
  let C := constant (naturalPoint K) m
  have point : Γ ⊢[PRAAx] canonical (naturalPoint K) := GaussianRationalHorner.ofGaussian_canonical _ _ (le_refl _)
  have canon : Γ ⊢[PRAAx] canonicalCoefficients C :=
    GaussianPolynomialMonicCompanion.pad_canonical _ _ (singleton_canonical _ point)
  have rows : Γ ⊢[PRAAx] productDecomposition F X H W C := by
    unfold productDecomposition
    ipra_enter with [hm, hF, lead, hZero, point]
      using [X, H, M, K, W, C, subst_length, subst_entry, subst_qone, subst_cofactor, subst_zeroRemainder,
        subst_eulerCoefficients, subst_derivativeProductQuotient, subst_constant, subst_naturalPoint,
        GaussianRationalHorner.subst_canonical]
    let sh := fun u : PTm n => Syn.shift u
    let z : PTm (n+1) := var 0
    have prod := (product_evaluation (Γ := Γ.map Fm.shift) (eulerCoefficients (sh F) (sh m)) (cofactor (sh F) (sh m) (sh k))
      (sh m) (succ (succ (sh k))) z (euler_length _ _) (cofactor_length _ _ _)).eqSymm
    have const := (constant_evaluation (naturalPoint (succ (sh k))) (sh m) z).eqTrans
      (GaussianTranslatedNonconstant.recode_eq _ point)
    exact prod.eqTrans ((derivative_product_evaluation (sh F) (sh m) (sh k) z hm hF lead hZero).eqTrans
      (qadd_congr (.eqRefl _) const.eqSymm))
  exact reduced_product_coefficients F X H W C m m M M hm hF lead (euler_length F m)
    (cofactor_length F m k) (derivative_product_quotient_length H M K)
    (constant_length _ _ hm) canon rows

end LeanProofs.IPRA.Analysis.GaussianPowerFactorDerivativeRemainder
