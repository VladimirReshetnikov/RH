import IPRADerivations.Analysis.Polynomials.Horner.MonicDivision.RationalCompressedTable
import IPRADerivations.Analysis.Polynomials.Products.RationalDiagonalColumns
import IPRADerivations.Analysis.Polynomials.Products.RationalIntegralReduction

/-! # Local coefficient bounds for compressed polynomial tables

The modulus has ordinary integral coefficients. Horner reduction
therefore preserves the original multiplier on each polynomial,
and resizing copies the resulting coefficients or inserts zeros. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalScalarRows

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open GaussianPolynomialDeterminantTerms (subst_cell)
open RationalIntegralColumns (weightedTail weightedRow weighted_at subst_weightedTail
  tailColumns tailRow tail_at subst_tailColumns)
open RationalIntegralBuffers (coefficients subst_coefficients)
open RationalPolynomialDiagonal (weighted_resize integral_resize)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p b F m X A h k l e : PTm n}

theorem weighted_compress (d : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hm : Γ ⊢[PRAAx] le one m) (hf : Γ ⊢[PRAAx] coefficients p F m)
    (hx : Γ ⊢[PRAAx] RationalWeightedLocal.coefficients p b X (succ e)) :
    Γ ⊢[PRAAx] RationalWeightedLocal.coefficients p b (compress F m X e d) (succ d) :=
  weighted_resize d hp (RationalWeightedReduction.output _ _ _ _ _ _ hp hm
    (shaped _ _) (shaped _ _) (RationalMonicBasisTest.field _ _ _ hf)
    (RationalWeightedCompanion.field _ _ _ _ hx))

theorem weighted_compressed_tail (d : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hm : Γ ⊢[PRAAx] le one m) (hf : Γ ⊢[PRAAx] coefficients p F m)
    (ha : Γ ⊢[PRAAx] weightedTail p b A h k l e) :
    Γ ⊢[PRAAx] weightedTail p b (compressedTable F m A h l e d) h k l d := by
  unfold weightedTail weightedRow
  ipra_enter [hi,hj,hk] with [hp,hm,hf,ha] using [subst_prime,subst_coefficients,
    subst_weightedTail,subst_compressedTable,subst_cell,RationalWeightedLocal.subst_coefficients]
  ipra_rw [compressed_at _ _ _ _ _ _ _ _ _ hi hj] using [RationalWeightedLocal.subst_coefficients]
  exact weighted_compress _ hp hm hf (weighted_at ha hi hj hk)

theorem integral_compress (d : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hm : Γ ⊢[PRAAx] le one m) (hf : Γ ⊢[PRAAx] coefficients p F m)
    (hx : Γ ⊢[PRAAx] coefficients p X (succ e)) :
    Γ ⊢[PRAAx] coefficients p (compress F m X e d) (succ d) :=
  integral_resize d hp (RationalIntegralReduction.output _ _ _ _ _ hp hm
    (shaped _ _) (shaped _ _) (RationalMonicBasisTest.field _ _ _ hf)
    (RationalMonicBasisTest.field _ _ _ hx))

theorem integral_compressed_tail (d : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hm : Γ ⊢[PRAAx] le one m) (hf : Γ ⊢[PRAAx] coefficients p F m)
    (ha : Γ ⊢[PRAAx] tailColumns p A h k l e) :
    Γ ⊢[PRAAx] tailColumns p (compressedTable F m A h l e d) h k l d := by
  unfold tailColumns tailRow
  ipra_enter [hi,hj,hk] with [hp,hm,hf,ha] using [subst_prime,subst_coefficients,
    subst_tailColumns,subst_compressedTable,subst_cell]
  ipra_rw [compressed_at _ _ _ _ _ _ _ _ _ hi hj] using [subst_coefficients]
  exact integral_compress _ hp hm hf (tail_at ha hi hj hk)

#print axioms integral_compress
#print axioms integral_compressed_tail
#print axioms weighted_compress
#print axioms weighted_compressed_tail

end LeanProofs.IPRA.Analysis.RationalScalarRows
