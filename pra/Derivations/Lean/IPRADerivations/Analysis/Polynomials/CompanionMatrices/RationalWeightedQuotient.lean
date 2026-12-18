import IPRADerivations.Analysis.LinearAlgebra.Local.RationalScaledSolve
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicQuotient
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicResidueUnit
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalWeightedCompanion

/-! # Local weights on a quotient in the power basis

Only the first column of the multiplication matrix of the numerator
needs a bound. For an integral denominator the norm being a unit
preserves the weight. Otherwise the last Smith factor of the
denominator action gives a sufficient extra multiplier. -/

set_option autoImplicit false
set_option maxHeartbeats 310000

namespace LeanProofs.IPRA.Analysis.RationalMonicQuotient

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianPolynomialMonicCompanion (rowShape subst_rowShape)
open GaussianPolynomialMultiplicationMatrix (slot slot_range slot_complement)
open GaussianRationalMonicReduction (singleton_lookup)
open RationalArgmin (rationalEq)
open RationalArithmetic (multiply)
open RationalDivision (divide multiply_rationalEq_congr rationalEq_refl)
open RationalFullRankSolver (solve)
open RationalGaussianEmbedding (embed_congr embed_eq_iff)
open RationalIntegralBuffers (transfer)
open RationalLocalInversion (scaleMat subst_scaleMat scaleMat_at solve_prefix
  lastFactor scaled_solve smith_solve unit_solve)
open RationalMatrixAlgebra (matEq matMul identityMat integralRect integralRectRow integralRect_at
  subst_integralRect integralRect_of_integralMatrix cell_congr)
open RationalMonicReadback (first_cell)
open RationalMonicRepresentation (represented read read_at subst_read)
open RationalMonicScalarNorm (multiplicationMatrix subst_multiplicationMatrix norm)
open RationalPolynomialBuffersGaussianEmbedding (normalized)
open RationalPrimeValuation (value nonzero)
open RationalRowSpanGaussianEmbedding (matrix_lookup)
open RationalScalarRows (row_at)
open RationalWeightedLocal (coefficients weighted normalized_coefficients)
open RationalWeightedCompanion (rows subst_rows get)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p q s w F A B Y m : PTm n}

theorem numerator_column (hm : Γ ⊢[PRAAx] le one m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero) (ha : Γ ⊢[PRAAx] rowShape A m zero)
    (h : Γ ⊢[PRAAx] rows p q A m) :
    Γ ⊢[PRAAx] integralRect p (scaleMat q (multiplicationMatrix F A m) m one) m one := by
  unfold integralRect integralRectRow
  ipra_enter [hi,hj] with [hm,hf,ha,h] using [subst_rowShape,subst_rows,subst_scaleMat,
    subst_multiplicationMatrix]
  ipra_scope [i,j] sh Δ shifting [F,A,m,q]
  have hs := slot_range m' i hi
  have e := (matrix_lookup (multiplicationMatrix F' A' m') m' m' i zero hi hm).eqSymm.eqTrans
    ((RationalSquareComposition.get (represented F' A' m' hm hf ha) hi hm).eqTrans
      ((cell_congr (.eqRefl _) (slot_complement m' i hi).eqSymm (.eqRefl zero)).eqTrans
        (first_cell F' A' m' _ hs)))
  have ej := le_antisymm (Common.le_of_lt_succ hj) (zero_le _)
  have eq := (embed_congr (cell_congr (.eqRefl _) (.eqRefl i) ej)).eqTrans e
  exact transfer _ ((scaleMat_at q' _ m' one i j hi hj).eqTrans
    (multiply_rationalEq_congr (rationalEq_refl _) ((embed_eq_iff _ _).iffMp eq)))
    (get _ _ _ _ _ h hs)

theorem weighted_read {T : PTm n}
    (h : Γ ⊢[PRAAx] integralRect p (scaleMat q T m one) m one) :
    Γ ⊢[PRAAx] coefficients p q (normalized (read T m) m) m := by
  apply normalized_coefficients
  unfold coefficients
  ipra_enter [hi] with [h] using [subst_integralRect,subst_scaleMat,subst_read]
  ipra_scope i sh Δ shifting [T,m,q]
  have hs := slot_range m' i hi
  have e := ((entry_congr (row_at (read T' m') m' i hi) (.eqRefl zero)).eqTrans
    (singleton_lookup _)).eqSymm.eqTrans (read_at T' m' i hi)
  exact transfer _ ((RationalAlgebra.multiply_congr (.eqRefl q') e).eqTrans
    (scaleMat_at _ _ _ _ _ _ hs (le_refl one)).eqSymm)
    (integralRect_at h hs (le_refl one))

theorem weighted_of_inverse (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero) (ha : Γ ⊢[PRAAx] rowShape A m zero)
    (nz : Γ ⊢[PRAAx] nonzero (norm F B m))
    (inv : Γ ⊢[PRAAx] matEq (matMul Y (multiplicationMatrix F B m) m m m) (identityMat m) m m)
    (hi : Γ ⊢[PRAAx] integralRect p (scaleMat s Y m m) m m)
    (src : Γ ⊢[PRAAx] rows p w A m)
    (split : Γ ⊢[PRAAx] rationalEq q (multiply s w)) :
    Γ ⊢[PRAAx] coefficients p q (quotient F A B m) m :=
  weighted_read (scaled_solve hp (solve_prefix _ hm nz) inv hi (numerator_column hm hf ha src) split)

def cost (p F B m : PTm n) := lastFactor p (multiplicationMatrix F B m) m

ipra_subst cost [RationalLocalInversion.subst_lastFactor,subst_multiplicationMatrix]

theorem weighted_smith (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero) (ha : Γ ⊢[PRAAx] rowShape A m zero)
    (hb : Γ ⊢[PRAAx] rowShape B m zero)
    (f : Γ ⊢[PRAAx] RationalIntegralCompanion.rows p F m)
    (b : Γ ⊢[PRAAx] RationalIntegralCompanion.rows p B m)
    (nz : Γ ⊢[PRAAx] nonzero (norm F B m))
    (src : Γ ⊢[PRAAx] rows p (divide q (cost p F B m)) A m) :
    Γ ⊢[PRAAx] coefficients p q (quotient F A B m) m := by
  have int := RationalIntegralMultiplicationMatrix.matrix p F B m hp hm hf hb f b
  exact weighted_read (smith_solve hp hm (solve_prefix _ hm nz)
    (integralRect_of_integralMatrix int) nz (numerator_column hm hf ha src))

theorem weighted_unit (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero) (ha : Γ ⊢[PRAAx] rowShape A m zero)
    (hb : Γ ⊢[PRAAx] rowShape B m zero)
    (f : Γ ⊢[PRAAx] RationalIntegralCompanion.rows p F m)
    (b : Γ ⊢[PRAAx] RationalIntegralCompanion.rows p B m)
    (nz : Γ ⊢[PRAAx] nonzero (norm F B m))
    (unit : Γ ⊢[PRAAx] ZT.eq (value p (norm F B m)) (ZT.ofNat zero))
    (src : Γ ⊢[PRAAx] rows p q A m) :
    Γ ⊢[PRAAx] coefficients p q (quotient F A B m) m := by
  have int := RationalIntegralMultiplicationMatrix.matrix p F B m hp hm hf hb f b
  exact weighted_read (unit_solve hp (solve_prefix _ hm nz)
    (integralRect_of_integralMatrix int) nz unit (numerator_column hm hf ha src))

theorem weighted_modular {H : PTm n} (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (len : Γ ⊢[PRAAx] length F ≐ m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero) (ha : Γ ⊢[PRAAx] rowShape A m zero)
    (hb : Γ ⊢[PRAAx] rowShape B m zero) (hh : Γ ⊢[PRAAx] rowShape H m zero)
    (cert : Γ ⊢[PRAAx] RationalMonicResidueUnit.modularInverseCertificate p F B H m)
    (src : Γ ⊢[PRAAx] rows p q A m) :
    Γ ⊢[PRAAx] coefficients p q (quotient F A B m) m := by
  have unit := RationalMonicResidueUnit.modular_inverse_certificate_sound p F B H m hp hm len hf hb hh cert
  have int := RationalMonicPlaceIntegralCertificate.denominator_bit_sound _ _ _ cert.andE₁
  exact weighted_read (unit_solve hp (solve_prefix _ hm unit.andE₁)
    (integralRect_of_integralMatrix int) unit.andE₁ unit.andE₂ (numerator_column hm hf ha src))

#print axioms weighted_of_inverse
#print axioms weighted_smith
#print axioms weighted_unit
#print axioms weighted_modular

end LeanProofs.IPRA.Analysis.RationalMonicQuotient
