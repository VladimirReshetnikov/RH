import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCharacteristicVariation
import IPRADerivations.Analysis.Polynomials.Determinants.RationalEmbedding.RationalIntegralDeterminant
import IPRADerivations.Analysis.Polynomials.Determinants.RationalEmbedding.RationalPolynomialDeterminantTransport
import IPRADerivations.Analysis.Polynomials.Representation.GaussianEmbedding.RationalCartesianPolynomial

/-! # Local integrality of characteristic coefficients

Take the determinant of the rational pencil tI − A. Transport each of
its coefficients to the Gaussian characteristic polynomial, then read
the real component. This works at every prime, including p ≤ m. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 19000

namespace LeanProofs.IPRA.Analysis.RationalCharacteristicVariation

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalCharacteristicPolynomial (characteristicTable subst_characteristicTable
  table_lookup_at cell_head cell_tail)
open GaussianRationalFiberVandermonde (table subst_table)
open RationalArithmetic (negative subst_negative recode_guard)
open RationalCartesianPolynomial (linear subst_linear leading constant)
open RationalDeterminantPrimeIntegral (integral subst_integral integral_negative)
open RationalDivision (rationalEq_recode)
open RationalGaussianEmbedding (embed subst_embed embed_congr embed_negative negative_congr
  scalarOne scalarZero subst_scalarOne subst_scalarZero)
open RationalIntegralBuffers (transfer)
open RationalMatrixAlgebra
open RationalPolynomialDeterminantTransport (matrixEmbedded coefficient_transport)
open RationalRowSpanGaussianEmbedding (matrix subst_matrix matrix_lookup)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p A m i j k : PTm n}

private def pencilBody : PTm 3 :=
  linear (condVal (isEq (var 0) (var 1)) scalarOne scalarZero)
    (negative (cell (var 2) (var 0) (var 1)))

def pencil (A m : PTm n) := table pencilBody m m A

ipra_subst pencil [subst_table]

theorem pencil_at (A : PTm n) (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (pencil A m) i j ≐
      linear (condVal (isEq i j) scalarOne scalarZero) (negative (cell A i j)) := by
  ipra_table hi hj [pencilBody,subst_linear,subst_condVal,subst_isEq,subst_scalarOne,
    subst_scalarZero,subst_negative,subst_cell]

private theorem integral_slot (hp : Γ ⊢[PRAAx] prime p) (ha : Γ ⊢[PRAAx] integralRect p A m m)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) (hk : Γ ⊢[PRAAx] lt k two) :
    Γ ⊢[PRAAx] integral p (entry (cell (pencil A m) i j) k) := by
  ipra_cases (lt_or_eq_of_le (Common.le_of_lt_succ hk)) as [h₀,h₁] with [hp,ha,hi,hj]
  · exact transfer _ ((entry_congr (pencil_at A hi hj) (Order.eq_zero_of_lt_one h₀)).eqTrans
      (leading _ _)) (integral_choice (integral_one _ hp) (integral_zero _ hp))
  · exact transfer _ ((entry_congr (pencil_at A hi hj) h₁).eqTrans (constant _ _))
      (integral_negative _ _ hp (integralRect_at ha hi hj))

theorem pencil_integral (hp : Γ ⊢[PRAAx] prime p) (ha : Γ ⊢[PRAAx] integralRect p A m m) :
    Γ ⊢[PRAAx] RationalIntegralGram.matrix p (pencil A m) m m one := by
  unfold RationalIntegralGram.matrix RationalIntegralGram.row RationalIntegralBuffers.coefficients
  ipra_enter [hi,hj,hk] with [hp,ha] using [subst_prime,subst_integralRect,subst_integral,
    subst_entry,subst_cell,subst_pencil]
  exact integral_slot hp ha hi hj hk

private theorem embed_slot (A : PTm n) (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m)
    (hk : Γ ⊢[PRAAx] lt k two) :
    Γ ⊢[PRAAx] embed (entry (cell (pencil A m) i j) k) ≐
      entry (cell (characteristicTable (matrix A m m) m) i j) k := by
  have left := pencil_at A hi hj
  have right := table_lookup_at (matrix A m m) m i j hi hj
  ipra_cases (lt_or_eq_of_le (Common.le_of_lt_succ hk)) as [h₀,h₁] with [hi,hj,left,right]
  · have z := Order.eq_zero_of_lt_one h₀
    have e := ((entry_congr left z).eqTrans (leading _ _)).eqTrans (identityMat_at m i j hi hj).eqSymm
    exact (embed_congr e).eqTrans ((embed_identity_entry hi hj).eqTrans
      ((entry_congr right z).eqTrans (cell_head _ _ _)).eqSymm)
  · have e := (entry_congr left h₁).eqTrans (constant _ _)
    exact (embed_congr e).eqTrans ((embed_negative _).eqTrans
      ((negative_congr (matrix_lookup A m m i j hi hj).eqSymm).eqTrans
        ((entry_congr right h₁).eqTrans (cell_tail _ _ _)).eqSymm))

theorem pencil_embedded (A m : PTm n) : Γ ⊢[PRAAx]
    matrixEmbedded (pencil A m) (characteristicTable (matrix A m m) m) m one := by
  unfold matrixEmbedded RationalPolynomialMonicCompanionGaussianEmbedding.rowsEmbedded
    RationalPolynomialBuffersGaussianEmbedding.embeddedEntries
  ipra_enter [hi,hj,hk] using [subst_entry,subst_embed,subst_pencil,subst_characteristicTable,
    subst_matrix]
  exact embed_slot _ hi hj hk

theorem coeff_integral (hp : Γ ⊢[PRAAx] prime p) (ha : Γ ⊢[PRAAx] integralRect p A m m)
    (hi : Γ ⊢[PRAAx] le i m) : Γ ⊢[PRAAx] integral p (coeff A m i) := by
  have hs : Γ ⊢[PRAAx] le i (m * one) := le_congr (.eqRefl i) (by ipra_ring) hi
  have out := RationalIntegralDeterminant.output _ _ _ _ hp (pencil_integral hp ha)
  have e := coefficient_transport _ _ _ _ i (pencil_embedded A m) hs
  exact transfer _ ((congrFst e).eqSymm.eqTrans (fst_pair _ _))
    (integral_of_rationalEq hp (recode_guard _) (rationalEq_recode _)
      (RationalIntegralBuffers.get _ _ _ _ out (Common.lt_succ_of_le hs)))

#print axioms pencil_integral
#print axioms pencil_embedded
#print axioms coeff_integral

end LeanProofs.IPRA.Analysis.RationalCharacteristicVariation
