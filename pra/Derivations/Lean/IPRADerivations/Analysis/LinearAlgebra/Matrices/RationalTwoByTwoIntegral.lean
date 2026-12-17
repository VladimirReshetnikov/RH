import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTwoByTwo
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntegralProduct
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalIntegralBasisTrace

/-! # Integral two-by-two matrices and bases -/

set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalTwoByTwo

open_ipra

open LeanProofs.IPRA.Foundations.BackwardViability (bit_of_lt_two)
open LeanProofs.IPRA.Foundations.MasterCertificate (subst_entry)
open GaussianPolynomialDeterminantTerms (subst_cell)
open RationalArithmetic (negative)
open RationalDeterminantPrimeIntegral (integerMatrix subst_integerMatrix integerRow)
open RationalIntegralBlocks (integerBasis integer_identity)
open RationalIntegerNormalization (normalize_unit_denominator subst_normalize)
open RationalMatrixAlgebra
open RationalSupMetric (denominatorOf subst_denominatorOf)
open private den_congr from IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntegralBlocks

variable {n : ℕ} {Γ : List (Fm PTm n)} {a b c d A : PTm n}

theorem integer_negative (ha : Γ ⊢[PRAAx] denominatorOf a ≐ one) :
    Γ ⊢[PRAAx] denominatorOf (negative a) ≐ one := by
  unfold negative
  ipra_rw [ha] using [subst_denominatorOf,subst_normalize]
  exact normalize_unit_denominator _

theorem integer_square (ha : Γ ⊢[PRAAx] denominatorOf a ≐ one)
    (hb : Γ ⊢[PRAAx] denominatorOf b ≐ one)
    (hc : Γ ⊢[PRAAx] denominatorOf c ≐ one)
    (hd : Γ ⊢[PRAAx] denominatorOf d ≐ one) :
    Γ ⊢[PRAAx] integerMatrix (square a b c d) two := by
  unfold integerMatrix integerRow
  ipra_enter [hi,hj] with [ha,hb,hc,hd] using [subst_denominatorOf,subst_cell,subst_square]
  ipra_rcases bit_of_lt_two hi as iz | io with [hj,ha,hb,hc,hd]
  · ipra_rcases bit_of_lt_two hj as jz | jo with [iz,ha,hb]
    · exact den_congr ((cell_congr (.eqRefl _) iz jz).eqTrans (at00 _ _ _ _)) ha
    · exact den_congr ((cell_congr (.eqRefl _) iz jo).eqTrans (at01 _ _ _ _)) hb
  · ipra_rcases bit_of_lt_two hj as jz | jo with [io,hc,hd]
    · exact den_congr ((cell_congr (.eqRefl _) io jz).eqTrans (at10 _ _ _ _)) hc
    · exact den_congr ((cell_congr (.eqRefl _) io jo).eqTrans (at11 _ _ _ _)) hd

theorem integer_generators (ok : Γ ⊢[PRAAx] integerMatrix A two) :
    Γ ⊢[PRAAx] integerBasis (pair (identityMat two) A) two := by
  unfold integerBasis
  ipra_enter [hi] with [ok] using [subst_integerMatrix,subst_entry,subst_pair,subst_identityMat]
  ipra_scope i sh _
  ipra_rcases bit_of_lt_two hi as l | r with [ok]
  · ipra_rw [l,first _ (sh A)] using [subst_integerMatrix,subst_entry]
    exact integer_identity _
  · ipra_rw [r,second _ (sh A)] using [subst_integerMatrix,subst_entry]
    exact ok

#print axioms integer_square
#print axioms integer_generators

end LeanProofs.IPRA.Analysis.RationalTwoByTwo
