import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCenteredGrid
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalKroneckerAssociation
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalNaturalScaling
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.GaussianScaledProduct

/-! # Entries of the repeated centered grid

An entry is zero off a diagonal block. Inside one block it is the
product of two centered coordinates divided by the repetition count. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.Analysis.RationalCenteredFrame

open_ipra
open ComplexLogarithmRemainder (oneCode)
open GaussianExponentialRealPartMajorant (embed_natural)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalHorner (qmul qzero ofGaussian)
open GaussianRationalMetric (qsub)
open GaussianRationalNaturalScale (naturalPoint)
open GaussianRationalSyntheticBounds (natCode)
open GaussianRationalSyntheticDivision (qmul_congr qone qadd_congr qsub_congr)
open RationalAlgebra (multiply_congr)
open RationalArgmin (rationalEq)
open RationalArithmetic (multiply)
open RationalDeterminantOrder (allOnes allOnes_at)
open RationalDivision (reciprocal subtract rationalEq_refl rationalEq_of_eq rationalEq_trans
  rationalEq_symm rationalEq_recode multiply_one_right multiply_reciprocal_right
  multiply_rationalEq_congr multiply_zero_left multiply_one_left)
open RationalGaussianEmbedding (embed embed_multiply embed_one embed_zero embed_add embed_negative
  embed_equal embed_congr scalarOne scalarZero)
open RationalKroneckerProduct (matKron_read_pair)
open RationalLocalInversion (scaleMat_at)
open RationalMatrixAlgebra (identityMat identityMat_diag identityMat_off)
open RationalMatrixTraceAndProjectors (matSub_at)
open RationalNaturalScaling (nat_nonzero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem embed_inverse {q : PTm n} (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] embed (reciprocal (natCode q)) ≐ ofGaussian oneCode q := by
  have h : Γ ⊢[PRAAx] qmul (naturalPoint q) (embed (reciprocal (natCode q))) ≐ qone :=
    (qmul_congr (embed_natural q).eqSymm (.eqRefl _)).eqTrans
      ((embed_multiply _ _).eqSymm.eqTrans ((embed_congr
        (multiply_reciprocal_right _ (nat_nonzero _ hq))).eqTrans embed_one))
  unfold naturalPoint at h
  ipra_gauss_eq with [h,hq]

theorem average_at {q a c : PTm n} (ha : Γ ⊢[PRAAx] lt a q) (hc : Γ ⊢[PRAAx] lt c q) :
    Γ ⊢[PRAAx] rationalEq (cell (average q) a c) (reciprocal (natCode q)) := by
  refine rationalEq_trans (rationalEq_of_eq ((scaleMat_at _ (allOnes q) q q a c ha hc).eqTrans
    (multiply_congr (.eqRefl _) (allOnes_at ha hc)))) ?_
  exact rationalEq_trans (rationalEq_of_eq (multiply_one_right _)) (rationalEq_recode _)

theorem center_at {q a c : PTm n} (hq : Γ ⊢[PRAAx] le one q)
    (ha : Γ ⊢[PRAAx] lt a q) (hc : Γ ⊢[PRAAx] lt c q) :
    Γ ⊢[PRAAx] embed (cell (center q) a c) ≐
      qsub (embed (cell (identityMat q) a c)) (ofGaussian oneCode q) := by
  refine (embed_congr (matSub_at _ _ _ _ _ _ ha hc)).eqTrans ((embed_add _ _).eqTrans ?_)
  have av := (embed_equal _ _ (average_at ha hc)).eqTrans (embed_inverse hq)
  exact (qadd_congr (.eqRefl _) (embed_negative _)).eqTrans (qsub_congr (.eqRefl _) av)

variable {q p R M i j u v a b c d : PTm n}

theorem repeatedGrid_at
    (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j M)
    (hu : Γ ⊢[PRAAx] lt u R) (hv : Γ ⊢[PRAAx] lt v R)
    (ha : Γ ⊢[PRAAx] lt a q) (hb : Γ ⊢[PRAAx] lt b p)
    (hc : Γ ⊢[PRAAx] lt c q) (hd : Γ ⊢[PRAAx] lt d p) :
    Γ ⊢[PRAAx] cell (repeatedGrid q p R M)
      (i*(R*(q*p))+(u*(q*p)+(a*p+b))) (j*(R*(q*p))+(v*(q*p)+(c*p+d))) ≐
        multiply (cell (identityMat M) i j) (multiply (reciprocal (natCode R))
          (multiply (cell (center q) a c) (cell (center p) b d))) := by
  have h₁ := Order.mul_add_lt_mul ha hb
  have h₂ := Order.mul_add_lt_mul hc hd
  refine (matKron_read_pair _ _ _ _ hi hj (Order.mul_add_lt_mul hu h₁)
    (Order.mul_add_lt_mul hv h₂)).eqTrans (multiply_congr (.eqRefl _) ?_)
  refine (matKron_read_pair _ _ _ _ hu hv h₁ h₂).eqTrans ?_
  exact multiply_rationalEq_congr (average_at hu hv)
    (rationalEq_of_eq (matKron_read_pair _ _ _ _ ha hc hb hd))

#print axioms embed_inverse
#print axioms center_at
#print axioms repeatedGrid_at

end LeanProofs.IPRA.Analysis.RationalCenteredFrame
