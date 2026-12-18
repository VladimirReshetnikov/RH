import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalGridReading

/-! # Factoring the two coefficients in a repeated grid -/

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace LeanProofs.IPRA.Analysis.RationalCenteredFrame

open_ipra
open ComplexLogarithmRemainder (oneCode)
open GaussianExponentialRealPartMajorant (embed_natural)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalHorner (qmul ofGaussian)
open GaussianRationalNaturalScale (naturalPoint)
open GaussianRationalSyntheticBounds (natCode)
open GaussianRationalSyntheticDivision (qmul_congr)
open RationalArgmin (rationalEq)
open RationalArithmetic (multiply)
open RationalDivision (reciprocal rationalEq_of_eq rationalEq_refl rationalEq_recode
  rationalEq_trans rationalEq_symm multiply_zero_left multiply_one_left)
open RationalGaussianEmbedding (embed embed_multiply embed_congr rational_equal_of_embed scalarZero)
open RationalMatrixAlgebra (identityMat_diag identityMat_off)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {q p L R X Y U V : PTm n}

theorem grid_coefficient
    (hq : Γ ⊢[PRAAx] le one q) (hp : Γ ⊢[PRAAx] le one p) (hR : Γ ⊢[PRAAx] le one R)
    (count : Γ ⊢[PRAAx] L ≐ R*(q*p))
    (first : Γ ⊢[PRAAx] embed U ≐ qmul (qmul (naturalPoint (pred q)) (ofGaussian oneCode q)) (embed X))
    (second : Γ ⊢[PRAAx] embed V ≐ qmul (qmul (naturalPoint (pred p)) (ofGaussian oneCode p)) (embed Y)) :
    Γ ⊢[PRAAx] rationalEq
      (multiply (multiply (natCode (pred q*pred p)) (reciprocal (natCode L))) (multiply X Y))
      (multiply (reciprocal (natCode R)) (multiply U V)) := by
  have hL := le_congr (.eqRefl _) count.eqSymm
    (Common.one_le_mul _ _ hR (Common.one_le_mul _ _ hq hp))
  have left := (embed_multiply _ _).eqTrans
    (qmul_congr (embed_natural (pred q*pred p)) (embed_inverse hL))
  have right := (embed_multiply _ _).eqTrans (qmul_congr first second)
  refine rational_equal_of_embed _ _ ((embed_multiply _ _).eqTrans
    ((qmul_congr left (embed_multiply X Y)).eqTrans ?_))
  refine Prf.eqTrans ?_ ((embed_multiply _ _).eqTrans (qmul_congr (embed_inverse hR) right)).eqSymm
  unfold naturalPoint
  ipra_gauss_eq with [hq,hp,hL,hR,count]

variable {M i j u v a b c d : PTm n}

theorem repeatedGrid_same
    (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j M)
    (hu : Γ ⊢[PRAAx] lt u R) (hv : Γ ⊢[PRAAx] lt v R)
    (ha : Γ ⊢[PRAAx] lt a q) (hb : Γ ⊢[PRAAx] lt b p)
    (hc : Γ ⊢[PRAAx] lt c q) (hd : Γ ⊢[PRAAx] lt d p)
    (same : Γ ⊢[PRAAx] i ≐ j) :
    Γ ⊢[PRAAx] rationalEq (cell (repeatedGrid q p R M)
      (i*(R*(q*p))+(u*(q*p)+(a*p+b))) (j*(R*(q*p))+(v*(q*p)+(c*p+d))))
      (multiply (reciprocal (natCode R))
        (multiply (cell (center q) a c) (cell (center p) b d))) :=
  rationalEq_trans (rationalEq_of_eq ((repeatedGrid_at hi hj hu hv ha hb hc hd).eqTrans
    ((RationalAlgebra.multiply_congr (identityMat_diag _ _ _ hi hj same) (.eqRefl _)).eqTrans
      (multiply_one_left _)))) (rationalEq_recode _)

theorem repeatedGrid_different
    (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j M)
    (hu : Γ ⊢[PRAAx] lt u R) (hv : Γ ⊢[PRAAx] lt v R)
    (ha : Γ ⊢[PRAAx] lt a q) (hb : Γ ⊢[PRAAx] lt b p)
    (hc : Γ ⊢[PRAAx] lt c q) (hd : Γ ⊢[PRAAx] lt d p)
    (diff : Γ ⊢[PRAAx] neg (i ≐ j)) :
    Γ ⊢[PRAAx] cell (repeatedGrid q p R M)
      (i*(R*(q*p))+(u*(q*p)+(a*p+b))) (j*(R*(q*p))+(v*(q*p)+(c*p+d))) ≐ scalarZero :=
  (repeatedGrid_at hi hj hu hv ha hb hc hd).eqTrans
    ((RationalAlgebra.multiply_congr (identityMat_off _ _ _ hi hj diff) (.eqRefl _)).eqTrans
      (multiply_zero_left _))

#print axioms grid_coefficient
#print axioms repeatedGrid_same
#print axioms repeatedGrid_different

end LeanProofs.IPRA.Analysis.RationalCenteredFrame
