import IPRADerivations.Analysis.LinearAlgebra.Local.RationalAdjugateTransfer
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLatticeSpan
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPositiveDefiniteEquivalence

/-! # Normalizing the denominator of a lattice homothety

Suppose multiplication by X sends the lattice of B onto b times
the lattice of A. Put c = |det B|. Multiplying the reverse inclusion
by adj(B) and evaluating at the algebra unit gives an integral Y
with bY = cX. Both changes of generators work for Y and c. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalCosetCode

open_ipra
open RationalBlockTriangular (zeroMat)
open RationalDivision (rationalEq_refl)
open RationalIntegralAdjugate (weight adj subst_adj integral)
open RationalIntegralBlocks (integerRect integer_mul)
open RationalLevelBasis (cancel_scale)
open RationalLocalInversion (scaleMat scaleMat_mul_right scaleMat_congr_matEq scaleMat_comm)
open RationalMatrixAlgebra
open RationalOrthogonalBasis (vecZero)
open RationalPositiveDefiniteEquivalence (vecZero_congr_matEq vecZero_zeroMat matEq_zeroMat_of_vecZero)
open RationalSignedInteger (natCode)
open RationalStarAlgebraTraceForm (isRatAlg regRep regRep_scale regRep_congr_matEq algCoords_regRep)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d A B U V X Y b c : PTm n}

/-- Cancel a common change of scale in a matrix factorization. -/
theorem scaled_factor {P Q : PTm n} (hb : Γ ⊢[PRAAx] le one b)
    (p : Γ ⊢[PRAAx] matEq (scaleMat (natCode b) P d d) (scaleMat (natCode c) A d d) d d)
    (q : Γ ⊢[PRAAx] matEq (scaleMat (natCode b) Q d d) (scaleMat (natCode c) B d d) d d)
    (eq : Γ ⊢[PRAAx] matEq (matMul A U d d d) B d d) :
    Γ ⊢[PRAAx] matEq (matMul P U d d d) Q d d := by
  apply cancel_scale hb
  exact ipra_chain matEq_trans [
    matEq_symm (scaleMat_mul_right (natCode b) P U d d d),
    matMul_congr_left U d d d p,
    scaleMat_mul_right (natCode c) A U d d d,
    scaleMat_congr_matEq (rationalEq_refl _) eq,
    matEq_symm q]

theorem homothety_span (hb : Γ ⊢[PRAAx] le one b)
    (eq : Γ ⊢[PRAAx] matEq (scaleMat (natCode b) Y d one) (scaleMat (natCode c) X d one) d one)
    (span : Γ ⊢[PRAAx] sameLattice (matMul (regRep E d X) B d d d)
      (scaleMat (natCode b) A d d) d U V) :
    Γ ⊢[PRAAx] sameLattice (matMul (regRep E d Y) B d d d)
      (scaleMat (natCode c) A d d) d U V := by
  have rep := ipra_chain matEq_trans [
    matEq_symm (regRep_scale (Γ := Γ) (natCode b) E d Y),
    regRep_congr_matEq (E := E) eq,
    regRep_scale (natCode c) E d X]
  have p := ipra_chain matEq_trans [
    matEq_symm (scaleMat_mul_right (natCode b) (regRep E d Y) B d d d),
    matMul_congr_left B d d d rep,
    scaleMat_mul_right (natCode c) (regRep E d X) B d d d]
  have q := scaleMat_comm (Γ := Γ) (natCode b) (natCode c) A d d
  unfold sameLattice at span
  ipra_rcases span as ⟨iu,iv,f,g⟩
  exact .andI iu (.andI iv (.andI (scaled_factor hb p q f) (scaled_factor hb q p g)))

def homothetyNumerator (A B V e d : PTm n) :=
  matMul (matMul (matMul A V d d d) (adj B d) d d d) e d d one

ipra_subst homothetyNumerator [subst_matMul,subst_adj,one]

theorem homothety_numerator (alg : Γ ⊢[PRAAx] isRatAlg E e d)
    (ie : Γ ⊢[PRAAx] integerRect e d one) (ia : Γ ⊢[PRAAx] integerRect A d d)
    (ib : Γ ⊢[PRAAx] integerRect B d d) (pb : Γ ⊢[PRAAx] le one (weight B d))
    (span : Γ ⊢[PRAAx] sameLattice (matMul (regRep E d X) B d d d)
      (scaleMat (natCode b) A d d) d U V) :
    let Y := homothetyNumerator A B V e d
    Γ ⊢[PRAAx] integerRect Y d one ⋏
      matEq (scaleMat (natCode b) Y d one) (scaleMat (natCode (weight B d)) X d one) d one := by
  intro Y
  have iv := span.andE₂.andE₁
  have cross := transfer_adjugate ib pb (matEq_symm span.andE₂.andE₂.andE₂)
  let P := matMul A V d d d
  let Q := matMul P (adj B d) d d d
  refine .andI (integer_mul (integer_mul (integer_mul ia iv) (integral ib pb)) ie) ?_
  have mat := ipra_chain matEq_trans [
    matEq_symm (scaleMat_mul_right (natCode b) P (adj B d) d d d),
    matMul_congr_left (adj B d) d d d (matEq_symm (scaleMat_mul_right (natCode b) A V d d d)),
    cross]
  exact ipra_chain matEq_trans [
    matEq_symm (scaleMat_mul_right (natCode b) Q e d d one),
    matMul_congr_left e d d one mat,
    scaleMat_mul_right (natCode (weight B d)) (regRep E d X) e d d one,
    scaleMat_congr_matEq (rationalEq_refl _) (algCoords_regRep E e d X alg)]

theorem normalize_homothety (alg : Γ ⊢[PRAAx] isRatAlg E e d)
    (ie : Γ ⊢[PRAAx] integerRect e d one) (ia : Γ ⊢[PRAAx] integerRect A d d)
    (ib : Γ ⊢[PRAAx] integerRect B d d) (pb : Γ ⊢[PRAAx] le one (weight B d))
    (hb : Γ ⊢[PRAAx] le one b) (live : Γ ⊢[PRAAx] neg (vecZero X d))
    (span : Γ ⊢[PRAAx] sameLattice (matMul (regRep E d X) B d d d)
      (scaleMat (natCode b) A d d) d U V) :
    let Y := homothetyNumerator A B V e d
    Γ ⊢[PRAAx] integerRect Y d one ⋏ neg (vecZero Y d) ⋏
      matEq (scaleMat (natCode b) Y d one) (scaleMat (natCode (weight B d)) X d one) d one ⋏
      sameLattice (matMul (regRep E d Y) B d d d) (scaleMat (natCode (weight B d)) A d d) d U V := by
  intro Y
  have h := homothety_numerator alg ie ia ib pb span
  have eq := h.andE₂
  refine .andI h.andE₁ (.andI ?_ (.andI eq (homothety_span hb eq span)))
  have z : Γ ⊢[PRAAx] matEq (scaleMat (natCode (weight B d)) (zeroMat d one) d one)
      (scaleMat (natCode b) (zeroMat d one) d one) d one := by ipra_mat_expr
  refine .impI (live.wk.impE (vecZero_congr_matEq ?_ (vecZero_zeroMat d)))
  apply cancel_scale pb.wk
  exact matEq_trans z.wk (matEq_trans (scaleMat_congr_matEq (rationalEq_refl _)
    (matEq_symm (matEq_zeroMat_of_vecZero Prf.hyp0))) eq.wk)

#print axioms scaled_factor
#print axioms homothety_span
#print axioms subst_homothetyNumerator
#print axioms homothety_numerator
#print axioms normalize_homothety

end LeanProofs.IPRA.Analysis.RationalCosetCode
