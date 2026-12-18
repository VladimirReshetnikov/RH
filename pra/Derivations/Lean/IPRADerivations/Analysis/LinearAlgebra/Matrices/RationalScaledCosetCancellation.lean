import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCosetCancellation
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRamifiedScale

/-! # Coset cancellation for a scalar multiple of a projector

A packet of integers may recover the diagonal of an operator E whose
normalization E/s is idempotent. Divide the operator before applying the
trace criterion, then clear the denominator in the matrix identity.
Both subgroup sums and translated sums keep the original coefficients. -/

set_option autoImplicit false
set_option maxHeartbeats 450000

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy

open_ipra
open RationalAlgebra (multiply_congr)
open RationalArgmin (rationalEq)
open RationalBlockTriangular (zeroMat matMul_zero_right)
open RationalCyclicAction (translatedDiagonals)
open RationalDivision (reciprocal rationalEq_refl multiply_rationalEq_congr multiply_zero_right)
open RationalFiniteSum (sum)
open RationalGaussianEmbedding (scalarZero)
open RationalGreedySubspaceSelection (matSum)
open RationalIndependentColumns (idempotent)
open RationalLocalInversion (scaleMat subst_scaleMat scaleMat_mul_left scaleMat_mul_right
  scaleMat_congr_matEq scaleMat_reciprocal scaleMat_eq_mul_left)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matTrace_congr_matEq matTrace_scale matTrace_mul_cyclic trace_constant)
open RationalPrimeValuation (nonzero)
open RationalSignedPairing (moved)
open private annihilate from IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCosetCancellation

variable {n : ℕ} {Γ : List (Fm PTm n)} {U c t p q l r : PTm 2}
  {E x y z w a b k N M v s : PTm n}

theorem preserves_scale (s : PTm n) (op : Γ ⊢[PRAAx] preserves U E N k x) :
    Γ ⊢[PRAAx] preserves U (scaleMat s E k k) N k x := by
  unfold preserves
  ipra_enter [hi] with [op] using [subst_preserves,subst_matEq,subst_matMul,subst_inst2,subst_scaleMat]
  exact matEq_trans (scaleMat_mul_right _ _ _ _ _ _) (matEq_trans
    (scaleMat_congr_matEq (rationalEq_refl _) (preserves_at op hi))
    (matEq_symm (scaleMat_mul_left _ _ _ _ _ _)))

theorem scaled_diagonal_cancellation (hn : Γ ⊢[PRAAx] le one N) (hs : Γ ⊢[PRAAx] nonzero s)
    (act : Γ ⊢[PRAAx] leftAction U p q N k x y) (op : Γ ⊢[PRAAx] preserves U E N k x)
    (idem : Γ ⊢[PRAAx] idempotent (scaleMat (reciprocal s) E k k) k)
    (diag : Γ ⊢[PRAAx] translatedDiagonals U c E k N x v)
    (vanish : Γ ⊢[PRAAx] rationalEq (sum c N v) scalarZero) :
    Γ ⊢[PRAAx] matEq (matMul (matSum U N x k) E k k k) (zeroMat k k) k k := by
  let S := matSum U N x k
  have tr := (matTrace_mul_cyclic E S k k).eqTrans ((trace_constant (diagonal_of_sum diag)).eqTrans
    ((multiply_rationalEq_congr (rationalEq_refl _) vanish).eqTrans (multiply_zero_right _)))
  have scale := scaleMat_mul_right (Γ := Γ) (reciprocal s) E S k k k
  have scaled := (matTrace_congr_matEq scale).eqTrans ((matTrace_scale _ _ _).eqTrans
    ((multiply_congr (.eqRefl _) tr).eqTrans (multiply_zero_right _)))
  have eq := zero_sum_on_image hn act (preserves_scale _ op) idem scaled
  refine matEq_trans (matEq_symm (commute_matSum op)) ?_
  refine matEq_trans (matEq_symm (scaleMat_reciprocal hs scale)) ?_
  exact matEq_trans (scaleMat_congr_matEq (rationalEq_refl _) eq)
    (matEq_trans (scaleMat_eq_mul_left _ _ _ _) (matMul_zero_right _ _ _ _))

theorem scaled_coset_cancellation (hk : Γ ⊢[PRAAx] le one k) (hm : Γ ⊢[PRAAx] le one M)
    (hs : Γ ⊢[PRAAx] nonzero s)
    (act : Γ ⊢[PRAAx] leftAction U p q N k x y) (op : Γ ⊢[PRAAx] preserves U E N k x)
    (idem : Γ ⊢[PRAAx] idempotent (scaleMat (reciprocal s) E k k) k)
    (diag : Γ ⊢[PRAAx] translatedDiagonals U c E k N x v)
    (hom : Γ ⊢[PRAAx] finiteHom t p l r M N z y w)
    (vanish : Γ ⊢[PRAAx] rationalEq (sum (moved t c) M (pairT z v)) scalarZero)
    (ha : Γ ⊢[PRAAx] lt a N) (hb : Γ ⊢[PRAAx] lt b N) :
    Γ ⊢[PRAAx] rationalEq (sum (moved (cosetIndex t p) c) M
      (pairT (cosetData a b z y) v)) scalarZero := by
  have cancels := scaled_diagonal_cancellation hm hs (sampled_action act hom)
    (sampled_preserves op hom.andE₁) idem (sampled_diagonals diag hom.andE₁) vanish
  refine diagonal_sum_zero hk (sampled_diagonals diag (coset_interval act hom.andE₁ ha hb)) ?_
  exact matEq_trans (matMul_congr_left E k k k (matEq_symm (coset_sum act hom.andE₁ ha hb)))
    (annihilate _ (preserves_at op hb) cancels)

#print axioms preserves_scale
#print axioms scaled_diagonal_cancellation
#print axioms scaled_coset_cancellation

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy
