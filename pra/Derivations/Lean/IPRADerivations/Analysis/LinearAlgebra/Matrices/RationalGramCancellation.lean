import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalActionGram
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalHilbertSchmidtZero
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCosetCancellation

/-! # Trace cancellation for Gram matrices

For a Euclidean isometric action with sum S and a Gram matrix E = VVᵀ,
the squared Hilbert–Schmidt norm of SV is N tr(SE). Thus a vanishing
subgroup trace forces SE = 0 without an idempotence or rank hypothesis. -/

set_option autoImplicit false
set_option maxHeartbeats 440000

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy

open_ipra
open GaussianRationalRowIndependence (transpose)
open GaussianRationalSyntheticBounds (natCode)
open RationalAlgebra (multiply_congr)
open RationalArgmin (rationalEq rationalLE_congr reflexive)
open RationalArithmetic (multiply)
open RationalBlockTriangular (zeroMat matMul_zero_left)
open RationalDivision (rationalEq_refl multiply_rationalEq_congr multiply_zero_right)
open RationalCyclicAction (translatedDiagonals)
open RationalFiniteSum (sum)
open RationalGaussianEmbedding (scalarZero)
open RationalGreedySubspaceSelection (matSum)
open RationalIndependentColumns (isometries)
open RationalLocalInversion (scaleMat_congr_matEq scaleMat_mul_right)
open RationalLocalOptimalCarry (transpose_matMul)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matTrace matTrace_congr_matEq matTrace_scale
  matTrace_mul_cyclic trace_constant)
open RationalMetricTraceInequalities (hsNormSq zero_of_hsNormSq)
open RationalRealification (adjoint_id_metric)
open RationalSignedPairing (moved)
open private annihilate from IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCosetCancellation

variable {n : ℕ} {Γ : List (Fm PTm n)} {U c p q t l r : PTm 2}
  {N m x y E V k v M z w a b : PTm n}

theorem action_gram_trace (act : Γ ⊢[PRAAx] leftAction U p q N m x y)
    (iso : Γ ⊢[PRAAx] isometries U (identityMat m) N m x)
    (gram : Γ ⊢[PRAAx] matEq (matMul V (transpose V m k) m k m) E m m) :
    let S := matSum U N x m
    Γ ⊢[PRAAx] hsNormSq (identityMat m) (identityMat k) (matMul S V m m k) m k ≐
      multiply (natCode N) (matTrace (matMul S E m m m) m) := by
  intro S
  let W := matMul S V m m k
  let T := transpose S m m
  let L := transpose V m k
  have ss := matEq_trans (matMul_congr_right T m m m (matEq_symm (matMul_id_left S m m)))
    (matEq_trans (action_sum_gram act iso)
      (scaleMat_congr_matEq (rationalEq_refl _) (matMul_id_left _ _ _)))
  have a := matEq_trans (adjoint_id_metric (Γ := Γ) W m k) (transpose_matMul S V m m k)
  have b := matEq_trans (matEq_symm (matMul_assoc (Γ := Γ) T S V m m m k))
    (matEq_trans (matMul_congr_left _ _ _ _ ss) (scaleMat_mul_right _ _ _ _ _ _))
  refine (matTrace_congr_matEq (matEq_trans (matMul_congr_left W k m k a)
    (matMul_assoc L T W k m m k))).eqTrans ?_
  refine (matTrace_mul_cyclic L _ k m).eqTrans ?_
  refine (matTrace_congr_matEq (matEq_trans (matMul_congr_left L m k m b)
    (scaleMat_mul_right _ _ _ _ _ _))).eqTrans ?_
  exact (matTrace_scale _ _ _).eqTrans (multiply_congr (.eqRefl _)
    (matTrace_congr_matEq (matEq_trans (matMul_assoc S V L m m k m)
      (matMul_congr_right _ _ _ _ gram))))

theorem gram_diagonal_cancellation (act : Γ ⊢[PRAAx] leftAction U p q N m x y)
    (iso : Γ ⊢[PRAAx] isometries U (identityMat m) N m x)
    (gram : Γ ⊢[PRAAx] matEq (matMul V (transpose V m k) m k m) E m m)
    (diag : Γ ⊢[PRAAx] translatedDiagonals U c E m N x v)
    (vanish : Γ ⊢[PRAAx] rationalEq (sum c N v) scalarZero) :
    Γ ⊢[PRAAx] matEq (matMul (matSum U N x m) E m m m) (zeroMat m m) m m := by
  have tr := (trace_constant (diagonal_of_sum diag)).eqTrans
    ((multiply_rationalEq_congr (rationalEq_refl _) vanish).eqTrans (multiply_zero_right _))
  have z := (action_gram_trace act iso gram).eqTrans ((multiply_congr (.eqRefl _) tr).eqTrans
    (multiply_zero_right _))
  have eq := zero_of_hsNormSq (rationalLE_congr z.eqSymm (.eqRefl _) (reflexive _))
  refine matEq_trans (matMul_congr_right _ _ _ _ (matEq_symm gram)) ?_
  exact matEq_trans (matEq_symm (matMul_assoc _ _ _ _ _ _ _))
    (matEq_trans (matMul_congr_left _ _ _ _ eq) (matMul_zero_left _ _ _ _))

theorem gram_coset_cancellation (hm : Γ ⊢[PRAAx] le one m)
    (act : Γ ⊢[PRAAx] leftAction U p q N m x y) (op : Γ ⊢[PRAAx] preserves U E N m x)
    (iso : Γ ⊢[PRAAx] isometries U (identityMat m) N m x)
    (gram : Γ ⊢[PRAAx] matEq (matMul V (transpose V m k) m k m) E m m)
    (diag : Γ ⊢[PRAAx] translatedDiagonals U c E m N x v)
    (hom : Γ ⊢[PRAAx] finiteHom t p l r M N z y w)
    (vanish : Γ ⊢[PRAAx] rationalEq (sum (moved t c) M (pairT z v)) scalarZero)
    (ha : Γ ⊢[PRAAx] lt a N) (hb : Γ ⊢[PRAAx] lt b N) :
    Γ ⊢[PRAAx] rationalEq (sum (moved (cosetIndex t p) c) M
      (pairT (cosetData a b z y) v)) scalarZero := by
  have cancels := gram_diagonal_cancellation (sampled_action act hom)
    (sampled_isometries iso hom.andE₁) gram (sampled_diagonals diag hom.andE₁) vanish
  refine diagonal_sum_zero hm (sampled_diagonals diag (coset_interval act hom.andE₁ ha hb)) ?_
  exact matEq_trans (matMul_congr_left E m m m (matEq_symm (coset_sum act hom.andE₁ ha hb)))
    (annihilate _ (preserves_at op hb) cancels)

#print axioms action_gram_trace
#print axioms gram_diagonal_cancellation
#print axioms gram_coset_cancellation

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy
