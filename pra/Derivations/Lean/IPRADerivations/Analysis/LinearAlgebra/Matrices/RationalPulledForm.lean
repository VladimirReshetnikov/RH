import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPulledSteps
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalChainUnit

/-! # End form on a commuting chain with step and square factors

The operator product acts on the first argument of the initial form.
The strict triangle contributes one scalar per square. Independent
step factors contribute their product, or q^m for a common factor q. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 19000

namespace LeanProofs.IPRA.Analysis.RationalPulledMetric

open_ipra
open GaussianRationalRowIndependence (transpose)
open RationalAlgebra (multiply_congr)
open RationalArgmin (rationalEq)
open RationalArithmetic (multiply)
open RationalChainVolume (scaledChain)
open RationalDividedPowers (one_squared)
open RationalDivision (rationalEq_of_eq rationalEq_refl rationalEq_trans rationalEq_recode
  multiply_one_left)
open RationalGaussianEmbedding (scalarOne)
open RationalLiftChainExchange (LiftTriangle nodeGram gram_triangle_exchange stemProd_zero_eq_matProd
  matProd ratProd triProd triProd_ones metricGram_congr_matEq metricGram_id_basis)
open RationalLiftChainExchange renaming inst1 → readAt
open RationalLocalInversion (scaleMat scaleMat_mul_right scaleMat_congr_matEq
  scaleMat_scaleMat scaleMat_one)
open RationalLocalOptimalCarry (transpose_congr_matEq)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (transpose_scaleMat)

variable {n : ℕ} {Γ : List (Fm PTm n)} {S : PTm 2} {d : PTm 1} {m x : PTm n}

theorem gram_at (S : PTm 2) (C : PTm 3) (d H : PTm 1) (i k x : PTm n) :
    Γ ⊢[PRAAx] matEq (nodeGram (triangle S C d H) i k x) (node S C d H i k x)
      (readAt d x) (readAt d x) := by
  simp only [nodeGram,form_at,dim_at]
  exact matEq_trans (metricGram_congr_matEq (matEq_refl _ _ _) (basis_identity S C d H i k x))
    (metricGram_id_basis _ _)

private theorem coefficient (C : PTm 3) (m x : PTm n) :
    Γ ⊢[PRAAx] rationalEq (multiply (triProd scalarOne zero m x) (triProd C zero m x))
      (triProd C zero m x) :=
  rationalEq_trans (rationalEq_of_eq ((multiply_congr (triProd_ones _ _ _) (.eqRefl _)).eqTrans
    (multiply_one_left _))) (rationalEq_recode _)

theorem node_form (C : PTm 3) (H : PTm 1) (s : Γ ⊢[PRAAx] commuting S d m x) :
    let b := readAt d x
    Γ ⊢[PRAAx] matEq (node S C d H zero m x)
      (scaleMat (triProd C zero m x)
        (matMul (transpose (matProd S d m x) b b) (readAt H x) b b b) b b) b b := by
  intro b
  have unit := rationalEq_of_eq (Γ := Γ)
    ((multiply_congr (triProd_ones zero m x) (triProd_ones zero m x)).eqTrans one_squared)
  have h := gram_triangle_exchange _ _ _ (valid C H s)
  refine matEq_trans (matEq_symm (gram_at S C d H zero m x)) ?_
  refine matEq_trans (matEq_symm (scaleMat_one _ _ _)) (matEq_trans
    (matEq_symm (scaleMat_congr_matEq unit (matEq_refl _ _ _))) (matEq_trans h ?_))
  exact scaleMat_congr_matEq (coefficient C m x)
    (matMul_congr_left _ _ _ _ (transpose_congr_matEq
      (stemProd_zero_eq_matProd (triangle S C d H) m x)))

private theorem scaled_form {M R u b : PTm n} (H : PTm n)
    (h : Γ ⊢[PRAAx] matEq M (scaleMat u R b b) b b) :
    Γ ⊢[PRAAx] matEq (matMul (transpose M b b) H b b b)
      (scaleMat u (matMul (transpose R b b) H b b b) b b) b b :=
  matEq_trans (matMul_congr_left H b b b
    (matEq_trans (transpose_congr_matEq h) (transpose_scaleMat _ _ _ _)))
      (scaleMat_mul_right _ _ _ _ _ _)

theorem steps_form (C : PTm 3) (H : PTm 1) (t : PTm 2) (s : Γ ⊢[PRAAx] commuting S d m x) :
    let b := readAt d x
    Γ ⊢[PRAAx] matEq (node (steps t S d) C d H zero m x)
      (scaleMat (multiply (triProd C zero m x) (ratProd t m x))
        (matMul (transpose (matProd S d m x) b b) (readAt H x) b b b) b b) b b :=
  matEq_trans (node_form C H (commuting_steps t s))
    (matEq_trans (scaleMat_congr_matEq (rationalEq_refl _)
      (scaled_form _ (product_steps _ _ _ _ _))) (scaleMat_scaleMat _ _ _ _ _))

theorem common_form (C : PTm 3) (H q : PTm 1) (s : Γ ⊢[PRAAx] commuting S d m x) :
    let b := readAt d x
    let M := scaledChain S d (triProd C zero m x) (readAt q x) m x
    Γ ⊢[PRAAx] matEq (node (steps (common q) S d) C d H zero m x)
      (matMul (transpose M b b) (readAt H x) b b b) b b := by
  intro b M
  refine matEq_trans (node_form C H (commuting_steps (common q) s)) ?_
  refine matEq_trans (scaleMat_congr_matEq (rationalEq_refl _)
    (scaled_form _ (product_common q S d m x))) ?_
  exact matEq_trans (scaleMat_scaleMat _ _ _ _ _) (matEq_symm (scaled_form _ (matEq_refl M b b)))

#print axioms gram_at
#print axioms node_form
#print axioms steps_form
#print axioms common_form

end LeanProofs.IPRA.Analysis.RationalPulledMetric
