import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSelectedPairing

/-! # Factoring the change of a pairing through two constraints

The first correction pairs K with the full family Y. The second
therefore pairs L only with the unchanged part B of X. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph

open_ipra
open GaussianRationalRowIndependence (transpose)
open RationalBlockTriangular (matAdd matAdd_assoc matAdd_comm matAdd_congr_matEq)
open RationalLocalExceptional (matMul_add_left matMul_add_right)
open RationalLocalOptimalCarry (transpose_congr_matEq)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (transpose_matAdd)
open RationalMetricPairing (pairing)
open RationalSelectedTests (forms evaluate)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {X Y B D K L R S b d r s : PTm n}

theorem graph_pairing (G : PTm n)
    (hx : Γ ⊢[PRAAx] matEq X (matAdd B (matMul K R b r d) b d) b d)
    (hy : Γ ⊢[PRAAx] matEq Y (matAdd D (matMul L S b s d) b d) b d) :
    let W := matMul (forms G K b r) Y r b d
    let T := matMul (forms G B b d) L d b s
    Γ ⊢[PRAAx] matEq (pairing G X Y b d) (matAdd (pairing G B D b d)
      (matAdd (matMul (transpose R r d) W d r d) (matMul T S d s d) d d) d d) d d := by
  intro W T
  have tr := matEq_trans (transpose_congr_matEq hx) (transpose_matAdd _ _ b d)
  have adj := matEq_trans (matMul_congr_left G d b b tr) (matMul_add_left _ _ G d b b)
  have left := matEq_trans (matMul_congr_left Y d b d adj) (matMul_add_left _ _ Y d b d)
  have right := matEq_trans (matMul_congr_right (forms G B b d) d b d hy)
    (matEq_trans (matMul_add_right _ _ _ d b d)
      (matAdd_congr_matEq (matEq_refl _ d d) (matEq_symm (matMul_assoc _ L S d b s d))))
  refine matEq_trans left (matEq_trans (matAdd_congr_matEq right (evaluate G K R Y b r d d)) ?_)
  exact matEq_trans (matAdd_assoc _ _ _ d d)
    (matAdd_congr_matEq (matEq_refl _ d d) (matAdd_comm _ _ d d))

#print axioms graph_pairing

end LeanProofs.IPRA.Analysis.RationalMetricGraph
