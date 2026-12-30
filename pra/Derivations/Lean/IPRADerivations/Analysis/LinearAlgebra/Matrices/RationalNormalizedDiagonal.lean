import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalDiagonalCharacter

/-! # Normalizing a trace with constant diagonal

Move the dimension factor onto the comparison matrix so that
division cancels it before taking the final trace. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMatrixTraceAndProjectors

open_ipra
open GaussianRationalSyntheticBounds (natCode)
open RationalAlgebra (multiply_congr)
open RationalDivision (reciprocal)
open RationalLocalInversion (scaleMat scaleMat_mul_left)
open RationalMatrixAlgebra (matMul)
open RationalNaturalScaling (divide_scale)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B N X k : PTm n}

theorem trace_normalized_diagonal (hn : Γ ⊢[PRAAx] le one N)
    (hc : Γ ⊢[PRAAx] constantDiagonal (matMul A B N N N) N (matTrace X k)) :
    Γ ⊢[PRAAx] matTrace (matMul A (scaleMat (reciprocal (natCode N)) B N N) N N N) N ≐
      matTrace X k := by
  let s := reciprocal (natCode N)
  have e := (trace_constant hc).eqTrans (matTrace_scale (natCode N) X k).eqSymm
  exact ipra_chain [matTrace_congr_matEq (scaleMat_mul_left s A B N N N),
    matTrace_scale s (matMul A B N N N) N, multiply_congr (.eqRefl s) e,
    ← matTrace_scale s (scaleMat (natCode N) X k k) k, matTrace_congr_matEq (divide_scale N X k k hn)]

#print axioms trace_normalized_diagonal

end LeanProofs.IPRA.Analysis.RationalMatrixTraceAndProjectors
