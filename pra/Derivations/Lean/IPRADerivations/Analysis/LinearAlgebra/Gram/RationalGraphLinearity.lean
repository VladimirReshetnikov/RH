import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalGraphRelation
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockStack

/-! # Block linearity after exchanging graph coordinates

Only the two coordinate projections and the constraint enter these
maps. The dual rows need no linearity assumption. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph.Coordinates

open_ipra
open RationalBlockAlgebraDeterminant (isBlockAlgMat subst_isBlockAlgMat isBlockAlgMat_matMul)
open RationalBlockMatrices (subst_vcatMat)
open RationalBlockRank (stack_field)
open RationalMatrixAlgebra (subst_matMul)
open RationalStarAlgebraTraceForm (isRatAlg)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E a h g d t F : PTm n}

theorem exchange_field (x z : Coordinates n)
    (hp : Γ ⊢[PRAAx] isBlockAlgMat E a g d h x.pos)
    (hn : Γ ⊢[PRAAx] isBlockAlgMat E a one d h z.negPart) :
    Γ ⊢[PRAAx] isBlockAlgMat E a (g+one) d h (x.exchangeWith z (g*h) h (d*h)) := by
  have pair := stack_field hp hn
  ipra_rw [one_mul h] at pair using [subst_isBlockAlgMat,subst_vcatMat]
  exact pair

theorem graph_linearity (x : Coordinates n)
    (alg : Γ ⊢[PRAAx] isRatAlg E a h)
    (hp : Γ ⊢[PRAAx] isBlockAlgMat E a g d h x.pos)
    (hn : Γ ⊢[PRAAx] isBlockAlgMat E a one d h x.negPart)
    (hc : Γ ⊢[PRAAx] isBlockAlgMat E a t d h x.constraint)
    (hf : Γ ⊢[PRAAx] isBlockAlgMat E a d d h F) :
    let z := x.compose F (g*h) h (d*h) (t*h)
    Γ ⊢[PRAAx] isBlockAlgMat E a (g+one) d h (x.exchangeWith z (g*h) h (d*h)) ⋏
      isBlockAlgMat E a (g+one) d h (z.exchangeWith x (g*h) h (d*h)) ⋏
      isBlockAlgMat E a (t+t) d h (x.system z (t*h) (t*h) (d*h)) := by
  intro z
  have neg := isBlockAlgMat_matMul alg hn hf
  ipra_rw [one_mul h] at neg using [subst_isBlockAlgMat,subst_matMul]
  exact .andI (x.exchange_field z hp neg)
    (.andI (z.exchange_field x (isBlockAlgMat_matMul alg hp hf) hn)
      (stack_field hc (isBlockAlgMat_matMul alg hc hf)))

#print axioms exchange_field
#print axioms graph_linearity

end LeanProofs.IPRA.Analysis.RationalMetricGraph.Coordinates
