import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixExpressions
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicCommutation
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalIdempotentTrace
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTargetAverage

/-! # Products of commuting orthogonal projections

The product is an orthogonal projection. Its trace counts the
basis columns selected from the product itself. A family commuting
with both factors also commutes with their product. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis

open_ipra
open GaussianRationalSyntheticBounds (natCode)
open RationalCyclicAction (commute_mul)
open RationalIndependentColumns (idempotent_trace product_idempotent selectedRank)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matTrace)
open RationalSymmetricFactorization (symmetric positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G E F m : PTm n}

namespace RationalMetricTraceInequalities

theorem selfAdjoint_product (e : Γ ⊢[PRAAx] selfAdjoint G E m)
    (f : Γ ⊢[PRAAx] selfAdjoint G F m)
    (commute : Γ ⊢[PRAAx] matEq (matMul E F m m m) (matMul F E m m m) m m) :
    Γ ⊢[PRAAx] selfAdjoint G (matMul E F m m m) m := by
  unfold selfAdjoint at e f ⊢
  ipra_mat_expr [commute, e, f]

theorem orthProjector_product (e : Γ ⊢[PRAAx] orthProjector G E m)
    (f : Γ ⊢[PRAAx] orthProjector G F m)
    (commute : Γ ⊢[PRAAx] matEq (matMul E F m m m) (matMul F E m m m) m m) :
    Γ ⊢[PRAAx] orthProjector G (matMul E F m m m) m :=
  .andI (product_idempotent e.andE₁ f.andE₁ commute)
    (selfAdjoint_product e.andE₂ f.andE₂ commute)

theorem orthProjector_product_trace (gs : Γ ⊢[PRAAx] symmetric G m)
    (gp : Γ ⊢[PRAAx] positivePivots G m) (e : Γ ⊢[PRAAx] orthProjector G E m)
    (f : Γ ⊢[PRAAx] orthProjector G F m)
    (commute : Γ ⊢[PRAAx] matEq (matMul E F m m m) (matMul F E m m m) m m) :
    let P := matMul E F m m m
    Γ ⊢[PRAAx] orthProjector G P m ⋏ matTrace P m ≐ natCode (selectedRank G P m m) := by
  intro P
  have pr := orthProjector_product e f commute
  exact .andI pr (idempotent_trace G P m gs gp pr.andE₁)

#print axioms orthProjector_product_trace

end RationalMetricTraceInequalities

namespace RationalProjectedEnergy

theorem preserves_product {U : PTm 2} {N y : PTm n}
    (e : Γ ⊢[PRAAx] preserves U E N m y) (f : Γ ⊢[PRAAx] preserves U F N m y) :
    Γ ⊢[PRAAx] preserves U (matMul E F m m m) N m y := by
  unfold preserves
  ipra_enter [hi] with [e,f] using [subst_preserves,subst_matMul]
  exact matEq_symm (commute_mul (matEq_symm (preserves_at e hi)) (matEq_symm (preserves_at f hi)))

#print axioms preserves_product

end RationalProjectedEnergy

end LeanProofs.IPRA.Analysis
