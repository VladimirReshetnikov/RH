import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTupleProjection

/-! # A map from one tuple component to one weighted class

Read a tuple component, tensor it with a fixed vector x, apply
a linear map A and place the result at a class. Only the length
of x and the bound on A contribute to the squared operator norm.
Neither the number of tuple components nor the number of classes
enters the estimate. -/

set_option autoImplicit false
set_option maxHeartbeats 2050000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.RationalTensorColumn

open_ipra

open RationalArgmin (rationalLE)
open RationalArithmetic (multiply)
open RationalClassMetric (blocks)
open RationalGaussianEmbedding (scalarZero)
open RationalGramPullback (metricGram_right_factor)
open RationalKroneckerProduct (matKron)
open RationalLoewnerAndFischer (loewnerLe_congr_matEq loewnerLe_metricGram loewnerLe_trans)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat)
open RationalMatrixTraceAndProjectors (metricGram)
open RationalOperatorBound (compose factor)
open RationalPositiveDefiniteEquivalence (loewnerLe posSemiDef posSemiDef_of_positivePivots)
open RationalPositiveDefiniteInverse (quadForm)
open RationalSymmetricFactorization (symmetric positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)}
  {w : PTm 2} {G H K A c b r i j m s x z a t : PTm n}

def component (A x c i r b m : PTm n) :=
  matMul A (matMul (insert x r b) (read c b i) (r*b) b (c*b)) m (r*b) (c*b)

theorem component_bound (hs : Γ ⊢[PRAAx] symmetric H b)
    (hp : Γ ⊢[PRAAx] positivePivots H b) (hi : Γ ⊢[PRAAx] lt i c)
    (ha : Γ ⊢[PRAAx] rationalLE scalarZero a) (ht : Γ ⊢[PRAAx] rationalLE scalarZero t)
    (vec : Γ ⊢[PRAAx] rationalLE (quadForm K x r) t)
    (map : Γ ⊢[PRAAx] loewnerLe (metricGram G A m (r*b))
      (scaleMat a (matKron K H r r b b) (r*b) (r*b)) (r*b)) :
    Γ ⊢[PRAAx] loewnerLe (metricGram G (component A x c i r b m) m (c*b))
      (scaleMat (multiply a t) (tuple H c b) (c*b) (c*b)) (c*b) :=
  compose ha map (factor ht (insertion_bound (posSemiDef_of_positivePivots _ _ hs hp) vec)
    (read_contraction hs hp hi) (matEq_refl _ _ _))

theorem deposit_bound {B D u : PTm n}
    (pg : Γ ⊢[PRAAx] posSemiDef G m) (hj : Γ ⊢[PRAAx] lt j s)
    (order : Γ ⊢[PRAAx] le one (inst2 w j z))
    (bound : Γ ⊢[PRAAx] loewnerLe (metricGram G B m u) D u) :
    Γ ⊢[PRAAx] loewnerLe
      (metricGram (blocks w G s m z) (matMul (inject s m j) B (s*m) m u) (s*m) u) D u := by
  have e := loewnerLe_metricGram _ _ B m u (class_contraction pg hj order)
  exact loewnerLe_trans (loewnerLe_congr_matEq (matEq_symm (metricGram_right_factor _ _ _ _ _ _))
    (matEq_refl _ _ _) e) bound

#print axioms component_bound
#print axioms deposit_bound

end LeanProofs.IPRA.Analysis.RationalTensorColumn
