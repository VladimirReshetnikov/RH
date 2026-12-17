import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceDualWeight
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceWeightedKernel
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalChartMap

/-! # The graph action obtained from a section of the weighted constraints

Only the dual rows need to change in the graph calculation. This
allows the field-linear graph to use the very same integral columns
that occur in the trace determinant estimate.
-/

set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 17000

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph.Coordinates

open_ipra
open RationalBlockAlgebraDeterminant (isBlockAlgMat)
open RationalBlockMatrices (blockDiagMat)
open RationalBlockTriangular (zeroMat)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram)
open RationalPositiveDefiniteInverse (ratInv)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalStarAlgebraTraceForm (isCommRatAlg)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {E a h g t u F G J C T : PTm n}

theorem dual_rows (y : Coordinates n) (T F p h d t : PTm n) :
    let r := t*h
    let w := y.dualWeighted T t h d
    let v := w.compose F p h d r
    let z := y.compose F p h d r
    w.exchangeWith v p h d = y.exchangeWith z p h d ∧
      v.exchangeWith w p h d = z.exchangeWith y p h d ∧ w.system v r r d = y.system z r r d := by
  simp only [dualWeighted,compose,exchangeWith,system,and_self]

theorem weighted_map (y : Coordinates n) (X : PTm n)
    (comm : Γ ⊢[PRAAx] isCommRatAlg E a h)
    (lin : Γ ⊢[PRAAx] y.linear E a g t u h)
    (hf : Γ ⊢[PRAAx] isBlockAlgMat E a u u h F)
    (nt : Γ ⊢[PRAAx] nonzero (determinant T h))
    (iso : Γ ⊢[PRAAx] matEq (metricGram G F (u*h) (u*h)) G (u*h) (u*h)) :
    let p := g*h
    let r := t*h
    let d := u*h
    let b := p+h
    let H := blockDiagMat J C p h
    let x := y.weighted T t h d
    let z := y.compose F p h d r
    let w := y.dualWeighted T t h d
    let A := y.exchangeWith z p h d
    let B := z.exchangeWith y p h d
    let R := y.system z r r d
    let S := x.system (x.compose F p h d r) r r d
    let L := w.multiplier (w.compose F p h d r) r r d
    let V := ratInv (matMul A X b d b) b
    let U := induced B X V b d
    let K := errorMap H B L X V b d (r+r)
    (Γ ⊢[PRAAx] matEq (metricGram (model J C p h r) (x.chart p h d r) (b+(r+r)) d) G d d) →
    (Γ ⊢[PRAAx] nonzero (determinant H b)) →
    (Γ ⊢[PRAAx] matEq (matMul S X (r+r) d b) (zeroMat (r+r) b) (r+r) b) →
    (Γ ⊢[PRAAx] matEq (matMul V (matMul A X b d b) b b b) (identityMat b) b b) →
    (Γ ⊢[PRAAx] matEq (matMul R X (r+r) d b) (zeroMat (r+r) b) (r+r) b ⋏
      represents H H U K A B R b d (r+r) ⋏ isBlockAlgMat E a (g+one) (g+one) h U) := by
  intro p r d b H x z w A B R S L V U K gram nz ker inv
  have cols : Γ ⊢[PRAAx] (g+one)*h ≐ g*h+h := by ipra_ring
  have rows : Γ ⊢[PRAAx] (t+t)*h ≐ t*h+t*h := by ipra_ring
  unfold linear at lin
  ipra_rcases lin as ⟨hp,hn,hc,_⟩
  ipra_rcases y.graph_linearity comm.andE₁ hp hn hc hf as ⟨ha,hb,hr⟩
  have dual := y.dual_gram (T := T) (t := t) gram
  have bal := w.frame_balance dual iso
  obtain ⟨h₁,h₂,h₃⟩ := y.dual_rows T F p h d t
  dsimp only [w] at bal
  rw [h₁,h₂,h₃] at bal
  have rx := y.weighted_kernel F p t nt ker
  have sec := section_map (X := X) (L := L) (A := A) (B := B) (R := R) (H := H)
    comm cols rows ha hb hr bal nz inv rx
  exact .andI rx sec

#print axioms weighted_map

end LeanProofs.IPRA.Analysis.RationalMetricGraph.Coordinates
