import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSectionMap

/-! # The algebra-valued graph determined by a square chart

The inverse chart, the frame product and the coordinate exchange
now determine both the isometry and the residual multiplier. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 11500

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph.Coordinates

open_ipra
open RationalBlockAlgebraDeterminant (isBlockAlgMat)
open RationalBlockMatrices (blockDiagMat)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram)
open RationalMetricPairing (isometry_nonzero)
open RationalPositiveDefiniteInverse (ratInv)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalStarAlgebraTraceForm (isCommRatAlg)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {E a h g t d F G J C N : PTm n}

def linear (x : Coordinates n) (E a g t d h : PTm n) :=
  isBlockAlgMat E a g d h x.pos ⋏ isBlockAlgMat E a one d h x.negPart ⋏
    isBlockAlgMat E a t d h x.constraint ⋏ isBlockAlgMat E a t d h x.dual

def normalization (x : Coordinates n) (F p h d r : PTm n) :=
  let A := x.exchangeWith (x.compose F p h d r) p h d
  ratInv (matMul A (x.lift F p h d r) (p+h) d (p+h)) (p+h)

def transform (x : Coordinates n) (F p h d r : PTm n) :=
  let B := (x.compose F p h d r).exchangeWith x p h d
  induced B (x.lift F p h d r) (x.normalization F p h d r) (p+h) d

def residual (x : Coordinates n) (H F p h d r : PTm n) :=
  let z := x.compose F p h d r
  errorMap H (z.exchangeWith x p h d) (x.multiplier z r r d)
    (x.lift F p h d r) (x.normalization F p h d r) (p+h) d (r+r)

theorem chart_map (x : Coordinates n)
    (dim : Γ ⊢[PRAAx] d ≐ g+one+(t+t))
    (comm : Γ ⊢[PRAAx] isCommRatAlg E a h)
    (lin : Γ ⊢[PRAAx] x.linear E a g t d h)
    (hf : Γ ⊢[PRAAx] isBlockAlgMat E a d d h F)
    (nzG : Γ ⊢[PRAAx] nonzero (determinant G (d*h)))
    (iso : Γ ⊢[PRAAx] matEq (metricGram G F (d*h) (d*h)) G (d*h) (d*h)) :
    let p := g*h
    let r := t*h
    let m := d*h
    let b := p+h
    let H := blockDiagMat J C p h
    let z := x.compose F p h m r
    let Y := x.pulled F p h m r
    let U := x.transform F p h m r
    let K := x.residual H F p h m r
    (Γ ⊢[PRAAx] matEq (metricGram (model J C p h r) (x.chart p h m r) (b+(r+r)) m) G m m) →
    (Γ ⊢[PRAAx] nonzero (determinant H b)) →
    (Γ ⊢[PRAAx] nonzero (determinant (x.products Y N h r m) (r+h))) →
    (Γ ⊢[PRAAx] z.frame Y p h r m ⋏ isBlockAlgMat E a d (t+one) h Y ⋏
      represents H H U K (x.exchangeWith z p h m) (z.exchangeWith x p h m) (x.system z r r m)
        b m (r+r) ⋏ isBlockAlgMat E a (g+one) (g+one) h U) := by
  intro p r m b H z Y U K gram nz prod
  have size : Γ ⊢[PRAAx] d*h ≐ g*h+h+(t*h+t*h) := by ipra_rw [dim]; ipra_ring
  have cols : Γ ⊢[PRAAx] (g+one)*h ≐ g*h+h := by ipra_ring
  have rows : Γ ⊢[PRAAx] (t+t)*h ≐ t*h+t*h := by ipra_ring
  unfold linear at lin
  ipra_rcases lin as ⟨hp,hn,hc,hd⟩
  have seed := x.seed_field dim comm (x.chart_field dim hp hn hc hd) (x.chart_nonzero size gram nzG)
  have hy := pull_field comm hf (isometry_nonzero nzG iso) seed
  have blocks := x.graph_linearity comm.andE₁ hp hn hc hf
  have sec := x.chart_section size gram nzG nz iso prod
  exact .andI sec.andE₁ (.andI hy (section_map comm cols rows blocks.andE₁ blocks.andE₂.andE₁
    blocks.andE₂.andE₂ (x.frame_balance gram iso) nz sec.andE₂.andE₁ sec.andE₂.andE₂))

#print axioms chart_map

end LeanProofs.IPRA.Analysis.RationalMetricGraph.Coordinates
