import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithScaledTrace

/-! Both trace identities on the neighboring lattices give a
single integral CM similitude in the original power coordinates.
Its multiplier is the square of the clearing denominator. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith

open_ipra exports
open LeanProofs.IPRA.Analysis
open SpreadCodedLatticeGeometry (pull_scale_natural)
open GaussianMatrixTransport (clearMap)
open GaussianRationalRightMapRank (subst_rightMap)
open GaussianPolynomialDeterminantTerms (subst_cell)
open GaussianRationalNaturalScale (naturalPoint subst_naturalPoint)
open SpreadCodedMatrixAlgebra
open SpreadMatrixTrace (same chain flip subst_same)
open SpreadNeighborSplitChart (halfRank)
open SpreadNeighborSplitWeak (width)
open SpreadNeighborTraceForm (pull)
open SpreadCodedKroneckerDeterminant (integerCells subst_integerCells)
open SpreadCodedCyclotomicGramInverse (towerLattice)
open SpreadCodedHermitianNewton (pull_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N X Y Z A B E F G H c p k q j i : PTm n}
open SpreadCodedTraceFamily
  (codedRealify matZero codedTraceForm_inj codedTraceForm_pull tower_lattice_eq_codedTraceForm okPull0
   okPull1 okPull0_canonical okPull1_canonical unrealify0 unrealify1 unrealify0_integer unrealify1_integer)
open SpreadNeighborSplitChart (residual)

def similitude (s e c A B : PTm n) :=
  let W := halfRank s e
  let C := residual s e
  let Z := matZero W W
  same (okPull0 C Z A B W) (clearMap C (c*c) W) W W ⋏
    same (okPull1 C Z A B W) Z W W

theorem trace_similitude (s e c A B : PTm n)
    (real : Γ ⊢[PRAAx] same (clearMap X c (width s e)) (codedRealify A B (halfRank s e))
      (width s e) (width s e))
    (h : Γ ⊢[PRAAx] same (pull (towerLattice s e) X (width s e)) (towerLattice s e)
      (width s e) (width s e)) :
    Γ ⊢[PRAAx] similitude s e c A B := by
  let W := halfRank s e
  let N := width s e
  let C := residual s e
  let Z := matZero W W
  let z := naturalPoint (c*c)
  have u := tower_lattice_eq_codedTraceForm (Γ := Γ) s e
  have a := chain (flip (codedTraceForm_pull C Z A B W)) (flip (pull_congr u real))
  have b := chain (pull_scale_natural _ _ _ c) (matScale_congr (.eqRefl z) (chain h u))
  have t := chain (chain a b) (trace_scale z C Z W)
  have parts := codedTraceForm_inj (okPull0_canonical _ _ _ _ _) (okPull1_canonical _ _ _ _ _)
    (matScale_canonical _ _ _ _) (matScale_canonical _ _ _ _) t
  exact .andI parts.andE₁ (chain parts.andE₂ (zero_scale _ _))

variable {l : PTm n}

def cleared (s e p k q l X : PTm n) :=
  clearMap (between s e p k q l X) (p*q) (width s e)

theorem neighbor_similitude (s e : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (hk : Γ ⊢[PRAAx] le k (halfRank s e)) (hq : Γ ⊢[PRAAx] le one q)
    (hl : Γ ⊢[PRAAx] le l (halfRank s e)) (x : Γ ⊢[PRAAx] integerCells X (width s e))
    (h : Γ ⊢[PRAAx] same (pull (form s e p k) X (width s e)) (form s e q l) (width s e) (width s e))
    (u : Γ ⊢[PRAAx] same (pull (partner s e p k) X (width s e)) (partner s e q l)
      (width s e) (width s e)) :
    let W := halfRank s e
    let N := width s e
    let U := cleared s e p k q l X
    let A := unrealify0 U W
    let B := unrealify1 U W
    Γ ⊢[PRAAx] integerCells A W ⋏ integerCells B W ⋏
      same U (codedRealify A B W) N N ⋏ similitude s e (p*q) A B := by
  intro W N U A B
  have a := between_first s e p k hq hl h
  have b := between_second s e p k hq hl u
  have y := between_integer s e hp hk hq hl x
  have r := cleared_real s e (p*q) (rightMap_canonical _ _ _ _ _) a b
  exact .andI (unrealify0_integer y) (.andI (unrealify1_integer y)
    (.andI r (trace_similitude s e (p*q) A B r a)))

#print axioms trace_similitude
#print axioms neighbor_similitude

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith
