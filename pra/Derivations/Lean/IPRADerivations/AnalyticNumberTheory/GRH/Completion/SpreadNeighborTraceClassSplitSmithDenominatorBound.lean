import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithDenominatorPrime

/-! A transition carrying both traces has zero imaginary part if
it has a common denominator at most eighteen. Here that denominator
can be smaller than the product of the chart primes. -/

set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Denominator

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianIntegerCells (integerCells_congr_same)
open GaussianMatrixTransport (clearMap divide_clear subst_clearMap)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open GaussianPolynomialDeterminantTerms (subst_cell)
open GaussianRationalRightMapRank (subst_rightMap)
open GaussianRationalHorner (subst_qmul subst_qadd)
open GaussianRationalMetric (subst_qsub)
open GaussianRationalNaturalScale (naturalPoint subst_naturalPoint)
open SpreadCodedKroneckerDeterminant
open SpreadMatrixTrace (same row chain flip subst_same)
open SpreadCodedMatrixAlgebra
open SpreadNeighborSplitChart
open SpreadNeighborSplitWeak (width)
open SpreadCodedLatticeGeometry (subst_diagSplit subst_splitDiagVal)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {A B D N X Y U V L R K H J i j a b c p k q l u x y w : PTm n}

open SpreadCodedTraceFamily (unrealify1 unrealify1_canonical unrealify1_integer)

open SpreadCodedTraceFamily (matZero matZero_at subst_matZero subst_unrealify1 unrealify0_integer
  integerCells_matZero)

theorem zero_imag (s e : PTm n) (hc : Γ ⊢[PRAAx] le one c) (small : Γ ⊢[PRAAx] le c (num 18))
    (a : Γ ⊢[PRAAx] integerCells A (halfRank s e))
    (b : Γ ⊢[PRAAx] integerCells B (halfRank s e))
    (h : Γ ⊢[PRAAx] similitude s e c A B) :
    Γ ⊢[PRAAx] same B (matZero (halfRank s e) (halfRank s e)) (halfRank s e) (halfRank s e) := by
  unfold same row
  ipra_enter [hi,hj] with [hc,small,a,b,h] using [subst_halfRank,subst_integerCells,subst_similitude,subst_matZero]
  exact (lower_zero _ _ hc small a b h hi hj).eqTrans (matZero_at _ _ _ _ hi hj).eqSymm

theorem drop_zero (hc : Γ ⊢[PRAAx] le one c)
    (z : Γ ⊢[PRAAx] same (unrealify1 (clearMap X c (two*u)) u) (matZero u u) u u) :
    Γ ⊢[PRAAx] integerCells (unrealify1 (clearMap X one (two*u)) u) u := by
  have r := extract_clear (Γ := Γ) X u c one
  ipra_rw [Common.mul_one_right c] at r using [subst_same,subst_unrealify1,subst_clearMap]
  have e := chain (flip r) z
  have d := divide_clear hc (unrealify1_canonical (matScale_canonical (naturalPoint one) X (two*u) (two*u)))
  have f := chain (flip d) (chain (matScale_congr (.eqRefl _) e) (zero_scale _ u))
  exact integerCells_congr_same f (integerCells_matZero u)

theorem short_imag (s e p k : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hl : Γ ⊢[PRAAx] le l (halfRank s e))
    (hc : Γ ⊢[PRAAx] le one c) (small : Γ ⊢[PRAAx] le c (num 18))
    (h : Γ ⊢[PRAAx] maps s e p k q l X)
    (d : Γ ⊢[PRAAx] integerCells (clearMap (between s e p k q l X) c (width s e)) (width s e)) :
    Γ ⊢[PRAAx] integerCells (imag s e p k q l X one) (halfRank s e) := by
  have a := between_first s e p k hq hl h.andE₂.andE₁
  have b := between_second s e p k hq hl h.andE₂.andE₂
  have r := cleared_real s e c (rightMap_canonical _ _ _ _ _) a b
  have t := trace_similitude s e c _ _ r a
  exact drop_zero hc (zero_imag s e hc small (unrealify0_integer d) (unrealify1_integer d) t)

#print axioms zero_imag
#print axioms drop_zero
#print axioms short_imag

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Denominator
