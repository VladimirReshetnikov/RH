import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitCubeValuation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitCubeProduct

/-! Certification of a finite binary inverse from four modular dot products. -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitChart

open_ipra exports
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalNaturalScale (naturalPoint subst_naturalPoint natural_point_zero natural_point_one
  natural_point_add natural_point_mul)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open SpreadNeighborSplitWeak (liftTable lift_at natural_chart subst_liftTable)
open SpreadNeighborTraceForm (pull subst_pull)
open SpreadCodedPAdicIntegrality
open SpreadCodedMatrixAlgebra
open SpreadNeighborOrdinaryBlock (block block00 block01 block10 block11 lt_two_cases)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p q i j k x y : PTm n}

open GaussianScalarColumnSelection (cell_congr)
open GaussianRationalLagrangeCardinals (delta_equal delta_unequal)
open GaussianRationalSyntheticDivision (qsub_congr)

private theorem move {A a b : PTm n} (h : Γ ⊢[PRAAx] qDivisible p k (cell A a b))
    (u : Γ ⊢[PRAAx] i ≐ a) (v : Γ ⊢[PRAAx] j ≐ b) :
    Γ ⊢[PRAAx] qDivisible p k (cell A i j) :=
  qDivisible_congr _ _ (cell_congr (.eqRefl _) u v).eqSymm h

theorem all_four {A : PTm n}
    (a : Γ ⊢[PRAAx] qDivisible p k (cell A zero zero))
    (b : Γ ⊢[PRAAx] qDivisible p k (cell A zero one))
    (c : Γ ⊢[PRAAx] qDivisible p k (cell A one zero))
    (d : Γ ⊢[PRAAx] qDivisible p k (cell A one one)) :
    Γ ⊢[PRAAx] matDivisible p k A two two := by
  unfold matDivisible matDivisibleRow
  ipra_enter [hi,hj] with [a,b,c,d] using [subst_cell, subst_qDivisible]
  ipra_rcases lt_two_cases hi as iz | io with [hj,a,b,c,d]
  · ipra_rcases lt_two_cases hj as jz | jo with [iz,a,b]
    · exact move a iz jz
    · exact move b iz jo
  · ipra_rcases lt_two_cases hj as jz | jo with [io,c,d]
    · exact move c io jz
    · exact move d io jo

private theorem defect {A M : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (u : Γ ⊢[PRAAx] M ≐ succ (pred M)) (e : Γ ⊢[PRAAx] M ≐ pw p k)
    (hi : Γ ⊢[PRAAx] lt i two) (hj : Γ ⊢[PRAAx] lt j two)
    (ha : Γ ⊢[PRAAx] cell A i j ≐ naturalPoint x)
    (hb : Γ ⊢[PRAAx] cell (matId two) i j ≐ naturalPoint y)
    (r : Γ ⊢[PRAAx] rem x M ≐ rem y M) :
    Γ ⊢[PRAAx] qDivisible p k (cell (matSub A (matId two) two two) i j) :=
  qDivisible_congr _ _ ((matSub_at _ _ _ _ _ _ hi hj).eqTrans (qsub_congr ha hb)).eqSymm
    (valuation hp u e r)

/- `SpreadNeighborSplitChart.columns` and `SpreadNeighborSplitChart.rows` are also declared by
`SpreadNeighborTraceClassSplitCatalogImage` and `SpreadNeighborTraceClassSplitRows`, and the umbrella
imports all three modules. The two tables of this module therefore live in `Cube` and are exported:
modules that import this one keep writing `columns` and `rows`. -/
namespace Cube

def columns (a b t : PTm n) := four a b t t
def rows (a b t w : PTm n) := four w (b*w) (t*w) (t*a*w)
ipra_subst columns [subst_four]
ipra_subst rows [subst_four]

end Cube

export Cube (columns rows subst_columns subst_rows)

theorem inverse_chart {M a b t w : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (u : Γ ⊢[PRAAx] M ≐ succ (pred M))
    (e : Γ ⊢[PRAAx] M ≐ pw p k)
    (h : Γ ⊢[PRAAx] (rem (a*w+b*(t*w)) M ≐ rem one M) ⋏
      dvd M (a*(b*w)+b*(t*a*w)) ⋏ dvd M (t*w+t*(t*w)) ⋏
      (rem (t*(b*w)+t*(t*a*w)) M ≐ rem one M)) :
    Γ ⊢[PRAAx] matDivisible p k
      (matSub (rightMap (columns a b t) (rows a b t w) two two two) (matId two) two two) two two := by
  have ne : Γ ⊢[PRAAx] neg ((zero : PTm n) ≐ one) :=
    .impI (lt_irrefl zero _ (lt_congr (.eqRefl zero) Prf.hyp0.eqSymm (le_refl one)))
  have en : Γ ⊢[PRAAx] neg ((one : PTm n) ≐ zero) := .impI (.impE ne.wk Prf.hyp0.eqSymm)
  refine all_four ?_ ?_ ?_ ?_
  · exact defect hp u e lo lo
      (dot_two lo lo (four00 _ _ _ _) (four01 _ _ _ _) (four00 _ _ _ _) (four10 _ _ _ _))
      ((matId_at _ _ _ lo lo).eqTrans ((delta_equal _ _ (.eqRefl _)).eqTrans natural_point_one.eqSymm))
      h.andE₁
  · exact defect hp u e lo hi
      (dot_two lo hi (four00 _ _ _ _) (four01 _ _ _ _) (four01 _ _ _ _) (four11 _ _ _ _))
      ((matId_at _ _ _ lo hi).eqTrans ((delta_unequal _ _ ne).eqTrans natural_point_zero.eqSymm))
      (h.andE₂.andE₁.eqTrans (rem_zero _).eqSymm)
  · exact defect hp u e hi lo
      (dot_two hi lo (four10 _ _ _ _) (four11 _ _ _ _) (four00 _ _ _ _) (four10 _ _ _ _))
      ((matId_at _ _ _ hi lo).eqTrans ((delta_unequal _ _ en).eqTrans natural_point_zero.eqSymm))
      (h.andE₂.andE₂.andE₁.eqTrans (rem_zero _).eqSymm)
  · exact defect hp u e hi hi
      (dot_two hi hi (four10 _ _ _ _) (four11 _ _ _ _) (four01 _ _ _ _) (four11 _ _ _ _))
      ((matId_at _ _ _ hi hi).eqTrans ((delta_equal _ _ (.eqRefl _)).eqTrans natural_point_one.eqSymm))
      h.andE₂.andE₂.andE₂

#print axioms inverse_chart

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitChart
