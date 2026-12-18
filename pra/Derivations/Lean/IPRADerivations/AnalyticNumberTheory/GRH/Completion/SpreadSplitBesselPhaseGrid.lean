import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselPhaseBlock
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselGridFactor
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselGridEntry

/-! # The coset kernel is the repeated centered grid in phase order -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 40000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel

open_ipra
open LeanProofs.IPRA.Analysis
open SpreadDualVolume (dimension subst_dimension)
open SpreadSingular (field subst_field)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalCenteredFrame (repeatedGrid subst_repeatedGrid)
open RationalCoordinateProjection (permutedCells permutedRow)
open RationalDivision (rationalEq_trans rationalEq_of_eq)
open RationalMatrixAlgebra (cell_congr)
open Rows.Labels (Valid repeats subst_repeats rank_factors)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q p r k f : PTm n}
    (hq : Γ ⊢[PRAAx] field q (dimension r k)) (hp : Γ ⊢[PRAAx] field p (dimension r k))
    (hr : Γ ⊢[PRAAx] le one r) (hk : Γ ⊢[PRAAx] le one k) (hf : Γ ⊢[PRAAx] le one f)

include hq hp hr hk hf

theorem phase_grid_label {y z : Rows.Labels n} (hy : Valid Γ q p r k f y) (hz : Valid Γ q p r k f z) :
    let G := repeatedGrid q p (repeats q p r k f) (middleOrder q p k f)
    Γ ⊢[PRAAx] rationalEq (cell (cosetBlock q p r k f) (y.rank q p r k f) (z.rank q p r k f))
      (cell G (y.index q p r k f) (z.index q p r k f)) := by
  have a := phase_point_lt hq hp hr hk hf hy
  have b := phase_point_lt hq hp hr hk hf hz
  have x := rank_factors hq hp hr hk hf hy
  have w := rank_factors hq hp hr hk hf hz
  have left := grid_axis false hq hp hk hr hf a b hy.hi hz.hi hy.hu hz.hu hy.ha hz.ha x.andE₁ w.andE₁
  have right := grid_axis true hq hp hk hr hf a b hy.hj hz.hj hy.hv hz.hv hy.hb hz.hb x.andE₂ w.andE₂
  exact rationalEq_trans (phase_block hq hp hr hk hf hy hz)
    (grid_label hq hp hr hk hf hy hz left right)

theorem phase_grid_cell {i j : PTm n}
    (hi : Γ ⊢[PRAAx] lt i (phaseCount q p r k f)) (hj : Γ ⊢[PRAAx] lt j (phaseCount q p r k f)) :
    let G := repeatedGrid q p (repeats q p r k f) (middleOrder q p k f)
    let z := Rows.Labels.args q p r k f
    Γ ⊢[PRAAx] rationalEq (cell (cosetBlock q p r k f)
      (inst2 Rows.Labels.order i z) (inst2 Rows.Labels.order j z)) (cell G i j) := by
  intro G z
  have e := (phase_length hq hp hk f).eqSymm
  have a := lt_congr (.eqRefl _) e hi
  have b := lt_congr (.eqRefl _) e hj
  have h := phase_grid_label hq hp hr hk hf (Rows.Labels.valid a) (Rows.Labels.valid b)
  have ei := Rows.Labels.order_at (Γ := Γ) q p r k f i
  have ej := Rows.Labels.order_at (Γ := Γ) q p r k f j
  exact rationalEq_trans (rationalEq_of_eq (cell_congr (.eqRefl (cosetBlock q p r k f)) ei ej))
    (rationalEq_trans h (rationalEq_of_eq (cell_congr (.eqRefl G)
      (Rows.Labels.index_read a) (Rows.Labels.index_read b))))

theorem phase_grid :
    Γ ⊢[PRAAx] gridPermutation Rows.Labels.order Rows.Labels.inverse q p r k f
      (repeats q p r k f) (Rows.Labels.args q p r k f) := by
  have a := phase_order hq hp hr hk hf
  refine .andI a.andE₁ (.andI a.andE₂ ?_)
  unfold permutedCells permutedRow
  ipra_enter [hi,hj] with [hq,hp,hr,hk,hf] using [subst_dimension,subst_field,subst_middleOrder,
    subst_repeats,subst_cosetBlock,subst_repeatedGrid,Rows.Labels.subst_args,subst_inst2,subst_cell,
    subst_rationalEq]
  exact phase_grid_cell hq hp hr hk hf hi hj

#print axioms phase_grid_label
#print axioms phase_grid_cell
#print axioms phase_grid

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
