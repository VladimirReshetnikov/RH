import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnRadicalContributions
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalShiftedExpansion
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSlotDifference

/-! # One marked slot from two shifted expansions

Each side has its own list of translated radicals and its own
multiplicities. Only the shared part of the two sums has to match
as a function of the group element. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra

open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open LeanProofs.IPRA.Analysis
open Simultaneous (total_product total_pos)
open RationalGreedySubspaceSelection (subst_matSum)
open RationalInnerInverse (inRows)
open RationalMatrixAlgebra (subst_matEq)
open RationalProjectedEnergy.Regular
open RationalTensorPower (tensorSlot)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F G b c g h : PTm 2}
  {q p d f a u X Y C j k l x y : PTm n}

def radicalExpansion (F b g : PTm 2) (q p d f a X C j k x : PTm n) :=
  shiftedExpansion F q p d f a X C k x ⋏
  radicalContributions F b g q d f (Tuple.total p d f) j one k x

ipra_subst radicalExpansion [subst_shiftedExpansion,subst_radicalContributions,Tuple.subst_total]

theorem radicalExpansion_rows (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hj : Γ ⊢[PRAAx] lt j f)
    (e : Γ ⊢[PRAAx] radicalExpansion F b g q p d f a X C j k x) :
    let m := Tuple.total q d one
    let B := Tuple.total p d f
    let N := pw m f*B
    let D := leftSlotRows q p d f (shiftedColumn q p d f a X) C one
    Γ ⊢[PRAAx] inRows (tensorSlot (radicalGram q d) m f B j) D N N one := by
  have size := (total_product d f hq hp).eqTrans (congrMul (Tuple.total_power d f hq) (.eqRefl _))
  have pos := le_congr (.eqRefl one) size (total_pos d f hq hp)
  refine rows_of_radical_contributions hj pos e.andE₂ ?_
  ipra_rw [← size] using [subst_matEq,subst_matSum]
  exact shiftedExpansion_rows hq hp e.andE₁

theorem slot_of_radical_expansions (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hj : Γ ⊢[PRAAx] lt j f)
    (left : Γ ⊢[PRAAx] radicalExpansion F b g q p d f a X C j k x)
    (right : Γ ⊢[PRAAx] radicalExpansion G c h q p d f u Y C j l y) :
    let m := Tuple.total q d one
    let B := Tuple.total p d f
    let N := pw m f*B
    let D := leftSlotRows q p d f (shiftedColumn q p d f a X) (shiftedColumn q p d f u Y) one
    Γ ⊢[PRAAx] inRows (tensorSlot (radicalGram q d) m f B j) D N N one :=
  leftSlotRows_inRows hq hp (radicalExpansion_rows hq hp hj left)
    (radicalExpansion_rows hq hp hj right)

#print axioms radicalExpansion_rows
#print axioms slot_of_radical_expansions

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
