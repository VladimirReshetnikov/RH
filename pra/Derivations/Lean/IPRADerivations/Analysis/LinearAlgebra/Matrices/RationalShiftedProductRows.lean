import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSlotExtension
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalShiftedColumn

/-! # Product tests using only shifted sums on the regular spaces

Each group element selects one entry in each column of the product.
The slot condition is applied to the difference of the two resulting
tables, with the dimensions of the two regular spaces independent. -/

set_option autoImplicit false
set_option maxHeartbeats 1730000
set_option maxRecDepth 31000

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy.Regular

open_ipra

open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open Simultaneous (total subst_total)
open RationalCyclicAction (power subst_power)
open RationalMatrixAlgebra (matMul subst_matMul)
open RationalTensorPower (slotRows subst_slotRows)

variable {n : ℕ} {Γ : List (Fm PTm n)}
  {q p d f Z A T A' T' a b N K i j : PTm n}

def shiftedProduct (q p d f a A T i j : PTm n) :=
  let m := a * total q p d f
  shiftedColumn q p d f a (matMul (power A m i) (power T m (succ j)) m m m)

def shiftedRows (q p d f Z A T A' T' a b i j : PTm n) :=
  let X := shiftedProduct q p d f a A T i j
  let Y := shiftedProduct q p d f b A' T' i j
  slotRows (leftSlotRows q p d f X Y one) Z one (Tuple.total q d one) f (Tuple.total p d f)

def shiftedProductAt (q p d f Z A T A' T' a b i K : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift K) ⟶
    shiftedRows (Syn.shift q) (Syn.shift p) (Syn.shift d) (Syn.shift f) (Syn.shift Z)
      (Syn.shift A) (Syn.shift T) (Syn.shift A') (Syn.shift T') (Syn.shift a) (Syn.shift b)
      (Syn.shift i) (var 0))

def shiftedProductRows (q p d f Z A T A' T' a b N K : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    shiftedProductAt (Syn.shift q) (Syn.shift p) (Syn.shift d) (Syn.shift f) (Syn.shift Z)
      (Syn.shift A) (Syn.shift T) (Syn.shift A') (Syn.shift T') (Syn.shift a) (Syn.shift b)
      (var 0) (Syn.shift K))

ipra_subst shiftedProduct [subst_shiftedColumn,subst_matMul,subst_power,subst_total]
ipra_subst shiftedRows [subst_slotRows,subst_leftSlotRows,subst_shiftedProduct,Tuple.subst_total]
ipra_subst shiftedProductAt [Syn.subst_shift,Syn.shift_subst,subst_shiftedRows]
ipra_subst shiftedProductRows [Syn.subst_shift,Syn.shift_subst,subst_shiftedProductAt]

theorem shiftedProductRows_at (rows : Γ ⊢[PRAAx] shiftedProductRows q p d f Z A T A' T' a b N K)
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j K) :
    Γ ⊢[PRAAx] shiftedRows q p d f Z A T A' T' a b i j := by
  ipra_elim rows at i with [hi] using [shiftedProductRows,subst_shiftedProductAt]
    at j with [hj] using [shiftedProductAt,subst_shiftedRows]

theorem slotProductRows_of_shifted (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (rows : Γ ⊢[PRAAx] shiftedProductRows q p d f Z A T A' T' a b N K) :
    let M := total q p d f
    let y := Simultaneous.args q p d f
    Γ ⊢[PRAAx] slotProductRows Span.columnActions Span.columnActions q p d f Z A T A' T'
      (a*M) (b*M) (data a M y) (data b M y) N K := by
  dsimp only [slotProductRows,slotProductAt]
  ipra_enter [hi,hj] with [hq,hp,rows] using [subst_shiftedProductRows,subst_slotOperatorRows,
    subst_matMul,subst_power,subst_total,subst_data,Simultaneous.subst_args]
  exact slotOperatorRows_of_columns hq hp (traceColumn_eq_shifted _ _ _ _ hq hp)
    (traceColumn_eq_shifted _ _ _ _ hq hp) (shiftedProductRows_at rows hi hj)

#print axioms shiftedProductRows_at
#print axioms slotProductRows_of_shifted

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy.Regular
