import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnShearPresentation
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalShiftedProductRows

/-! # Cancelling the common column in two shifted traces

Fix a program for reading residual summands on each side. The
lengths and parameters of the two lists, their presentations,
and the common column can be chosen separately for every pair
of exponents. -/

set_option autoImplicit false
set_option maxHeartbeats 1930000
set_option maxRecDepth 32700

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily.ShearMoves.Presentation

open_ipra


open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open LeanProofs.IPRA.Analysis
open Simultaneous (total subst_total)
open RationalCyclicAction (power subst_power)
open RationalMatrixAlgebra (matMul subst_matMul)
open RationalProjectedEnergy.Regular
open RationalTensorPower (slotRows subst_slotRows)

variable (u v : Presentation) {n : ℕ} {Γ : List (Fm PTm n)}
  {F G : PTm 2} {q p d f a b X Y C k x A T A' T' i j N K : PTm n}

def expansion (F : PTm 2) (q p d f a X C : PTm n) :=
  Fm.ex (
    let k := fstT (var 0)
    let x := sndT (var 0)
    shiftedExpansion F (Syn.shift q) (Syn.shift p) (Syn.shift d) (Syn.shift f)
      (Syn.shift a) (Syn.shift X) (Syn.shift C) k x ⋏
    u.summands F (Syn.shift q) (Syn.shift d) (Syn.shift f)
      (Tuple.total (Syn.shift p) (Syn.shift d) (Syn.shift f)) one k x)

def common (F G : PTm 2) (q p d f a b X Y : PTm n) :=
  Fm.ex (u.expansion F (Syn.shift q) (Syn.shift p) (Syn.shift d) (Syn.shift f)
      (Syn.shift a) (Syn.shift X) (var 0) ⋏
    v.expansion G (Syn.shift q) (Syn.shift p) (Syn.shift d) (Syn.shift f)
      (Syn.shift b) (Syn.shift Y) (var 0))

ipra_subst expansion [Syn.shift_subst,Syn.subst_shift,subst_shiftedExpansion,subst_summands,Tuple.subst_total]
ipra_subst common [Syn.shift_subst,Syn.subst_shift,subst_expansion]

theorem expansion_intro (e : Γ ⊢[PRAAx] shiftedExpansion F q p d f a X C k x)
    (s : Γ ⊢[PRAAx] u.summands F q d f (Tuple.total p d f) one k x) :
    Γ ⊢[PRAAx] u.expansion F q p d f a X C := by
  unfold expansion
  ipra_witness (pairT k x) using [subst_shiftedExpansion,subst_summands,Tuple.subst_total,
    subst_fstT,subst_sndT]
  ipra_rw [fst_pair k x,snd_pair k x] using [subst_shiftedExpansion,subst_summands]
  exact .andI e s

theorem common_intro (s : Γ ⊢[PRAAx] u.expansion F q p d f a X C)
    (t : Γ ⊢[PRAAx] v.expansion G q p d f b Y C) :
    Γ ⊢[PRAAx] u.common v F G q p d f a b X Y := by
  unfold common
  ipra_witness C using [subst_expansion]
  exact .andI s t

theorem expansion_rows (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (s : Γ ⊢[PRAAx] u.expansion F q p d f a X C) :
    Γ ⊢[PRAAx] slotRows (leftSlotRows q p d f (shiftedColumn q p d f a X) C one)
      (radicalGram q d) one (Tuple.total q d one) f (Tuple.total p d f) := by
  unfold expansion at s
  ipra_rcases s as ⟨data⟩ with [hq,hp] using [subst_slotRows,subst_leftSlotRows,
    subst_shiftedColumn,subst_radicalGram,Tuple.subst_total]
  exact shiftedExpansion.slots hq hp data.andE₁ (u.each data.andE₂)

theorem common_rows (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (s : Γ ⊢[PRAAx] u.common v F G q p d f a b X Y) :
    Γ ⊢[PRAAx] slotRows (leftSlotRows q p d f (shiftedColumn q p d f a X)
      (shiftedColumn q p d f b Y) one) (radicalGram q d) one (Tuple.total q d one) f
      (Tuple.total p d f) := by
  unfold common at s
  ipra_rcases s as ⟨data⟩ with [hq,hp] using [subst_slotRows,subst_leftSlotRows,
    subst_shiftedColumn,subst_radicalGram,Tuple.subst_total]
  exact slotRows_common_column hq hp (u.expansion_rows hq hp data.andE₁)
    (v.expansion_rows hq hp data.andE₂)

def product (q p d f a A T i j : PTm n) :=
  let m := a * total q p d f
  matMul (power A m i) (power T m (succ j)) m m m

def productsAt (F G : PTm 2) (q p d f A T A' T' a b i K : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift K) ⟶
    let X := product (Syn.shift q) (Syn.shift p) (Syn.shift d) (Syn.shift f)
      (Syn.shift a) (Syn.shift A) (Syn.shift T) (Syn.shift i) (var 0)
    let Y := product (Syn.shift q) (Syn.shift p) (Syn.shift d) (Syn.shift f)
      (Syn.shift b) (Syn.shift A') (Syn.shift T') (Syn.shift i) (var 0)
    u.common v F G (Syn.shift q) (Syn.shift p) (Syn.shift d) (Syn.shift f)
      (Syn.shift a) (Syn.shift b) X Y)

def products (F G : PTm 2) (q p d f A T A' T' a b N K : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    u.productsAt v F G (Syn.shift q) (Syn.shift p) (Syn.shift d) (Syn.shift f)
      (Syn.shift A) (Syn.shift T) (Syn.shift A') (Syn.shift T') (Syn.shift a) (Syn.shift b)
      (var 0) (Syn.shift K))

ipra_subst product [subst_matMul,subst_power,subst_total]
ipra_subst productsAt [Syn.shift_subst,Syn.subst_shift,subst_common,subst_product]
ipra_subst products [Syn.shift_subst,Syn.subst_shift,subst_productsAt]

theorem products_at (h : Γ ⊢[PRAAx] u.products v F G q p d f A T A' T' a b N K)
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j K) :
    Γ ⊢[PRAAx] u.common v F G q p d f a b (product q p d f a A T i j)
      (product q p d f b A' T' i j) := by
  ipra_elim h at i with [hi] using [products,subst_productsAt]
    at j with [hj] using [productsAt,subst_common,subst_product]

theorem product_rows (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (h : Γ ⊢[PRAAx] u.products v F G q p d f A T A' T' a b N K) :
    Γ ⊢[PRAAx] shiftedProductRows q p d f (radicalGram q d) A T A' T' a b N K := by
  unfold shiftedProductRows shiftedProductAt
  ipra_enter [hi,hj] with [hq,hp,h] using [subst_shiftedRows,subst_radicalGram,subst_products]
  exact u.common_rows v hq hp (u.products_at v h hi hj)

#print axioms expansion_intro
#print axioms common_intro
#print axioms expansion_rows
#print axioms common_rows
#print axioms products_at
#print axioms product_rows

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily.ShearMoves.Presentation
