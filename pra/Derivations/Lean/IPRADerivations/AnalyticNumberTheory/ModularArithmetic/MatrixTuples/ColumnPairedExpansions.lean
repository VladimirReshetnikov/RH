import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnShiftedRadicals
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalShiftedProductRows

/-! # From slotwise expansions to the product row test

The two expansions at each slot use a common column. All input data,
including the shared column and the lengths of the lists, may depend
on the slot. The exponents refer to the ambient operators. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 27000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra

open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open LeanProofs.IPRA.Analysis
open Simultaneous (total subst_total)
open RationalCyclicAction (power subst_power)
open RationalInnerInverse (subst_inRows)
open RationalMatrixAlgebra (matMul subst_matMul)
open RationalProjectedEnergy.Regular
open RationalTensorPower (slotRows subst_tensorSlot)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F G b c g h K L C : PTm 2}
  {q p d f a u X Y A T A' T' i j z : PTm n}

def pairedExpansionsAt (F b g K G c h L C : PTm 2) (q p d f a u X Y z j : PTm n) :=
  let e := inst2 C j z
  let y := pairT j z
  radicalExpansion F b g q p d f a X e j (inst2 K j z) y ⋏
  radicalExpansion G c h q p d f u Y e j (inst2 L j z) y

def pairedExpansions (F b g K G c h L C : PTm 2) (q p d f a u X Y z : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift f) ⟶ pairedExpansionsAt F b g K G c h L C
    (Syn.shift q) (Syn.shift p) (Syn.shift d) (Syn.shift f) (Syn.shift a) (Syn.shift u)
    (Syn.shift X) (Syn.shift Y) (Syn.shift z) (var 0))

ipra_subst pairedExpansionsAt [subst_radicalExpansion,subst_inst2]
ipra_subst pairedExpansions [Syn.shift_subst,Syn.subst_shift,subst_pairedExpansionsAt]

theorem pairedExpansions_at
    (e : Γ ⊢[PRAAx] pairedExpansions F b g K G c h L C q p d f a u X Y z)
    (hj : Γ ⊢[PRAAx] lt j f) :
    Γ ⊢[PRAAx] pairedExpansionsAt F b g K G c h L C q p d f a u X Y z j := by
  ipra_elim e at j with [hj] using [pairedExpansions,subst_pairedExpansionsAt]

theorem slotRows_of_pairedExpansions (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (e : Γ ⊢[PRAAx] pairedExpansions F b g K G c h L C q p d f a u X Y z) :
    let D := leftSlotRows q p d f (shiftedColumn q p d f a X) (shiftedColumn q p d f u Y) one
    Γ ⊢[PRAAx] slotRows D (radicalGram q d) one (Tuple.total q d one) f (Tuple.total p d f) := by
  dsimp only [slotRows]
  ipra_enter [hj] with [hq,hp,e] using [subst_pairedExpansions,subst_inRows,subst_tensorSlot,
    subst_radicalGram,subst_leftSlotRows,subst_shiftedColumn,Tuple.subst_total,subst_ap2]
  have pair := pairedExpansions_at e hj
  exact slot_of_radical_expansions hq hp hj pair.andE₁ pair.andE₂

def testProduct (q p d f a A T i j : PTm n) :=
  let m := a * total q p d f
  matMul (power A m i) (power T m (succ j)) m m m

ipra_subst testProduct [subst_matMul,subst_power,subst_total]

theorem shiftedRows_of_pairedExpansions (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (e : Γ ⊢[PRAAx] pairedExpansions F b g K G c h L C q p d f a u
      (testProduct q p d f a A T i j) (testProduct q p d f u A' T' i j) z) :
    Γ ⊢[PRAAx] shiftedRows q p d f (radicalGram q d) A T A' T' a u i j :=
  slotRows_of_pairedExpansions hq hp e

#print axioms pairedExpansions_at
#print axioms slotRows_of_pairedExpansions
#print axioms shiftedRows_of_pairedExpansions

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
