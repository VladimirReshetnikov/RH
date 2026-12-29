import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnResidueShifted
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalShiftedGeneratorRows

/-! # Residue expansions for the finite generator tests

The expansion is for the difference of the two shifted columns.
Its finite list of summands may vary with the slot and both powers.
Only the powers used by the regular generator test occur here. -/

set_option autoImplicit false
set_option maxHeartbeats 2180000
set_option maxRecDepth 35400

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra


open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular (field subst_field)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open Simultaneous (total subst_total)
open RationalInvariantSubspace (extension subst_extension)
open RationalMetricTraceInequalities (powerTest subst_powerTest)
open RationalProjectedEnergy.Regular

variable {n : ℕ} {Γ : List (Fm PTm n)} {F V H : PTm 2}
  {q p d f a b A B L G K T r A' B' L' G' K' T' s i j N M k : PTm n}

def residueDifference (F V H : PTm 2) (q p d f A T A' T' a b i j : PTm n) :=
  residueSlots F V H q d f (Tuple.total p d f)
    (leftSlotRows q p d f (shiftedProduct q p d f a A T i j)
      (shiftedProduct q p d f b A' T' i j) one)

def residueProductAt (F V H : PTm 2) (q p d f A T A' T' a b i M : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift M) ⟶
    residueDifference F V H (Syn.shift q) (Syn.shift p) (Syn.shift d) (Syn.shift f)
      (Syn.shift A) (Syn.shift T) (Syn.shift A') (Syn.shift T') (Syn.shift a) (Syn.shift b)
      (Syn.shift i) (var 0))

def residueProducts (F V H : PTm 2) (q p d f A T A' T' a b N M : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    residueProductAt F V H (Syn.shift q) (Syn.shift p) (Syn.shift d) (Syn.shift f)
      (Syn.shift A) (Syn.shift T) (Syn.shift A') (Syn.shift T') (Syn.shift a) (Syn.shift b)
      (var 0) (Syn.shift M))

ipra_subst residueDifference [subst_residueSlots,Tuple.subst_total,subst_leftSlotRows,subst_shiftedProduct]
ipra_subst residueProductAt [Syn.shift_subst,Syn.subst_shift,subst_residueDifference]
ipra_subst residueProducts [Syn.shift_subst,Syn.subst_shift,subst_residueProductAt]

theorem residueProducts_at (h : Γ ⊢[PRAAx] residueProducts F V H q p d f A T A' T' a b N M)
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j M) :
    Γ ⊢[PRAAx] residueDifference F V H q p d f A T A' T' a b i j := by
  ipra_elim h at i with [hi] using [residueProducts,subst_residueProductAt]
    at j with [hj] using [residueProductAt,subst_residueDifference]

theorem residueProduct_rows (hq : Γ ⊢[PRAAx] field q d) (hp : Γ ⊢[PRAAx] le two p)
    (h : Γ ⊢[PRAAx] residueProducts F V H q p d f A T A' T' a b N M) :
    Γ ⊢[PRAAx] shiftedProductRows q p d f (radicalGram q d) A T A' T' a b N M := by
  unfold shiftedProductRows shiftedProductAt
  ipra_enter [hi,hj] with [hq,hp,h] using [subst_field,subst_shiftedRows,subst_radicalGram,subst_residueProducts]
  exact shiftedRows_of_residueSlots hq hp (residueProducts_at h hi hj)

def residueGeneratorAt (F V H : PTm 2) (q p d f a b B L G K T r B' L' G' K' T' s i : PTm n) :=
  let N := total q p d f
  let m := r+s
  residueProducts F V H q p d f
    (extension B L (powerTest G K r i) (a*N) r) (extension B L T (a*N) r)
    (extension B' L' (powerTest G' K' s i) (b*N) s) (extension B' L' T' (b*N) s)
    a b (succ (((m*m)*(m*m))*two)) (m*m)

def residueGenerators (F V H : PTm 2) (q p d f a b B L G K T r B' L' G' K' T' s k : PTm n) :=
  Fm.all (le (var 0) (Syn.shift k) ⟶
    residueGeneratorAt F V H (Syn.shift q) (Syn.shift p) (Syn.shift d) (Syn.shift f)
      (Syn.shift a) (Syn.shift b) (Syn.shift B) (Syn.shift L) (Syn.shift G) (Syn.shift K) (Syn.shift T)
      (Syn.shift r) (Syn.shift B') (Syn.shift L') (Syn.shift G') (Syn.shift K') (Syn.shift T')
      (Syn.shift s) (var 0))

ipra_subst residueGeneratorAt [subst_residueProducts,subst_total,subst_extension,subst_powerTest,
  InductTactics.subst_two,subst_ap2]
ipra_subst residueGenerators [Syn.shift_subst,Syn.subst_shift,subst_residueGeneratorAt]

theorem residueGenerator_rows (hq : Γ ⊢[PRAAx] field q d) (hp : Γ ⊢[PRAAx] le two p)
    (h : Γ ⊢[PRAAx] residueGenerators F V H q p d f a b B L G K T r B' L' G' K' T' s k) :
    Γ ⊢[PRAAx] shiftedGeneratorRows q p d f (radicalGram q d) a b
      B L G K T r B' L' G' K' T' s k := by
  unfold shiftedGeneratorRows
  ipra_enter [hi] with [hq,hp] using [subst_field,subst_shiftedGeneratorAt,subst_radicalGram,
    InductTactics.subst_two]
  exact residueProduct_rows hq hp (h.allOpen.wk.impE hi)

#print axioms residueProducts_at
#print axioms residueProduct_rows
#print axioms residueGenerator_rows

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
