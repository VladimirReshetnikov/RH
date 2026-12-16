import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalCutEntries

/-! # Reading rate inputs from the two tables of cuts

Index the entries by the actual row and auxiliary parameter.
Both rates have positive divisor and denominator, including
when the moment exponent is zero. -/

set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 10500

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.PairRow

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Rates
open LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Gauges
  (subst_gain subst_squared subst_peak)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {cfg : PTm 1} {out piece left right : PTm 2}
variable {N u b m M W I A v z e C : PTm n}

def mixedTable (a : PairRow 2) (N u : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ (a.read (var 0) (Syn.shift u)).mixedEntry)

def sameTable (a : PairRow 2) (N u z : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ (a.read (var 0) (Syn.shift u)).sameEntry (Syn.shift z))

ipra_subst mixedTable [Syn.shift_subst,Syn.subst_shift,mixedEntry,cleared,disc,first,second,rank,tag,index,
  read,Side.read,Cut.read,Side.value,Cut.width,Cut.gauge,Cut.maximum,RationalCommonIndex.subst_pairValue,
  subst_gain,subst_squared,subst_peak]
ipra_subst sameTable [Syn.shift_subst,Syn.subst_shift,sameEntry,cleared,disc,first,second,tag,
  read,Side.read,Cut.read,Side.value,Cut.gauge,Cut.maximum,RationalCommonIndex.subst_pairValue,
  subst_gain,subst_squared,subst_peak]

theorem mixed_inputs (a : PairRow 2)
    (config : Γ ⊢[PRAAx] inst1 cfg u ≐ mixedData b m M (W*I) (W*A) v)
    (h : Γ ⊢[PRAAx] a.mixedTable N u) :
    Γ ⊢[PRAAx] (a.programs cfg out piece left right).mixedDataAt N u b m M W I A v := by
  refine .andI config ?_
  unfold mixedInputs
  ipra_enter [hw] using [subst_inst2]
  obtain ⟨d,t,r,l,_⟩ := a.evaluate cfg out piece left right (var 0) (Syn.subst (fun i => var i.succ) u)
  rw [d,t,r,l]
  have row := h.allOpen.wk.impE hw
  exact .andI (pw_one_le row.andE₁ _) (.andI (pw_one_le row.andE₂.andE₁.andE₁ _) row.andE₂.andE₂.andE₁)

theorem same_inputs (a : PairRow 2)
    (config : Γ ⊢[PRAAx] inst1 cfg u ≐ sameData e v C)
    (h : Γ ⊢[PRAAx] a.sameTable N u z) :
    Γ ⊢[PRAAx] (a.programs cfg out piece left right).diagonalDataAt N u e v C := by
  refine .andI config ?_
  unfold sameInputs
  ipra_enter [hw] using [subst_inst2]
  obtain ⟨d,t,_,l,_⟩ := a.evaluate cfg out piece left right (var 0) (Syn.subst (fun i => var i.succ) u)
  rw [d,t,l]
  have row := h.allOpen.wk.impE hw
  exact .andI (pw_one_le row.andE₁ _) (.andI (pw_one_le row.andE₂.andE₁.andE₁ _) row.andE₂.andE₂.andE₁)

#print axioms mixed_inputs
#print axioms same_inputs

end LeanProofs.IPRA.Analysis.PairedDiscriminants.PairRow
