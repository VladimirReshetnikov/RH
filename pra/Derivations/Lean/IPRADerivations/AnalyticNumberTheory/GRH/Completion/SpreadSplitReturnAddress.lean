import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitComplement

/-! A coordinate address below the word length must be returned
by the reader. This direction rules out duplicate low addresses.
Read the packed word from the raw tuple before adding the identity. -/

set_option autoImplicit false
set_option maxHeartbeats 215000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit

open_ipra exports
open SpreadSingular
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum
  (contract subst_contract boundedRange inverseLaw subst_boundedRange subst_inverseLaw)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def returnsAt (D : PTm 3) (E : PTm 2) (m z l i j : PTm n) :=
  let k := inst3 D i j (pairT l z)
  lt k m ⟶ inst2 E k z ≐ pairT l (pairT i j)

def returnsColumn (D : PTm 3) (E : PTm 2) (N m z l j : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    returnsAt D E (Syn.shift m) (Syn.shift z) (Syn.shift l) (var 0) (Syn.shift j))

def returnsPlace (D : PTm 3) (E : PTm 2) (N m z l : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    returnsColumn D E (Syn.shift N) (Syn.shift m) (Syn.shift z) (Syn.shift l) (var 0))

def returnsEntries (D : PTm 3) (E : PTm 2) (N s m z : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift s) ⟶
    returnsPlace D E (Syn.shift N) (Syn.shift m) (Syn.shift z) (var 0))

ipra_subst returnsAt
ipra_subst returnsColumn [Syn.subst_shift,Syn.shift_subst]
ipra_subst returnsPlace [Syn.subst_shift,Syn.shift_subst]
ipra_subst returnsEntries [Syn.subst_shift,Syn.shift_subst]

theorem address_read (p N a l i j : PTm n) :
    Γ ⊢[PRAAx] atAddress p N a (pairT l (pairT i j)) ≐ cell p N a l i j := by
  unfold atAddress
  ipra_pair_simp using [subst_cell]

theorem return_cell (D : PTm 3) (E : PTm 2) (p N m z a l i j : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (h : Γ ⊢[PRAAx] returnsAt D E m z l i j)
    (low : Γ ⊢[PRAAx] lt (inst3 D i j (pairT l z)) m) :
    Γ ⊢[PRAAx] digit p (unpack E p N m z a) (inst3 D i j (pairT l z)) ≐ cell p N a l i j := by
  refine (unpack_digit _ _ _ _ _ _ _ hp low).eqTrans ?_
  ipra_rw [h.impE low] using [subst_atAddress]
  exact address_read _ _ _ _ _ _

#print axioms return_cell

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
