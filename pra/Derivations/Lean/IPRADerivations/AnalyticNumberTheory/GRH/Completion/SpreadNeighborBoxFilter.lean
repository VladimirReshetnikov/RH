import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborBoxColumns

/-! Filter the centered box by a primitive recursive cost.
Only soundness is needed for the weighted lower bound. In
particular the filter may impose additional restrictions. -/

set_option autoImplicit false
set_option maxHeartbeats 165000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborBox

open_ipra
open LeanProofs.IPRA.Foundations.FilteredEnumeration (rank sel eqK equalizer_incl equalizer_unique)
open SpreadNeighborSquareShell (shell subst_shell value subst_value)
open SpreadNeighborCancellation (equal subst_equal)
open SpreadNeighborShellSampling (distinct)
open SpreadNeighborRankWeights (Program)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def size (C : PTm 2) (R N x : PTm n) :=
  rank (eqK C zero) (pw (base R) N) x

def word (C : PTm 2) (R N r x : PTm n) :=
  sel (eqK C zero) r (pw (base R) N) x

def valid (T V C : PTm 2) (M N R x : PTm n) :=
  Fm.all (lt (var 0) (pw (base (Syn.shift R)) (Syn.shift N)) ⟶
    (inst2 C (var 0) (Syn.shift x) ≐ zero) ⟶
    shell T V (Syn.shift M) (Syn.shift N) (vector (Syn.shift R) (Syn.shift N) (var 0)) (Syn.shift x))

ipra_subst size [rank,subst_base]
ipra_subst word [sel,Foundations.BoundedReflection.wit,subst_base]
ipra_subst valid [Syn.subst_shift,Syn.shift_subst,subst_vector,subst_base,subst_shell]

variable {C T V : PTm 2} {R M N x r s : PTm n}

theorem kept (h : Γ ⊢[PRAAx] lt r (size C R N x)) :
    Γ ⊢[PRAAx] lt (word C R N r x) (pw (base R) N) ⋏ inst2 C (word C R N r x) x ≐ zero := by
  have e := equalizer_incl C zero h
  exact .andI e.andE₁ (by simpa only [word,inst2,PTm.subst_zero] using e.andE₂)

theorem hits (a : Γ ⊢[PRAAx] valid T V C M N R x) (h : Γ ⊢[PRAAx] lt r (size C R N x)) :
    Γ ⊢[PRAAx] shell T V M N (vector R N (word C R N r x)) x := by
  have k := kept h
  ipra_elim a at (word C R N r x) with [k.andE₁,k.andE₂] using [subst_shell,subst_vector,subst_base]

theorem different (h : Γ ⊢[PRAAx] lt r (size C R N x)) (g : Γ ⊢[PRAAx] lt s (size C R N x))
    (e : Γ ⊢[PRAAx] equal (vector R N (word C R N r x)) (vector R N (word C R N s x)) N one) :
    Γ ⊢[PRAAx] r ≐ s := by
  have j := unique (kept h).andE₁ (kept g).andE₁ e
  exact (equalizer_unique C zero h j).eqTrans (equalizer_unique C zero g (.eqRefl _)).eqSymm

#print axioms hits
#print axioms different

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborBox
