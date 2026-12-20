import IPRADerivations.Foundations.MaximalContexts.General
import IPRADerivations.Core.LogicTactics

/-! Maximal consistent extensions at fixed free arity. All derivations
use a finite list of hypotheses. Even if a chain of extensions has
no last element, one member therefore supports any given proof. -/

set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.Foundations.MaximalContexts

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)} {T : Set (Fm PTm n)} {φ : Fm PTm n}

def Uses (S : Set (Fm PTm n)) (Δ : List (Fm PTm n)) : Prop :=
  ∀ a ∈ Δ, a ∈ S

theorem prepend {Ω : Set (Fm PTm n)} {a : Fm PTm n} (ha : a ∈ Ω) (h : Uses Ω Γ) : Uses Ω (a :: Γ) := by
  simpa only [Uses,List.forall_mem_cons] using And.intro ha h

theorem Uses.nil {n : ℕ} {Ω : Set (Fm PTm n)} : Uses Ω [] :=
  fun _ h => nomatch h

/-- Collect membership proofs in order, so that the first premise is hypothesis zero.
The result is a proof of Uses for the list of the supplied formulas. -/
macro "ipra_uses " "[" hs:term,* "]" : term => do
  let mut proof ← `(LeanProofs.IPRA.Foundations.MaximalContexts.Uses.nil)
  for h in hs.getElems.toList.reverse do
    proof ← `(LeanProofs.IPRA.Foundations.MaximalContexts.prepend $h $proof)
  return proof

theorem item {Ω : Set (Fm PTm n)} (_ : Uses Ω Γ) (i : Fin Γ.length) : Γ ⊢[PRAAx] Γ.get i :=
  .hyp (List.get_mem _ _)

def Consistent (S : Set (Fm PTm n)) : Prop :=
  ∀ {Δ}, Uses S Δ → ¬ (Δ ⊢[PRAAx] Fm.bot)

theorem chain_support {C : Set (Set (Fm PTm n))} (chain : IsChain (· ⊆ ·) C)
    (live : C.Nonempty) (h : Uses (⋃₀ C) Γ) :
    ∃ s ∈ C, Uses s Γ :=
  General.chain_support chain live h

theorem extend (ok : Consistent T) :
    ∃ S, T ⊆ S ∧ Maximal Consistent S :=
  General.extend (Ax := PRAAx) (S := T) ok

theorem refute (max : Maximal Consistent T) (h : φ ∉ T) :
    ∃ Δ, Uses T Δ ∧ (Δ ⊢[PRAAx] (φ ⟶ Fm.bot)) :=
  General.refute (Ax := PRAAx) max h

#print axioms chain_support
#print axioms extend
#print axioms refute

#print axioms prepend
#print axioms item

end LeanProofs.IPRA.Foundations.MaximalContexts
