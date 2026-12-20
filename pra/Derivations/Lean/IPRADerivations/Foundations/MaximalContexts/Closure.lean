import IPRADerivations.Foundations.MaximalContexts.Consistent

/-! For a quantifier-free conclusion one may reason separately in
each maximal consistent extension of the assumptions. The extension
decides even quantified intermediate statements. No decision oracle
is added to iPRA and no claim of witnesses for existentials is made. -/

set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.Foundations.MaximalContexts

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)} {T : Set (Fm PTm n)} {φ : Fm PTm n}

theorem close (max : Maximal Consistent T) (use : Uses T Γ)
    (proof : Γ ⊢[PRAAx] φ) : φ ∈ T :=
  General.close max use proof

theorem decide_formula (max : Maximal Consistent T) (a : Fm PTm n) :
    a ∈ T ∨ (a ⟶ Fm.bot) ∈ T :=
  General.decide_formula (Ax := PRAAx) max a

theorem incompatible (ok : Consistent T) (yes : φ ∈ T) (no : (φ ⟶ Fm.bot) ∈ T) : False :=
  ok (Δ := [φ, φ ⟶ Fm.bot]) (by simp [Uses,yes,no]) (.impE Prf.hyp1 Prf.hyp0)

theorem split (max : Maximal Consistent T) {a b : Fm PTm n} (h : (a ⋎ b) ∈ T) :
    a ∈ T ∨ b ∈ T :=
  General.split (Ax := PRAAx) max h

theorem of_maximal (q : φ.QF)
    (atEach : ∀ S, Maximal Consistent S → Uses S Γ → φ ∈ S) :
    Γ ⊢[PRAAx] φ := by
  apply LogicTactics.qf_dne q
  by_contra h
  let base := (φ ⟶ Fm.bot) :: Γ
  have ok : Consistent {a | a ∈ base} := fun keep bot => h (bot.weaken keep)
  obtain ⟨S, sub, max⟩ := extend ok
  exact incompatible max.1 (atEach S max (fun a ha => sub (List.mem_cons_of_mem _ ha)))
    (sub List.mem_cons_self)

#print axioms close
#print axioms decide_formula
#print axioms incompatible
#print axioms split
#print axioms of_maximal

end LeanProofs.IPRA.Foundations.MaximalContexts
