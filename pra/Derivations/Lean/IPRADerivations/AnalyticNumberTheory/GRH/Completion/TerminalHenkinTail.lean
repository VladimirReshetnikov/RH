import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalHenkinParameter

/-! A counterexample beyond each fixed threshold gives a consistent set of sentences about a single distinguished point. Each finite list uses only a largest numeral. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalHenkin

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness
open LeanProofs.IPRA.Foundations.NegativeTranslation (CPRAAx Retained)

variable (G P : Fm PTm 1) (t : PTm 1)

def tail : Set (Fm CTm 0) :=
  {a | a = named G ∨ a = named (P ⟶ Fm.bot) ∨ ∃ k : ℕ, a = named (le (num k) t)}

theorem bound : ∀ a ∈ tail G P t, maxConstFm a ≤ 1 := by
  rintro a (rfl | rfl | ⟨k,rfl⟩) <;> exact named_bound _

def initial (N : ℕ) (a : Fm CTm 0) : Prop :=
  a = named G ∨ a = named (P ⟶ Fm.bot) ∨ ∃ k ≤ N, a = named (le (num k) t)

theorem finite {Δ : List (Fm CTm 0)} (h : UsesC (tail G P t) Δ) :
    ∃ N : ℕ, ∀ a ∈ Δ, initial G P t N a := by
  induction Δ with
  | nil => exact ⟨0,by simp⟩
  | cons b Δ ih =>
    obtain ⟨N,hN⟩ := ih fun a ha => h a (List.mem_cons_of_mem b ha)
    obtain ⟨j,hj⟩ : ∃ j : ℕ, initial G P t j b := by
      rcases h b List.mem_cons_self with e | e | ⟨j,e⟩
      · exact ⟨0,.inl e⟩
      · exact ⟨0,.inr (.inl e)⟩
      · exact ⟨j,.inr (.inr ⟨j,le_rfl,e⟩)⟩
    have mono : ∀ {i m : ℕ} {a}, i ≤ m → initial G P t i a → initial G P t m a := by
      rintro i m a hi (e | e | ⟨k,hk,e⟩)
      · exact .inl e
      · exact .inr (.inl e)
      · exact .inr (.inr ⟨k,Nat.le_trans hk hi,e⟩)
    refine ⟨max j N,fun a ha => ?_⟩
    rcases List.mem_cons.mp ha with rfl | ha
    · exact mono (Nat.le_max_left _ _) hj
    · exact mono (Nat.le_max_right _ _) (hN a ha)

theorem consistent (bad : ∀ k : ℕ, ∃ (M : PRAModel) (x : M.V), M.tm.Holds G ![x] ∧
    M.tm.Holds (le (num k) t) ![x] ∧ ¬ M.tm.Holds P ![x]) :
    ConsistentC (tail G P t) := by
  intro Δ use
  obtain ⟨N,hN⟩ := finite G P t use
  obtain ⟨M,x,hg,ht,hp⟩ := bad N
  refine no_refutation M x fun a ha => ?_
  rcases hN a ha with rfl | rfl | ⟨k,hk,rfl⟩ <;> rw [restore_named]
  · exact hg
  · exact hp
  · have down : [le (num N) t] ⊢[PRAAx] le (num k) t :=
      le_trans (OrderTactics.num_le_num hk) .hyp0
    exact M.sound down ![x] (by simpa using ht)

#print axioms bound
#print axioms finite
#print axioms consistent

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalHenkin
