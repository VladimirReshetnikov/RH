import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalHenkinParameter

/-! A counterexample beyond each fixed threshold gives a consistent set of sentences about a single distinguished point. Each finite list uses just one of a directed family of bounds. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalHenkin

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness
open LeanProofs.IPRA.Foundations.NegativeTranslation (CPRAAx Retained)

variable {ι : Type} (G P : Fm PTm 1) (t : PTm 1) (B : ι → PTm 1)

def joins : Prop := ∀ i j, ∃ k,
  ([] : List (Fm PTm 1)) ⊢[PRAAx] le (B i) (B k) ⋏ le (B j) (B k)

def tail : Set (Fm CTm 0) :=
  {a | a = named G ∨ a = named (P ⟶ Fm.bot) ∨ ∃ k : ι, a = named (le (B k) t)}

theorem bound : ∀ a ∈ tail G P t B, maxConstFm a ≤ 1 := by
  rintro a (rfl | rfl | ⟨k,rfl⟩) <;> exact named_bound _

def initial (N : ι) (a : Fm CTm 0) : Prop :=
  a = named G ∨ a = named (P ⟶ Fm.bot) ∨ ∃ k, (([] : List (Fm PTm 1)) ⊢[PRAAx] le (B k) (B N)) ∧ a = named (le (B k) t)

variable [Inhabited ι]

theorem finite (join : joins B) {Δ : List (Fm CTm 0)} (h : UsesC (tail G P t B) Δ) :
    ∃ N : ι, ∀ a ∈ Δ, initial G P t B N a := by
  induction Δ with
  | nil => exact ⟨default,by simp⟩
  | cons b Δ ih =>
    obtain ⟨N,hN⟩ := ih fun a ha => h a (List.mem_cons_of_mem b ha)
    obtain ⟨j,hj⟩ : ∃ j : ι, initial G P t B j b := by
      rcases h b List.mem_cons_self with e | e | ⟨j,e⟩
      · exact ⟨default,.inl e⟩
      · exact ⟨default,.inr (.inl e)⟩
      · exact ⟨j,.inr (.inr ⟨j,le_refl _,e⟩)⟩
    have mono : ∀ {i m : ι} {a}, (([] : List (Fm PTm 1)) ⊢[PRAAx] le (B i) (B m)) → initial G P t B i a → initial G P t B m a := by
      rintro i m a hi (e | e | ⟨k,hk,e⟩)
      · exact .inl e
      · exact .inr (.inl e)
      · exact .inr (.inr ⟨k,le_trans hk hi,e⟩)
    obtain ⟨m,hm⟩ := join j N
    refine ⟨m,fun a ha => ?_⟩
    rcases List.mem_cons.mp ha with rfl | ha
    · exact mono hm.andE₁ hj
    · exact mono hm.andE₂ (hN a ha)

theorem consistent (join : joins B) (bad : ∀ k : ι, ∃ (M : PRAModel) (x : M.V), M.tm.Holds G ![x] ∧
    M.tm.Holds (le (B k) t) ![x] ∧ ¬ M.tm.Holds P ![x]) :
    ConsistentC (tail G P t B) := by
  intro Δ use
  obtain ⟨N,hN⟩ := finite G P t B join use
  obtain ⟨M,x,hg,ht,hp⟩ := bad N
  refine no_refutation M x fun a ha => ?_
  rcases hN a ha with rfl | rfl | ⟨k,hk,rfl⟩ <;> rw [restore_named]
  · exact hg
  · exact hp
  · have down : [le (B N) t] ⊢[PRAAx] le (B k) t :=
      le_trans hk.ofNil .hyp0
    exact M.sound down ![x] (by simpa using ht)

#print axioms bound
#print axioms finite
#print axioms consistent

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalHenkin
