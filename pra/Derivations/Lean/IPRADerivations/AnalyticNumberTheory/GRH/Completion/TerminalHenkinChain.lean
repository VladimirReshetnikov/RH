import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalModelGuard

/-! Henkin completion for theories with one distinguished constant.
The enumeration starts with a formula mentioning that constant so
the original chain can supply every witness above it. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalHenkin

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness

private theorem stage_consistent (T : Set (Fm CTm 0)) (ok : ConsistentC T)
    (bd : ∀ ψ ∈ T, maxConstFm ψ ≤ 1) (enum : ℕ → Fm CTm 1)
    (first : 1 ≤ maxConstFm (enum 0)) (k : ℕ) :
    ConsistentC (T ∪ (henkinChain ∅ enum k).1) := by
  induction k with
  | zero =>
    simp only [henkinChain, Set.union_empty]
    exact ok
  | succ k ih =>
    let st := henkinChain ∅ enum k
    let c := max st.2 (maxConstFm (enum k))
    have fresh : 1 ≤ c := by
      cases k with
      | zero => exact first.trans (Nat.le_max_right _ _)
      | succ k => exact Nat.le_trans (Nat.succ_le_succ (Nat.zero_le _)) (Nat.le_max_left _ _)
    have bound : ∀ ψ ∈ T ∪ st.1, maxConstFm ψ ≤ c := by
      intro ψ hψ
      rcases hψ with h | h
      · exact (bd ψ h).trans fresh
      · exact (henkinChain_bound ∅ (by simp) enum k ψ h).trans (Nat.le_max_left _ _)
    change ConsistentC (T ∪ insert (Fm.ex (enum k) ⟶ (enum k).subst (Syn.inst (CTm.const c))) st.1)
    rw [Set.union_insert]
    exact consistent_add_henkin ih bound (Nat.le_max_right _ _)

theorem extend (T : Set (Fm CTm 0)) (ok : ConsistentC T)
    (bd : ∀ ψ ∈ T, maxConstFm ψ ≤ 1) :
    ∃ S : Set (Fm CTm 0), T ⊆ S ∧ Maximal ConsistentC S ∧
      ∀ ψ : Fm CTm 1, Fm.ex ψ ∈ S → ∃ t : CTm 0, ψ.subst (Syn.inst t) ∈ S := by
  letI : Nonempty (Fm CTm 1) := ⟨Fm.bot⟩
  obtain ⟨e, onto⟩ := exists_surjective_nat (Fm CTm 1)
  let enum : ℕ → Fm CTm 1
    | 0 => Fm.eq (CTm.const 0) (CTm.const 0)
    | k + 1 => e k
  let stage (k : ℕ) := T ∪ (henkinChain ∅ enum k).1
  have mono : Monotone stage := fun _ _ h =>
    Set.union_subset_union Set.Subset.rfl (henkinChain_mono ∅ enum h)
  have chain : IsChain (· ⊆ ·) (Set.range stage) := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _
    exact (Nat.le_total i j).imp (fun h => mono h) (fun h => mono h)
  have good : ConsistentC (⋃₀ Set.range stage) := by
    intro Γ use
    obtain ⟨_, ⟨k, rfl⟩, support⟩ := chain_supportC chain (Set.range_nonempty stage) use
    exact stage_consistent T ok bd enum (Nat.le_refl 1) k support
  obtain ⟨S, sub, maximal⟩ := zorn_extendC good
  have incl (k : ℕ) : stage k ⊆ S :=
    Set.Subset.trans (Set.subset_sUnion_of_mem (Set.mem_range_self k)) sub
  refine ⟨S, Set.Subset.trans Set.subset_union_left (incl 0), maximal, ?_⟩
  intro ψ hex
  obtain ⟨k, rfl⟩ := onto ψ
  let c := max (henkinChain ∅ enum (k+1)).2 (maxConstFm (e k))
  have ax : (Fm.ex (e k) ⟶ (e k).subst (Syn.inst (CTm.const c))) ∈ S :=
    incl (k+2) (Or.inr (Set.mem_insert _ _))
  exact ⟨CTm.const c, max_closeC maximal
    (Γ := [Fm.ex (e k), Fm.ex (e k) ⟶ (e k).subst (Syn.inst (CTm.const c))])
    (by simp [UsesC, hex, ax]) (.impE Prf.hyp1 Prf.hyp0)⟩

#print axioms extend

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalHenkin
