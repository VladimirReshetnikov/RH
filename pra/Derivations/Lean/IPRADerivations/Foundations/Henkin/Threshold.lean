import IPRADerivations.Foundations.Henkin.Parameter

/-! Compactness extracts one sufficient bound from a directed family.
Only the guard, that bound and the conclusion enter the iPRA derivation. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.Foundations.Henkin

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness
open LeanProofs.IPRA.Foundations.NegativeTranslation (Retained)

/-! ## Nonstandard values of unary terms -/

theorem above (M : PRAModel) (x : M.V) (t : PTm 1) (k : ℕ) :
    M.tm.Holds (le (num (k + 1)) t) ![x] ↔
      M.tm.Holds (lt (num k : PTm 1) (var 0)) ![M.tm.eval t ![x]] := by
  let σ : Fin 1 → PTm 1 := fun _ => t
  have eq : (fun i => M.tm.eval (σ i) ![x]) = ![M.tm.eval t ![x]] := by
    funext i
    fin_cases i
    rfl
  have h := M.tm.holds_subst (lt (num k : PTm 1) (var 0)) σ ![x]
  rw [eq] at h
  simp only [subst_lt, PTm.subst_num, Syn.subst_var] at h
  exact h

/-- Preserving quantifier-free truth at a point preserves nonstandard values of unary terms. -/
theorem transfer_nonstandard (M : PRAModel) (x : M.V) (N : PRAModel) (y : N.V)
    (preserve : ∀ a : Fm PTm 1, a.QF → M.tm.Holds a ![x] → N.tm.Holds a ![y])
    (t : PTm 1) (h : M.Nonstandard (M.tm.eval t ![x])) :
    N.Nonstandard (N.tm.eval t ![y]) :=
  fun k => (above N y t k).mp (preserve _ (le_QF _ _) ((above M x t k).mpr (h k)))

#print axioms above
#print axioms transfer_nonstandard

/-! ## Finite subsets of a directed family of bounds -/

section

variable {ι : Type} (G P : Fm PTm 1) (t : PTm 1) (B : ι → PTm 1)

def joins : Prop := ∀ i j, ∃ k,
  ([] : List (Fm PTm 1)) ⊢[PRAAx] le (B i) (B k) ⋏ le (B j) (B k)

def tail : Set (Fm CTm 0) :=
  {a | a = named G ∨ a = named (P ⟶ Fm.bot) ∨ ∃ k : ι, a = named (le (B k) t)}

theorem bound : ∀ a ∈ tail G P t B, maxConstFm a ≤ 1 := by
  rintro a (rfl | rfl | ⟨k, rfl⟩) <;> exact named_bound _

def initial (N : ι) (a : Fm CTm 0) : Prop :=
  a = named G ∨ a = named (P ⟶ Fm.bot) ∨
    ∃ k, (([] : List (Fm PTm 1)) ⊢[PRAAx] le (B k) (B N)) ∧ a = named (le (B k) t)

variable [Inhabited ι]

theorem finite (join : joins B) {Δ : List (Fm CTm 0)} (h : UsesC (tail G P t B) Δ) :
    ∃ N : ι, ∀ a ∈ Δ, initial G P t B N a := by
  induction Δ with
  | nil => exact ⟨default, by simp⟩
  | cons b Δ ih =>
    rw [UsesC, List.forall_mem_cons] at h
    obtain ⟨N, hN⟩ := ih h.2
    obtain ⟨j, hj⟩ : ∃ j : ι, initial G P t B j b := by
      rcases h.1 with e | e | ⟨j, e⟩
      · exact ⟨default, .inl e⟩
      · exact ⟨default, .inr (.inl e)⟩
      · exact ⟨j, .inr (.inr ⟨j, le_refl _, e⟩)⟩
    have mono {i m : ι} {a} (hi : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (B i) (B m)) :
        initial G P t B i a → initial G P t B m a := by
      rintro (e | e | ⟨k, hk, e⟩)
      · exact .inl e
      · exact .inr (.inl e)
      · exact .inr (.inr ⟨k, le_trans hk hi, e⟩)
    obtain ⟨m, hm⟩ := join j N
    exact ⟨m, List.forall_mem_cons.mpr ⟨mono hm.andE₁ hj, fun a ha => mono hm.andE₂ (hN a ha)⟩⟩

theorem consistent (join : joins B)
    (bad : ∀ k : ι, ∃ (M : PRAModel) (x : M.V), M.tm.Holds G ![x] ∧
      M.tm.Holds (le (B k) t) ![x] ∧ ¬ M.tm.Holds P ![x]) :
    ConsistentC (tail G P t B) := by
  intro Δ use
  obtain ⟨N, hN⟩ := finite G P t B join use
  obtain ⟨M, x, hg, ht, hp⟩ := bad N
  refine no_refutation M x fun a ha => ?_
  rcases hN a ha with rfl | rfl | ⟨k, hk, rfl⟩ <;> rw [restore_named]
  · exact hg
  · exact hp
  · have down : [le (B N) t] ⊢[PRAAx] le (B k) t :=
      le_trans hk.ofNil .hyp0
    exact M.sound down ![x] (by simpa using ht)

#print axioms bound
#print axioms finite
#print axioms consistent

end

/-! ## Compactness for retained formulas -/

variable (G P : Fm PTm 1) (t : PTm 1)

variable {ι : Type} [Inhabited ι] (B : ι → PTm 1)

theorem counterexample (join : joins B)
    (bad : ∀ k : ι, ∃ (M : PRAModel) (x : M.V), M.tm.Holds G ![x] ∧
      M.tm.Holds (le (B k) t) ![x] ∧ ¬ M.tm.Holds P ![x]) :
    ∃ (M : PRAModel) (x : M.V), M.tm.Holds G ![x] ∧
      (∀ k, M.tm.Holds (le (B k) t) ![x]) ∧ ¬ M.tm.Holds P ![x] := by
  obtain ⟨S, inc, mx, wit⟩ :=
    henkin_extend (tail G P t B) (consistent G P t B join bad) (bound G P t B)
  obtain ⟨M, x, truth⟩ := pointed S mx wit
  have here : ∀ a, named a ∈ tail G P t B → M.tm.Holds a ![x] := fun a h =>
    (truth a).mpr (inc h)
  refine ⟨M, x, here _ (.inl rfl), ?_, here (P ⟶ Fm.bot) (.inr (.inl rfl))⟩
  intro k
  exact here _ (.inr (.inr ⟨k, rfl⟩))

theorem uniform (join : joins B) (hg : Retained G) (hp : Retained P)
    (h : ∀ (M : PRAModel) (x : M.V), M.tm.Holds G ![x] →
      (∀ k, M.tm.Holds (le (B k) t) ![x]) → M.tm.Holds P ![x]) :
    ∃ k : ι, [G, le (B k) t] ⊢[PRAAx] P := by
  by_contra none
  have bad : ∀ k : ι, ∃ (M : PRAModel) (x : M.V), M.tm.Holds G ![x] ∧
      M.tm.Holds (le (B k) t) ![x] ∧ ¬ M.tm.Holds P ![x] := by
    intro k
    by_contra no
    refine none ⟨k, pra_of_models_open ?_ hp ?_⟩
    · intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact hg
      · exact .qf (le_QF _ _)
    · intro M e he
      have eg := he G List.mem_cons_self
      have et := he (le (B k) t) (by simp)
      have ee : e = ![e 0] := by funext i; fin_cases i; rfl
      by_contra failure
      rw [ee] at eg et failure
      exact no ⟨M, e 0, eg, et, failure⟩
  obtain ⟨M, x, eg, high, fail⟩ := counterexample G P t B join bad
  exact fail (h M x eg high)

theorem threshold (hg : Retained G) (hp : Retained P)
    (h : ∀ (M : PRAModel) (x : M.V), M.tm.Holds G ![x] →
      M.Nonstandard (M.tm.eval t ![x]) → M.tm.Holds P ![x]) :
    ∃ k : ℕ, [G, le (num k) t] ⊢[PRAAx] P := by
  refine uniform G P t num ?_ hg hp (fun M x eg high => h M x eg fun k =>
    (above M x t k).mp (high (k + 1)))
  have mono {i j : ℕ} (hij : i ≤ j) :
      ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num i) (num j) := by
    induction hij with
    | refl => exact le_refl _
    | step _ ih => exact le_trans ih (le_succ_self _)
  exact fun i j => ⟨max i j, .andI (mono (Nat.le_max_left _ _)) (mono (Nat.le_max_right _ _))⟩

#print axioms counterexample
#print axioms uniform
#print axioms threshold

end LeanProofs.IPRA.Foundations.Henkin
