import IPRADerivations.Foundations.GeneratedModels.FirstCoverStable
import IPRADerivations.Foundations.GeneratedModels.RankCut

/-! # Reducing a proof obligation to models with an exhaustive first cover

Bound the number of retained entries at the original input. The bound can
depend on the model. The new generator codes both an input and a prefix
that covers every self-matching row, including rows defined using this
prefix. Only the input occurs in the conclusion. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.GeneratedModels.FirstCover

open_ipra
open ModelCompleteness (PRAModel)

private def counter (R : PTm 3) : PTm 2 := length R (var 0) (var 1)

private theorem counter_at (R : PTm 3) (i x : PTm 1) :
    inst2 (counter R) i x = length R i x := by
  change Syn.subst ![i,x] (counter R) = _
  simp only [counter,subst_length,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]

private theorem counter_mono (R : PTm 3) {Γ : List (Fm PTm 1)} {i j : PTm 1}
    (x : PTm 1) (h : Γ ⊢[PRAAx] le i j) :
    Γ ⊢[PRAAx] le (inst2 (counter R) i x) (inst2 (counter R) j x) := by
  rw [counter_at,counter_at]
  exact FilteredEnumeration.rank_mono (keep R) h x

def Capped (M : PRAModel) (x : M.V) (R : PTm 3) (y : PTm 1) :=
  ∃ K : PTm 1, ∀ i : PTm 1, le (length R i y) K ∈ theory M x

theorem stable_iff {ι : Type} [Inhabited ι] (t : PTm 1) (B : ι → PTm 1)
    (join : Henkin.joins B) (R : PTm 3)
    (bounded : ∀ (M : PRAModel) (x : M.V), Generated M x → (∀ k, le (B k) t ∈ theory M x) →
      Capped M x R (var 0))
    (laws : ∀ (M : PRAModel) (z : M.V), Generated M z →
      (∀ k, le (inst1 (B k) (fstT (var 0))) (inst1 t (fstT (var 0))) ∈ theory M z) →
        ∀ n, Laws M z R n (fstT (var 0)))
    {P : Fm PTm 1} (q : P.QF) :
    (∃ k, [le (B k) t] ⊢[PRAAx] P) ↔
      ∀ (M : PRAModel) (z : M.V), Generated M z →
        (∀ k, le (inst1 (B k) (fstT (var 0))) (inst1 t (fstT (var 0))) ∈ theory M z) →
        Stable M z R (sndT (var 0)) (fstT (var 0)) →
        P.subst ![fstT (var 0)] ∈ theory M z := by
  have cap : ∀ (M : PRAModel) (x : M.V), Generated M x → (∀ k, le (B k) t ∈ theory M x) →
      ∃ K : PTm 1, ∀ i, le (inst2 (counter R) i (var 0)) K ∈ theory M x := by
    simpa only [counter_at,Capped] using bounded
  rw [rank_cut_iff t B join (counter R) (counter_mono R) cap q]
  simp only [counter_at]
  exact ⟨fun h M z g hi s => h M z g hi s.bound,
    fun h M z g hi b => h M z g hi ⟨b,laws M z g hi⟩⟩

#print axioms stable_iff

end LeanProofs.IPRA.Foundations.GeneratedModels.FirstCover
