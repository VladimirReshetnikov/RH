import IPRADerivations.Foundations.GeneratedModels.FirstCoverTotalBounds
import IPRADerivations.Foundations.GeneratedModels.FirstCoverStable
import IPRADerivations.Foundations.GeneratedModels.RankCut

/-! # Simultaneous first covers at a single cutoff

The number of lists is itself an arithmetic term and may be nonstandard.
Maximizing the sum of the counts gives a maximum in each list, even when
the list number and the query both depend on the new cutoff. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.GeneratedModels.FirstCover

open_ipra
open ModelCompleteness (PRAModel)

def JointBound (M : PRAModel) (x : M.V) (R : PTm 3) (N y : PTm 1) :=
  ∃ K : PTm 1, ∀ t, lt t N ∈ theory M x →
    ∀ i, le (length R i (pairT t y)) K ∈ theory M x

def Simultaneous (M : PRAModel) (x : M.V) (R : PTm 3) (N b y : PTm 1) :=
  ∀ t, lt t N ∈ theory M x → Stable M x R b (pairT t y)

private theorem mono (R : PTm 3) (N : PTm 1) {Γ : List (Fm PTm 1)} {i j : PTm 1}
    (y : PTm 1) (h : Γ ⊢[PRAAx] le i j) :
    Γ ⊢[PRAAx] le (inst2 (totalCounter R N) i y) (inst2 (totalCounter R N) j y) := by
  rw [total_counter_at,total_counter_at]
  exact total_mono R _ _ h

theorem simultaneous_iff {ι : Type} [Inhabited ι] (a : PTm 1) (B : ι → PTm 1)
    (join : Henkin.joins B) (R : PTm 3) (N : PTm 1)
    (bounded : ∀ (M : PRAModel) (x : M.V), Generated M x → (∀ k, le (B k) a ∈ theory M x) →
      JointBound M x R N (var 0))
    (laws : ∀ (M : PRAModel) (z : M.V), Generated M z →
      (∀ k, le (inst1 (B k) (fstT (var 0))) (inst1 a (fstT (var 0))) ∈ theory M z) →
      ∀ t, lt t (inst1 N (fstT (var 0))) ∈ theory M z →
      ∀ i, Laws M z R i (pairT t (fstT (var 0))))
    {P : Fm PTm 1} (q : P.QF) :
    (∃ k, [le (B k) a] ⊢[PRAAx] P) ↔
      ∀ (M : PRAModel) (z : M.V), Generated M z →
        (∀ k, le (inst1 (B k) (fstT (var 0))) (inst1 a (fstT (var 0))) ∈ theory M z) →
        Simultaneous M z R (inst1 N (fstT (var 0))) (sndT (var 0)) (fstT (var 0)) →
        P.subst ![fstT (var 0)] ∈ theory M z := by
  constructor
  · rintro ⟨k,h⟩ M z _ high _
    apply of_derivation (ipra_uses [high k])
    have p := h.subst ![(fstT (var 0) : PTm 1)]
    simp only [List.map_cons,List.map_nil,subst_le] at p
    exact p
  intro h
  have cap : ∀ (M : PRAModel) (x : M.V), Generated M x → (∀ k, le (B k) a ∈ theory M x) →
      ∃ K : PTm 1, ∀ i, le (inst2 (totalCounter R N) i (var 0)) K ∈ theory M x := by
    intro M x g hi
    obtain ⟨K,each⟩ := bounded M x g hi
    refine ⟨N*K,fun i => ?_⟩
    rw [total_counter_at,inst1_var]
    exact total_le (fun t ht => each t ht i)
  apply (rank_cut_iff a B join (totalCounter R N) (mono R N) cap q).mpr
  intro M z g hi mx
  simp only [total_counter_at] at mx
  exact h M z g hi fun t ht => ⟨le_of_total_max mx ht,laws M z g hi t ht⟩

#print axioms simultaneous_iff

end LeanProofs.IPRA.Foundations.GeneratedModels.FirstCover
