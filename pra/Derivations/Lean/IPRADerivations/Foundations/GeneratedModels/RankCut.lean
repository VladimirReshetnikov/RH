import IPRADerivations.Foundations.GeneratedModels.UniformBound
import IPRADerivations.Foundations.RankWindow
import IPRADerivations.Core.CommonLemmas
import IPRADerivations.Core.RewriteTactics

/-! # Assuming that a bounded monotone count attains its maximum

For the purpose of proving a quantifier-free consequence at a directed
family of thresholds, one can work at generated points z coding the
original input and a cutoff b. All queries in this second model have
count at most the count at b, even queries that use b. Compactness
leaves one query to answer at the original input. A finite sequence
of queries then gives the required nonrise. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.Foundations.GeneratedModels

open_ipra
open ModelCompleteness (PRAModel)
open LeanProofs.IPRA.ClockedDescent (Pat subst_Pat Pat_QF Pat_congr inst1_congr)

namespace RankCut

variable {ι : Type} {Γ : List (Fm PTm 1)}

private def defect (a t : PTm 1) (c : PTm 2) (f : PTm 1) : PTm 1 :=
  let x := fstT (var 0)
  let b := sndT (var 0)
  monus (inst1 a x) (inst1 t x) + monus (inst2 c f x) (inst2 c b x)

private theorem defect_at (a t : PTm 1) (c : PTm 2) (f z : PTm 1) :
    inst1 (defect a t c f) z =
      monus (inst1 a (fstT z)) (inst1 t (fstT z)) +
        monus (inst2 c (inst1 f z) (fstT z)) (inst2 c (sndT z) (fstT z)) := by
  change Syn.subst ![z] (defect a t c f) = _
  simp only [defect,PTm.subst_add,PTm.subst_monus,subst_inst1,subst_inst2,
    subst_fstT,subst_sndT,Syn.subst_var,Matrix.cons_val_zero]
  rfl

private theorem split {a t f : PTm 1} {c : PTm 2}
    (h : Γ ⊢[PRAAx] le (defect a t c f) zero) :
    let x := fstT (var 0 : PTm 1)
    Γ ⊢[PRAAx] le (inst1 a x) (inst1 t x) ⋏ le (inst2 c f x) (inst2 c (sndT (var 0)) x) := by
  have e := le_antisymm h (zero_le _)
  unfold defect at e
  exact .andI (add_eq_zero_left e) (add_eq_zero_right e)

private theorem sub_mono {a b : PTm 1} (t : PTm 1) (h : Γ ⊢[PRAAx] le a b) :
    Γ ⊢[PRAAx] le (monus a t) (monus b t) :=
  Order.monus_le_of_le_add (le_trans h (Common.le_add_monus b t))

private def restrictions (t : PTm 1) (B : ι → PTm 1) (c : PTm 2) (p : ι × PTm 1) :=
  defect (B p.1) t c p.2

private theorem directed (t : PTm 1) (B : ι → PTm 1) (join : Henkin.joins B) (c : PTm 2)
    (mono : ∀ {Γ : List (Fm PTm 1)} {i j : PTm 1} (x : PTm 1),
      (Γ ⊢[PRAAx] le i j) → (Γ ⊢[PRAAx] le (inst2 c i x) (inst2 c j x))) :
    Henkin.joins (restrictions t B c) := by
  rintro ⟨i,f⟩ ⟨j,g⟩
  obtain ⟨k,h⟩ := join i j
  have e := inst (Γ := []) h ![(fstT (var 0) : PTm 1)]
  rw [Fm.subst_and,subst_le,subst_le] at e
  refine ⟨(k,f+g),.andI ?_ ?_⟩
  · exact Common.add_le_add (sub_mono _ e.andE₁) (sub_mono _ (mono _ (le_add_right f g)))
  · exact Common.add_le_add (sub_mono _ e.andE₂) (sub_mono _ (mono _ (le_add_left g f)))

private def query (f : PTm 1) : PTm 2 := inst1 f (pairT (var 1) (var 0))

private theorem query_at (f b x : PTm 1) :
    inst2 (query f) b x = inst1 f (pairT x b) := by
  change Syn.subst ![b,x] (query f) = _
  simp only [query,subst_inst1,subst_pairT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]

private theorem at_pair {a t f : PTm 1} {c : PTm 2} {b : PTm 1}
    (high : Γ ⊢[PRAAx] le a t)
    (flat : Γ ⊢[PRAAx] le (inst2 c (inst2 (query f) b (var 0)) (var 0)) (inst2 c b (var 0))) :
    Γ ⊢[PRAAx] le (inst1 (defect a t c f) (pairT (var 0) b)) zero := by
  rw [query_at] at flat
  rw [defect_at]
  have left := fst_pair (Γ := Γ) (var 0) b
  have e := congrMonus (inst1_congr a left) (inst1_congr t left)
  rw [inst1_var,inst1_var] at e
  have d := congrMonus (congrInst2 c (.eqRefl (inst1 f (pairT (var 0) b))) left)
    (congrInst2 c (snd_pair (var 0) b) left)
  exact Common.le_of_eq_zero ((congrAdd (e.eqTrans high) (d.eqTrans flat)).eqTrans (zero_add zero))

private theorem discharge {a t f K : PTm 1} {c : PTm 2} {P : Fm PTm 1}
    (h : [le (defect a t c f) zero] ⊢[PRAAx] Pat P (fstT (var 0)))
    (high : Γ ⊢[PRAAx] le a t)
    (cap : Γ ⊢[PRAAx] le (inst2 c (RankWindow.address (query f) (succ K) (var 0)) (var 0)) K) :
    Γ ⊢[PRAAx] P := by
  let b := RankWindow.chosen c (query f) K (var 0 : PTm 1)
  have ok := at_pair (f := f) (c := c) (b := b) high (RankWindow.nonrise c (query f) cap)
  have e := inst (Γ := Γ) h.impI ![pairT (var 0) b]
  simp only [Fm.subst_imp,subst_le,PTm.subst_zero,subst_Pat,subst_fstT,
    Syn.subst_var,Matrix.cons_val_zero] at e
  have done := Pat_congr (P := P) (fst_pair (var 0) b) (e.impE ok)
  have id : (![var 0] : Fin 1 → PTm 1) = Syn.var := by funext i; fin_cases i; rfl
  rwa [Pat,id,Fm.subst_id] at done

end RankCut

open RankCut

/-- The first component of z is the original input. Only z needs to
generate the model. The second component bounds the position of a
maximum of c for this input. -/
theorem rank_cut_iff {ι : Type} [Inhabited ι] (t : PTm 1) (B : ι → PTm 1)
    (join : Henkin.joins B) (c : PTm 2)
    (mono : ∀ {Γ : List (Fm PTm 1)} {i j : PTm 1} (x : PTm 1),
      (Γ ⊢[PRAAx] le i j) → (Γ ⊢[PRAAx] le (inst2 c i x) (inst2 c j x)))
    (bounded : ∀ (M : PRAModel) (x : M.V), Generated M x → (∀ k, le (B k) t ∈ theory M x) →
      ∃ K : PTm 1, ∀ i : PTm 1, le (inst2 c i (var 0)) K ∈ theory M x)
    {P : Fm PTm 1} (q : P.QF) :
    (∃ k, [le (B k) t] ⊢[PRAAx] P) ↔
      ∀ (M : PRAModel) (z : M.V), Generated M z →
        (∀ k, le (inst1 (B k) (fstT (var 0))) (inst1 t (fstT (var 0))) ∈ theory M z) →
        (∀ n : PTm 1, le (inst2 c n (fstT (var 0)))
          (inst2 c (sndT (var 0)) (fstT (var 0))) ∈ theory M z) →
        P.subst ![fstT (var 0)] ∈ theory M z := by
  constructor
  · rintro ⟨k,h⟩ M z _ high _
    apply of_derivation (ipra_uses [high k])
    have p := h.subst ![(fstT (var 0) : PTm 1)]
    simp only [List.map_cons,List.map_nil,subst_le] at p
    exact p
  intro h
  let : Inhabited (PTm 1) := ⟨zero⟩
  have compact := (uniform_bound_iff zero (restrictions t B c) (directed t B join c mono)
    (Pat_QF q (fstT (var 0) : PTm 1))).mpr
  have oneTest : ∃ p, [le (restrictions t B c p) zero] ⊢[PRAAx] Pat P (fstT (var 0)) := by
    apply compact
    intro M z gen all
    refine h M z gen (fun k => ?_) (fun n => ?_)
    · ipra_derive [v := all (k,zero)]
      exact (RankCut.split (a := B k) (t := t) (c := c) (f := zero) v).andE₁
    · ipra_derive [v := all (default,n)]
      exact (RankCut.split (a := B default) (t := t) (c := c) (f := n) v).andE₂
  obtain ⟨⟨k,f⟩,proof⟩ := oneTest
  apply (uniform_bound_iff t B join q).mpr
  intro M x gen high
  obtain ⟨K,cap⟩ := bounded M x gen high
  ipra_derive [ha := high k, hc := cap (RankWindow.address (query f) (succ K) (var 0))]
  exact discharge (a := B k) (t := t) (f := f) (c := c) (K := K) proof ha hc

#print axioms rank_cut_iff

end LeanProofs.IPRA.Foundations.GeneratedModels
