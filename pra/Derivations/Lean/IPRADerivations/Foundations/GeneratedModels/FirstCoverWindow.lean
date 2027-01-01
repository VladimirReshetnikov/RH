import IPRADerivations.Foundations.GeneratedModels.FirstCoverAgreement
import IPRADerivations.Foundations.GeneratedModels.FirstCoverFamily

/-! # Simultaneous first covers through a prescribed query bound

The query bound may depend on the cutoff itself. Iterate the query on
positive cutoffs until the total number of representatives stops growing.
At that step every list contains representatives for all active targets
below the query bound. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Foundations.GeneratedModels.FirstCover

open_ipra
open ModelCompleteness (PRAModel)
open OrderedSelection (selection_iff)

def Window (M : PRAModel) (x : M.V) (R : PTm 3) (N b y w : PTm 1) :=
  ∀ t, lt t N ∈ theory M x →
    le (length R w (pairT t y)) (length R b (pairT t y)) ∈ theory M x

private def positiveCounter (R : PTm 3) (N : PTm 1) : PTm 2 :=
  total R (inst1 N (var 1)) (succ (var 0)) (var 1)

private def nextQuery (f : PTm 2) : PTm 2 :=
  var 0 + inst2 f (succ (var 0)) (var 1)

variable {n : ℕ}

private theorem positiveCounter_at (R : PTm 3) (N : PTm 1) (i y : PTm n) :
    inst2 (positiveCounter R N) i y = total R (inst1 N y) (succ i) y := by
  simp only [inst2,positiveCounter,subst_total,subst_inst1,PTm.subst_succ,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]

private theorem nextQuery_at (f : PTm 2) (i y : PTm n) :
    inst2 (nextQuery f) i y = i + inst2 f (succ i) y := by
  change Syn.subst ![i,y] (nextQuery f) = _
  simp only [nextQuery,PTm.subst_add,subst_inst2,PTm.subst_succ,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]

/-- K bounds the number of representatives per list. -/
def windowCutoff (R : PTm 3) (N : PTm 1) (f : PTm 2) (K y : PTm n) :=
  succ (RankWindow.chosen (positiveCounter R N) (nextQuery f) (inst1 N y*K) y)

ipra_subst windowCutoff [RankWindow.subst_chosen,subst_inst1]

variable {M : PRAModel} {x : M.V} {R : PTm 3} {N K b y w u t i j : PTm 1}
  {active : PTm 1 → PTm 1 → Prop}

theorem Window.bound (h : Window M x R N b y w) (ht : lt t N ∈ theory M x)
    (hu : le u w ∈ theory M x) :
    le (length R u (pairT t y)) (length R b (pairT t y)) ∈ theory M x :=
  ipra_fact [low := length_mono R (pairT t y) hu, high := h t ht] => le_trans low high

theorem window_of_total_bound (hb : le b u ∈ theory M x) (hw : le w u ∈ theory M x)
    (bound : le (total R N u y) (total R N b y) ∈ theory M x) :
    Window M x R N b y w := by
  intro t ht
  ipra_derive [hb,hw,ht,bound]
  ipra_rcases (lt_or_le (length R b (pairT t y)) (length R w (pairT t y))) as rise | ok
    with [hb,hw,ht,bound]
  · exact le_lt_absurd _ bound (total_lt ht hb (lt_of_lt_of_le rise
      (FilteredEnumeration.rank_mono (keep R) hw (pairT t y))))
  · exact ok

theorem window_of_length_bound (R : PTm 3) (N : PTm 1) (f : PTm 2) (K y : PTm 1)
    (bound : ∀ t, lt t (inst1 N y) ∈ theory M x →
      ∀ j, le (length R j (pairT t y)) K ∈ theory M x) :
    let b := windowCutoff R N f K y
    le one b ∈ theory M x ∧ Window M x R (inst1 N y) b y (inst2 f b y) := by
  let c := positiveCounter R N
  let q := nextQuery f
  let J := inst1 N y*K
  let i := RankWindow.address q (succ J) y
  have cap : le (inst2 c i y) J ∈ theory M x := by
    rw [positiveCounter_at]
    exact total_le (fun t ht => bound t ht _)
  have stop := ipra_fact [cap] => RankWindow.nonrise c q cap
  dsimp only [c,q] at stop
  rw [positiveCounter_at,positiveCounter_at,nextQuery_at] at stop
  refine ⟨of_derivation .nil (Common.one_le_succ _),window_of_total_bound ?_ ?_ stop⟩
  · exact of_derivation .nil (Common.succ_le_succ (le_add_right _ _))
  · exact of_derivation .nil (le_trans (le_add_left _ _) (le_succ_self _))

theorem JointBound.window (h : JointBound M x R (inst1 N y) y) (f : PTm 2) :
    ∃ b, le one b ∈ theory M x ∧ Window M x R (inst1 N y) b y (inst2 f b y) := by
  obtain ⟨C,bound⟩ := h
  exact ⟨_,window_of_length_bound R N f C y bound⟩

theorem LabeledFamily.window (h : LabeledFamily M x R (inst1 N y) y K active) (f : PTm 2) :
    ∃ b, le one b ∈ theory M x ∧ Window M x R (inst1 N y) b y (inst2 f b y) :=
  h.joint.window f

/-- A representative in the longer search is already in the shorter
list, even when the target itself is outside the shorter prefix. -/
theorem Labels.lookup_of_length_le {A : PTm 1 → Prop} (h : ∀ s, Labels M x R s y K A)
    (bound : le (length R w y) (length R b y) ∈ theory M x)
    (hi : A i) (low : lt i w ∈ theory M x) :
    lt (code R b y i) (length R b y) ∈ theory M x ∧
      Matches M x R y (entry R b y (code R b y i)) i := by
  obtain ⟨k,hk,matchK⟩ := (h w).laws.covers low low (((h w).self_iff low).mpr hi)
  have early := (entry_lt_iff hk).mpr (ipra_fact [hk,bound] => lt_of_lt_of_le hk bound)
  have kept := (keep_iff R _ _).mpr (entry_spec hk).2
  obtain ⟨l,hl,eq⟩ := (selection_iff (keep R)).mpr ⟨early,kept⟩
  have hit : Matches M x R y (entry R b y l) i :=
    matchK.of_eq eq (of_derivation .nil (.eqRefl _))
  have pos := ipra_fact [a := Labels.code_congr h hit b, c := code_entry hl] => a.eqSymm.eqTrans c
  refine ⟨ipra_fact [hl,pos] => lt_congr pos.eqSymm (.eqRefl _) hl,?_⟩
  exact hit.of_eq (ipra_fact [pos] => FilteredEnumerationCode.sel_congr (keep R) pos
    (.eqRefl b) (.eqRefl y)) (of_derivation .nil (.eqRefl _))

theorem LabeledFamily.lookup_window (h : LabeledFamily M x R N y K active)
    (win : Window M x R N b y w) (ht : lt t N ∈ theory M x) (hi : active t i)
    (low : lt i w ∈ theory M x) :
    let z := pairT t y
    let k := code R b z i
    lt k (length R b z) ∈ theory M x ∧ Matches M x R z (entry R b z k) i :=
  Labels.lookup_of_length_le (h t ht) (win t ht) hi low

theorem LabeledFamily.code_iff_of_lookups (h : LabeledFamily M x R N y K active)
    (ht : lt t N ∈ theory M x) (hi : active t i)
    (left : let z := pairT t y
            let k := code R b z i
            lt k (length R b z) ∈ theory M x ∧ Matches M x R z (entry R b z k) i)
    (right : let z := pairT t y
             Matches M x R z (entry R b z (code R b z j)) j) :
    Matches M x R (pairT t y) i j ↔
      (code R b (pairT t y) i ≐ code R b (pairT t y) j) ∈ theory M x := by
  refine ⟨fun hit => Labels.code_congr (h t ht) hit b,fun eq => ?_⟩
  obtain ⟨hk,left⟩ := left
  have rev := Labels.symmetricOnSelf (h t ht) _ _ (entry_spec hk).2.1 ((h.self_iff ht).mpr hi) left
  refine (Labels.matches_iff (h t ht) right i).mp ?_
  exact rev.of_eq (of_derivation .nil (.eqRefl _)) (ipra_fact [eq] =>
    FilteredEnumerationCode.sel_congr (keep R) eq.eqSymm (.eqRefl b) (.eqRefl (pairT t y)))

theorem LabeledFamily.code_iff_window (h : LabeledFamily M x R N y K active)
    (win : Window M x R N b y w) (ht : lt t N ∈ theory M x)
    (hi : active t i) (hj : active t j)
    (lowI : lt i w ∈ theory M x) (lowJ : lt j w ∈ theory M x) :
    Matches M x R (pairT t y) i j ↔
      (code R b (pairT t y) i ≐ code R b (pairT t y) j) ∈ theory M x :=
  h.code_iff_of_lookups ht hi (h.lookup_window win ht hi lowI) (h.lookup_window win ht hj lowJ).2

#print axioms positiveCounter_at
#print axioms nextQuery_at
#print axioms subst_windowCutoff
#print axioms Window.bound
#print axioms window_of_total_bound
#print axioms window_of_length_bound
#print axioms JointBound.window
#print axioms LabeledFamily.window
#print axioms Labels.lookup_of_length_le
#print axioms LabeledFamily.lookup_window
#print axioms LabeledFamily.code_iff_of_lookups
#print axioms LabeledFamily.code_iff_window

end LeanProofs.IPRA.Foundations.GeneratedModels.FirstCover
