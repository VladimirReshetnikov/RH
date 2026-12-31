import IPRADerivations.Core.Descent
import IPRADerivations.Foundations.GeneratedModels.FirstCoverCode
import IPRADerivations.Foundations.GeneratedModels.FirstCoverPrefix

/-! # An exhaustive list of first covers from a stabilized prefix

The cutoff and the input can both depend on the generator. The length
bound ranges over every named prefix, including terms using the cutoff.
All indices and addresses below belong to the model's arithmetic. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.GeneratedModels.FirstCover

open_ipra
open ModelCompleteness (PRAModel)
open FirstZeroTest (first first_spec first_iff)
open FilteredEnumeration (rank_mono rank_lt_of_kept sel_spec sel_rank)

structure Stable (M : PRAModel) (x : M.V) (R : PTm 3) (b y : PTm 1) : Prop where
  bound : ∀ n, le (length R n y) (length R b y) ∈ theory M x
  laws : ∀ n, Laws M x R n y

variable {M : PRAModel} {x : M.V} {R : PTm 3} {b y i j k : PTm 1}

/-- A retained row beyond the cutoff would force a strict increase. -/
theorem Stable.kept_lt (s : Stable M x R b y)
    (ok : (inst2 (keep R) i y ≐ zero) ∉ theory M x) : lt i b ∈ theory M x := by
  ipra_derive [kept := mem_neg_iff.mpr ok, bound := s.bound (succ i)]
  ipra_cases (lt_or_le i b) as [yes,no] with [kept,bound]
  · exact yes
  · exact le_lt_absurd _ (rank_mono (keep R) no y)
      (lt_of_lt_of_le (rank_lt_of_kept (keep R) kept (le_refl (succ i))) bound)

/-- The dense list contains exactly the globally retained raw addresses. -/
theorem Stable.entry_iff (s : Stable M x R b y) :
    (∃ t, lt t (length R b y) ∈ theory M x ∧ (entry R b y t ≐ i) ∈ theory M x) ↔
      Matches M x R y i i ∧ ∀ j, lt j i ∈ theory M x → ¬ Matches M x R y j i := by
  refine (OrderedSelection.selection_iff (M := M) (x := x) (N := b) (i := i) (y := y)
    (keep R)).trans ?_
  exact ⟨fun h => (keep_iff R i y).mp h.2, fun h =>
    let ok := (keep_iff R i y).mpr h
    ⟨s.kept_lt ok,ok⟩⟩

theorem Stable.self (s : Stable M x R b y) (h : Matches M x R y i j) :
    Matches M x R y i i := by
  refine (s.laws (succ (i+j))).self i j ?_ ?_ h
  · ipra_derive []
    exact Order.lt_succ_of_le (le_add_right _ _)
  · ipra_derive []
    exact Order.lt_succ_of_le (le_add_left _ _)

theorem Stable.trans (s : Stable M x R b y)
    (ij : Matches M x R y i j) (jk : Matches M x R y j k) :
    Matches M x R y i k := by
  refine (s.laws (succ (i+j+k))).trans i j k ?_ ?_ ?_ ij jk
  · ipra_derive []
    exact Order.lt_succ_of_le (le_trans (le_add_right i j) (le_add_right _ _))
  · ipra_derive []
    exact Order.lt_succ_of_le (le_trans (le_add_left j i) (le_add_right _ _))
  · ipra_derive []
    exact Order.lt_succ_of_le (le_add_left _ _)

/-- A witness anywhere guarantees success of the search with the fixed cutoff. -/
theorem Stable.retained (s : Stable M x R b y) (hit : Matches M x R y j i) :
    let k := first R b i y
    lt k b ∈ theory M x ∧ (inst2 (keep R) k y ≐ zero) ∉ theory M x ∧ Matches M x R y k i := by
  intro k
  have hi : lt i (succ (i+j)) ∈ theory M x := by
    ipra_derive []
    exact Order.lt_succ_of_le (le_add_right _ _)
  have hj : lt j (succ (i+j)) ∈ theory M x := by
    ipra_derive []
    exact Order.lt_succ_of_le (le_add_left _ _)
  obtain ⟨_,ok,witness⟩ := (s.laws _).retained hi hj hit
  have hk : lt k b ∈ theory M x := by
    have cases : (lt k b ⋎ le b k) ∈ theory M x := by
      ipra_derive []
      exact lt_or_le _ _
    rcases mem_or_iff.mp cases with yes | no
    · exact yes
    · have low := ipra_fact [h := s.kept_lt ok,no] => lt_of_lt_of_le h no
      have miss := ipra_fact [low] =>
        (first_spec R b i y (first R (succ (i+j)) i y)).andE₂.andE₂.impE low
      exact False.elim (mem_neg_iff.mp miss witness)
  have found : Matches M x R y k i :=
    ipra_fact [hk] => (first_spec R b i y zero).andE₂.andE₁.impE hk
  refine ⟨hk,(keep_iff R k y).mpr ⟨s.self found,?_⟩,found⟩
  intro l hl earlier
  have miss := ipra_fact [hl] => (first_spec R b i y l).andE₂.andE₂.impE hl
  exact mem_neg_iff.mp miss (s.trans (i := l) earlier found)

/-- For every valid raw input use the input itself as the witness.
Neither the input nor the witness needs to lie below the cutoff. -/
theorem Stable.code_spec (s : Stable M x R b y) (hit : Matches M x R y j i) :
    lt (code R b y i) (length R b y) ∈ theory M x ∧
      Matches M x R y (entry R b y (code R b y i)) i := by
  obtain ⟨hk,ok,found⟩ := s.retained hit
  have kept := mem_neg_iff.mpr ok
  constructor
  · ipra_derive [hk,kept]
    exact rank_lt_of_kept (keep R) kept hk
  · unfold Matches at found ⊢
    ipra_derive [hk,kept,found]
    exact (congrInst3 R (sel_rank (keep R) hk kept) (.eqRefl i) (.eqRefl y)).eqTrans found

theorem Stable.covers (s : Stable M x R b y) (hit : Matches M x R y i i) :
    ∃ t, lt t (length R b y) ∈ theory M x ∧ Matches M x R y (entry R b y t) i :=
  ⟨code R b y i,s.code_spec hit⟩

/-- Decoding and then encoding is the identity even for an asymmetric cover. -/
theorem code_entry (hi : lt i (length R b y) ∈ theory M x) :
    (code R b y (entry R b y i) ≐ i) ∈ theory M x := by
  obtain ⟨hb,hit,miss⟩ := entry_spec hi
  have low := (first_iff (T := R) (l := entry R b y i) (y := y)
    (ipra_fact [hb] => le_of_lt hb)).mpr miss
  rcases mem_or_iff.mp (ipra_fact [low] => lt_or_eq_of_le low) with bad | eq
  · have off := ipra_fact [bad] =>
      (first_spec R b (entry R b y i) y (entry R b y i)).andE₂.andE₂.impE bad
    exact False.elim (mem_neg_iff.mp off hit)
  ipra_derive [eq,hi]
  exact (congrAp2 (sumF (BoundedReflection.sgB (keep R))) eq.eqSymm (.eqRefl y)).eqTrans
    (sel_spec (keep R) hi).andE₂.andE₂

/-- Symmetry is needed only on the domain of self-matching addresses. -/
def SymmetricOnSelf (M : PRAModel) (x : M.V) (R : PTm 3) (y : PTm 1) :=
  ∀ i j, Matches M x R y i i → Matches M x R y j j →
    Matches M x R y i j → Matches M x R y j i

theorem Stable.index_iff (s : Stable M x R b y) (symm : SymmetricOnSelf M x R y)
    (hi : Matches M x R y i i) (hj : lt j (length R b y) ∈ theory M x) :
    Matches M x R y (entry R b y j) i ↔ (j ≐ code R b y i) ∈ theory M x := by
  obtain ⟨hk,cover⟩ := s.code_spec hi
  constructor
  · intro hit
    exact entry_unique hj hk (s.trans hit (symm _ _ (s.self cover) hi cover))
      (s.trans cover (symm _ _ (s.self hit) hi hit))
  · intro eq
    unfold Matches at cover ⊢
    ipra_derive [eq,cover]
    have e := FilteredEnumerationCode.sel_congr (keep R) eq (.eqRefl b) (.eqRefl y)
    exact (congrInst3 R e (.eqRefl i) (.eqRefl y)).eqTrans cover

theorem Stable.code_iff (s : Stable M x R b y) (symm : SymmetricOnSelf M x R y)
    (hi : Matches M x R y i i) (hj : Matches M x R y j j) :
    Matches M x R y i j ↔ (code R b y i ≐ code R b y j) ∈ theory M x := by
  obtain ⟨hk,cover⟩ := s.code_spec hi
  refine Iff.trans ?_ (s.index_iff symm hj hk)
  exact ⟨fun hit => s.trans cover hit,fun hit => s.trans (symm _ _ (s.self cover) hi cover) hit⟩

/-- Binary programs for internal sums and lookup. Their second input is the
generator. The same generator supplies both the cutoff and the test parameter. -/
def rowMap (R : PTm 3) (b y : PTm 1) : PTm 2 :=
  entry R (inst1 b (var 1)) (inst1 y (var 1)) (var 0)

def indexMap (R : PTm 3) (b y : PTm 1) : PTm 2 :=
  code R (inst1 b (var 1)) (inst1 y (var 1)) (var 0)

theorem rowMap_at (R : PTm 3) (b y i : PTm 1) :
    inst2 (rowMap R b y) i (var 0) = entry R b y i := by
  change Syn.subst ![i,var 0] (rowMap R b y) = _
  simp only [rowMap,subst_entry,subst_inst1,Syn.subst_var,Matrix.cons_val_zero,
    Matrix.cons_val_one,inst1_var]

theorem indexMap_at (R : PTm 3) (b y i : PTm 1) :
    inst2 (indexMap R b y) i (var 0) = code R b y i := by
  change Syn.subst ![i,var 0] (indexMap R b y) = _
  simp only [indexMap,subst_code,subst_inst1,Syn.subst_var,Matrix.cons_val_zero,
    Matrix.cons_val_one,inst1_var]

theorem Stable.indexMap_spec (s : Stable M x R b y) (hi : Matches M x R y i i) :
    let t := inst2 (indexMap R b y) i (var 0)
    lt t (length R b y) ∈ theory M x ∧ Matches M x R y (inst2 (rowMap R b y) t (var 0)) i := by
  simp only [indexMap_at,rowMap_at]
  exact s.code_spec hi

#print axioms Stable.kept_lt
#print axioms Stable.entry_iff
#print axioms Stable.retained
#print axioms Stable.code_spec
#print axioms Stable.covers
#print axioms code_entry
#print axioms Stable.index_iff
#print axioms Stable.code_iff
#print axioms Stable.indexMap_spec

end LeanProofs.IPRA.Foundations.GeneratedModels.FirstCover
