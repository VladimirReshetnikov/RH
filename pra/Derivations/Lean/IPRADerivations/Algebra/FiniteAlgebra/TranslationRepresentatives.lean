import IPRADerivations.Algebra.FiniteAlgebra.TranslationCosets
import IPRADerivations.Algebra.FiniteAlgebra.TranslationTest
import IPRADerivations.Foundations.GeneratedModels.FirstCoverCode

/-! # Canonical coset representatives for the kernel of a map -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1350000

namespace LeanProofs.IPRA.Algebra.FiniteAlgebra.TranslationTable

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels

variable {M : PRAModel} {x : M.V} {p : TranslationTable} {F G U V : PTm 2}
variable {a b i j k r s u v w B c : PTm 1}

def cosetCount (p : TranslationTable) (F G : PTm 2) (B : PTm 1) :=
  FirstCover.length (p.cosetTest F G B) p.size (var 0)

def cosetRows (p : TranslationTable) (F G : PTm 2) (B : PTm 1) : PTm 2 :=
  FirstCover.entry (p.cosetTest F G B) (inst1 p.size (var 1)) (var 1) (var 0)

def cosetLabels (p : TranslationTable) (F G : PTm 2) (B : PTm 1) : PTm 2 :=
  FirstCover.code (p.cosetTest F G B) (inst1 p.size (var 1)) (var 1) (var 0)

theorem row_at (p : TranslationTable) (F G : PTm 2) (B i : PTm 1) :
    read (p.cosetRows F G B) i = FirstCover.entry (p.cosetTest F G B) p.size (var 0) i := by
  change Syn.subst ![i,var 0] (p.cosetRows F G B) = _
  simp only [cosetRows,FirstCover.subst_entry,subst_inst1,Syn.subst_var,Matrix.cons_val_zero,
    Matrix.cons_val_one,inst1_var]

theorem label_at (p : TranslationTable) (F G : PTm 2) (B i : PTm 1) :
    read (p.cosetLabels F G B) i = FirstCover.code (p.cosetTest F G B) p.size (var 0) i := by
  change Syn.subst ![i,var 0] (p.cosetLabels F G B) = _
  simp only [cosetLabels,FirstCover.subst_code,subst_inst1,Syn.subst_var,Matrix.cons_val_zero,
    Matrix.cons_val_one,inst1_var]

theorem coset_row (hi : lt i (p.cosetCount F G B) ∈ theory M x) :
    let a := read (p.cosetRows F G B) i
    lt a p.size ∈ theory M x ∧ (read F a ≐ p.e) ∈ theory M x := by
  obtain ⟨ha,hit,_⟩ := FirstCover.entry_spec hi
  dsimp only
  rw [row_at]
  exact ⟨ha,((matches_iff p F G B _ _).mp hit).1⟩

theorem Subgroup.test_laws (F : PTm 2) (s : Subgroup M x p G B) (l : Group M x p) :
    FirstCover.Laws M x (p.cosetTest F G B) p.size (var 0) := by
  constructor
  · intro i j hi _ hit
    exact (matches_iff p F G B _ _).mpr ⟨((matches_iff p F G B _ _).mp hit).1,s.refl l hi⟩
  · intro i j k hi _ _ a b
    obtain ⟨e,v⟩ := (matches_iff p F G B _ _).mp a
    exact (matches_iff p F G B _ _).mpr
      ⟨e,Related.trans v ((matches_iff p F G B _ _).mp b).2 l s hi⟩

theorem Subgroup.label_spec (s : Subgroup M x p G B) (l : Group M x p)
    (hi : lt i p.size ∈ theory M x) (e : (read F i ≐ p.e) ∈ theory M x) :
    let k := read (p.cosetLabels F G B) i
    lt k (p.cosetCount F G B) ∈ theory M x ∧ Related M x p G B (read (p.cosetRows F G B) k) i := by
  obtain ⟨hk,eq⟩ := (s.test_laws F l).code_spec hi ((matches_iff p F G B _ _).mpr ⟨e,s.refl l hi⟩)
  dsimp only
  rw [label_at,row_at]
  exact ⟨hk,((matches_iff p F G B _ _).mp eq).2⟩

theorem Subgroup.row_unique (s : Subgroup M x p G B) (l : Group M x p)
    (hi : lt i (p.cosetCount F G B) ∈ theory M x) (hj : lt j (p.cosetCount F G B) ∈ theory M x)
    (r : Related M x p G B (read (p.cosetRows F G B) i) (read (p.cosetRows F G B) j)) :
    (i ≐ j) ∈ theory M x := by
  obtain ⟨a,e⟩ := coset_row hi
  have e' := (coset_row hj).2
  have t := r.symm l s a
  rw [row_at] at e e'
  rw [row_at,row_at] at r t
  exact FirstCover.entry_unique hi hj ((matches_iff p F G B _ _).mpr ⟨e,r⟩)
    ((matches_iff p F G B _ _).mpr ⟨e',t⟩)

#print axioms row_at
#print axioms label_at
#print axioms coset_row
#print axioms Subgroup.test_laws
#print axioms Subgroup.label_spec
#print axioms Subgroup.row_unique

end LeanProofs.IPRA.Algebra.FiniteAlgebra.TranslationTable
