import IPRADerivations.Algebra.FiniteAlgebra.TranslationCosets
import IPRADerivations.Foundations.QuotientCoordinates

/-! # A family of shifts separated modulo the image of a map -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra.FiniteAlgebra.TranslationTable

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)

def shifted (p : TranslationTable) (U J : PTm 2) (h : PTm 1) : PTm 2 :=
  let width : PTm 2 := inst1 h (var 1)
  inst3 p.op (inst2 U (rem (var 0) width) (var 1)) (inst2 J (quo (var 0) width) (var 1)) (var 1)

theorem shifted_at (p : TranslationTable) (U J : PTm 2) (h k : PTm 1) :
    read (p.shifted U J h) k = p.mul (read U (rem k h)) (read J (quo k h)) := by
  change Syn.subst ![k,var 0] (p.shifted U J h) = _
  simp only [shifted,mul,read,subst_inst3,subst_inst2,rem,quo,subst_ap2,subst_inst1,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,inst1_var]

structure Shifts (M : PRAModel) (x : M.V) (p : TranslationTable)
    (F G H J : PTm 2) (B n : PTm 1) : Prop where
  into : ∀ {t}, lt t n ∈ theory M x → lt (read J t) p.size ∈ theory M x
  fixed : ∀ {t}, lt t n ∈ theory M x → (read G (read J t) ≐ p.e) ∈ theory M x
  member : ∀ {t}, lt t n ∈ theory M x → ∃ i, lt i B ∈ theory M x ∧
    (read H i ≐ read J t) ∈ theory M x
  contains : ∀ {u}, lt u p.size ∈ theory M x → ∃ i, lt i B ∈ theory M x ∧
    (read H i ≐ read F u) ∈ theory M x
  separate : ∀ {t t' u v}, lt t n ∈ theory M x → lt t' n ∈ theory M x →
    lt u p.size ∈ theory M x → lt v p.size ∈ theory M x →
    (p.mul (read J t) (read F u) ≐ p.mul (read J t') (read F v)) ∈ theory M x →
    (t ≐ t') ∈ theory M x

variable {M : PRAModel} {x : M.V} {p : TranslationTable} {F G H J : PTm 2} {B n : PTm 1}

theorem Shifts.translate_related (s : Shifts M x p F G H J B n)
    (l : Group M x p) (a : Subgroup M x p H B) {r t u : PTm 1}
    (hr : lt r p.size ∈ theory M x) (ht : lt t n ∈ theory M x) (hu : lt u p.size ∈ theory M x) :
    Related M x p H B r (p.mul (p.mul r (read J t)) (read F u)) := by
  obtain ⟨i,hi,ei⟩ := s.member ht
  obtain ⟨j,hj,ej⟩ := s.contains hu
  refine Related.trans (b := p.mul r (read J t)) ⟨i,hi,?_⟩ ⟨j,hj,?_⟩ l a hr
  · exact ipra_fact [ei] => congrInst3 p.op (.eqRefl r) ei (.eqRefl (var 0))
  · exact ipra_fact [ej] => congrInst3 p.op (.eqRefl (p.mul r (read J t))) ej (.eqRefl (var 0))

#print axioms shifted_at
#print axioms Shifts.translate_related

end LeanProofs.IPRA.Algebra.FiniteAlgebra.TranslationTable
