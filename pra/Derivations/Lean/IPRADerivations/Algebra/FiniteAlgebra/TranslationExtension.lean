import IPRADerivations.Algebra.FiniteAlgebra.TranslationShifts

/-! # Enumerating the translates of an image by a bounded list -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra.FiniteAlgebra.TranslationTable

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory mem_and_iff)

variable {M : PRAModel} {x : M.V} {p : TranslationTable} {F J : PTm 2} {n t u i : PTm 1}

def extension (p : TranslationTable) (F J : PTm 2) := p.shifted F J p.size

theorem extension_row (l : Group M x p) (f : Hom M x p F)
    (h : ∀ {t}, lt t n ∈ theory M x → lt (read J t) p.size ∈ theory M x)
    (ht : lt t n ∈ theory M x) (hu : lt u p.size ∈ theory M x) :
    ∃ i, lt i (n * p.size) ∈ theory M x ∧
      (read (p.extension F J) i ≐ p.mul (read J t) (read F u)) ∈ theory M x := by
  refine ⟨t * p.size + u,ipra_fact [ht,hu] => Order.mul_add_lt_mul ht hu,?_⟩
  rw [extension,shifted_at]
  ipra_derive [swap := l.comm (f.into hu) (h ht),hu]
  have pos := Common.pos_of_one_le (le_trans (Common.one_le_succ _) hu)
  have s := div_mod_unique_at pos (congrAdd (mul_comm t p.size) (.eqRefl u)) hu
  exact (congrInst3 p.op (congrInst2 F s.andE₂ (.eqRefl (var 0)))
    (congrInst2 J s.andE₁ (.eqRefl (var 0))) (.eqRefl (var 0))).eqTrans swap

theorem extension_cases (l : Group M x p) (f : Hom M x p F)
    (h : ∀ {t}, lt t n ∈ theory M x → lt (read J t) p.size ∈ theory M x)
    (hi : lt i (n * p.size) ∈ theory M x) :
    ∃ t u, lt t n ∈ theory M x ∧ lt u p.size ∈ theory M x ∧
      (read (p.extension F J) i ≐ p.mul (read J t) (read F u)) ∈ theory M x := by
  obtain ⟨ht,hu⟩ := mem_and_iff.mp
    (ipra_fact [hi] => Foundations.QuotientCoordinates.bounds n p.size i hi)
  refine ⟨quo i p.size,rem i p.size,ht,hu,?_⟩
  rw [extension,shifted_at]
  exact l.comm (f.into hu) (h ht)

#print axioms extension_row
#print axioms extension_cases

end LeanProofs.IPRA.Algebra.FiniteAlgebra.TranslationTable
