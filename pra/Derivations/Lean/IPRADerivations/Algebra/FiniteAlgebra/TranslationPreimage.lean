import IPRADerivations.Algebra.FiniteAlgebra.TranslationTest

/-! # A computable witness for membership in a translate -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra.FiniteAlgebra.TranslationTable

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels
open FirstPreimage
open private hit from IPRADerivations.Foundations.GeneratedModels.FirstPreimage

def preimage (p : TranslationTable) (F : PTm 2) : PTm 3 :=
  FirstPreimage.inverse (p.translate F) p.size

theorem preimage_spec {M : PRAModel} {x : M.V} (p : TranslationTable) (F : PTm 2)
    {a b i : PTm 1} (hi : lt i p.size ∈ theory M x)
    (eq : (p.mul a (read F i) ≐ b) ∈ theory M x) :
    let j := inst3 (p.preimage F) a b (var 0)
    lt j p.size ∈ theory M x ∧ (p.mul a (read F j) ≐ b) ∈ theory M x := by
  rw [← translate_at] at eq
  have hj := (inverse_lt_iff (M := M) (x := x) (p.translate F) p.size a b).mpr ⟨i,hi,eq⟩
  have h := hit (p.translate F) hj
  rw [translate_at] at h
  exact ⟨hj,h⟩

#print axioms preimage_spec

end LeanProofs.IPRA.Algebra.FiniteAlgebra.TranslationTable
