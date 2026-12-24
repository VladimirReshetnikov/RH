import IPRADerivations.Algebra.FiniteAlgebra.TranslationShifts
import IPRADerivations.Algebra.FiniteAlgebra.TranslationRepresentatives

/-! # Recover the coset and shift after a translation -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1350000

namespace LeanProofs.IPRA.Algebra.FiniteAlgebra.TranslationTable

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels

variable {M : PRAModel} {x : M.V} {p : TranslationTable} {F G H J : PTm 2}
variable {a b i j k r s u v w B c n : PTm 1}

/-- First determine the subgroup coset, then cancel its representative
and recover the shift modulo the image of F. -/
theorem Shifts.recover (s : Shifts M x p F G H J B n) (l : Group M x p)
    (f : Hom M x p F) (a : Subgroup M x p H B)
    (hi : lt i (p.cosetCount G H B) ∈ theory M x)
    (hj : lt j (p.cosetCount G H B) ∈ theory M x)
    (hr : lt r n ∈ theory M x) (hw : lt w n ∈ theory M x)
    (hu : lt u p.size ∈ theory M x) (hv : lt v p.size ∈ theory M x)
    (eq : let R := p.cosetRows G H B
      (p.mul (p.mul (read R i) (read J r)) (read F u) ≐
        p.mul (p.mul (read R j) (read J w)) (read F v)) ∈ theory M x) :
    (i ≐ j) ∈ theory M x ∧ (r ≐ w) ∈ theory M x := by
  let R := p.cosetRows G H B
  have left := (coset_row hi).1
  have right := (coset_row hj).1
  have h := s.translate_related l a left hr hu
  have z := s.translate_related l a right hw hv
  have ij : (i ≐ j) ∈ theory M x := by
    obtain ⟨k,hk,e⟩ := h
    have h' : Related M x p H B (read R i) (p.mul (p.mul (read R j) (read J w)) (read F v)) :=
      ⟨k,hk,ipra_fact [e,eq] => e.eqTrans eq⟩
    exact a.row_unique l hi hj (h'.trans (z.symm l a right) l a left)
  refine ⟨ij,s.separate hr hw hu hv ?_⟩
  refine l.cancel_left (l.closed (s.into hr) (f.into hu)) (l.closed (s.into hw) (f.into hv))
    right ?_
  ipra_derive [ij,eq,t := l.assoc left (s.into hr) (f.into hu),
    z := l.assoc right (s.into hw) (f.into hv)]
  have e := congrInst2 R ij (.eqRefl (var 0))
  exact (congrInst3 p.op e.eqSymm (.eqRefl _) (.eqRefl (var 0))).eqTrans
    (t.eqSymm.eqTrans (eq.eqTrans z))

#print axioms Shifts.recover

end LeanProofs.IPRA.Algebra.FiniteAlgebra.TranslationTable
