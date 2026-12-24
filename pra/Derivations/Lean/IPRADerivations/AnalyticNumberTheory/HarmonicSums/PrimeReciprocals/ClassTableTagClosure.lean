import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassOperationClosure
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.ClassTableAddressInduction

/-! # Closure of the finite tag image by induction on active classes

At a fixed input label, test the two tags of the decoded result.
The formula is quantifier-free because the lookup itself computes
the witness. -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1040000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassTable

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)

variable {b : ClassTable} {M : PRAModel} {x : M.V} {B J : PTm 1} {F G W : PTm 2}
  {P Q : PTm 3} {N : PTm 1}
open LeanProofs.IPRA.Foundations.GeneratedModels (mem_and_iff)

def tagImage (b : ClassTable) (F G : PTm 2) : ClassImage :=
  ⟨b.E,b.e,b.d,b.D,F,G⟩

theorem Valid.tag_closure (h : b.Valid M x J) (desc : b.Predecessors M x J)
    (hv : le one b.v ∈ theory M x) (wide : le (pw (classBound b.d b.D) b.d) b.v ∈ theory M x)
    (law : (b.tagImage F G).TagLaws M x P Q)
    (shifts : ∀ t, lt t J ∈ theory M x →
      (b.tagImage F G).Translates M x P Q (b.right t) (b.modulus t)) :
    (b.tagImage F G).Closed M x P Q := by
  intro a j ha hj
  let c := b.tagImage F G
  have ord : orderData c.E c.e c.d c.D ∈ theory M x := h.ord
  let y := Syn.shift (var 0 : PTm 1)
  let w := inst2 c.decoder (inst3 (c.operation P Q) (var 0) (Syn.shift j) y) y
  let u := Syn.shift (c.decode j)
  let φ := (inst2 F w y ≐ inst3 P (var 0) u y) ⋏ (inst2 G w y ≐ inst3 Q (var 0) u y)
  refine h.address_induction desc hv wide (P := fun v => c.Realized M x P Q v j)
    (φ := φ) ⟨trivial,trivial⟩ ?_ (law.start ord hj) ?_ a ha
  · intro v
    simp only [φ,w,u,y,Fm.subst_and,Fm.subst_eq,subst_inst2,subst_inst3,Syn.subst_var,
      Syn.inst_zero,Syn.subst_inst_shift,ClassImage.decoder_at,mem_and_iff]
    rfl
  · intro t v ht hv' prior
    obtain ⟨_,_,_,_,_,pair⟩ := h.pair t ht
    have rev := ipra_fact [o := h.ord,pair] => kernelPair_swap o.andE₁.andE₁ pair
    exact ClassImage.Translates.advance (shifts t ht) ord rev hv' hj prior

#print axioms Valid.tag_closure

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassTable
