import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelIterationMember
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalSeparatedMultiplier
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrimeKernelSeparation

/-! # Each multiplier belongs to the ideal just before its step

Fix a later multiplier and carry it through all earlier steps.
Strong induction supplies membership of each earlier multiplier
at its own step, so the separation identity applies. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassTable

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.GeneratedModels.TermHull (BoundedTest)
open LeanProofs.IPRA.Foundations.GeneratedModels (mem_imp_iff)
open LeanProofs.IPRA.Foundations.GeneratedModels.TermHull (strong_bounded_induction)
open RationalCosetCode (latticeMem subst_latticeMem)

variable {b : ClassTable} {M : PRAModel} {x : M.V} {N p i j X : PTm 1}

theorem Valid.layer_multiplier (h : b.Valid M x N) (hp : le one p ∈ theory M x) :
    ∀ i, lt i N ∈ theory M x → (b.modulus i ≐ p) ∈ theory M x →
      latticeMem (b.layer p i) b.d (b.left i) ∈ theory M x := by
  let read (r : PTm 2) := inst2 r (var 0) (Syn.shift (var 0 : PTm 1))
  let φ := (read b.m ≐ Syn.shift p) ⟶ latticeMem (read (b.layers p)) (Syn.shift b.d) (read b.T)
  refine strong_bounded_induction (M := M) (x := x)
    (P := fun i => (b.modulus i ≐ p) ∈ theory M x →
      latticeMem (b.layer p i) b.d (b.left i) ∈ theory M x)
    N (BoundedTest.qf (φ := φ) ⟨trivial,trivial⟩) ?_ ?_
  · intro i
    simp only [φ,read,modulus,left,layer,Fm.subst_imp,Fm.subst_eq,subst_latticeMem,
      subst_inst2,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift,mem_imp_iff]
  · intro i hi prior ei
    have it := h.left_integral hi
    refine layer_member h.ord it ?_
    intro j hj ej mem
    have inside := ipra_fact [hj,hi] => lt_of_lt_of_le hj (le_of_lt hi)
    have a := h.layer_full hp (ipra_fact [inside] => le_of_lt inside)
    obtain ⟨U,V,R,W,sep⟩ := h.separate i j hi hj
    have same : separates b.E b.e b.d (b.left i) p (b.left j) p U V R W ∈ theory M x := by
      ipra_derive [ei,ej,sep]
      ipra_rw [ei,ej] at sep using [subst_separates]
      exact sep
    ipra_derive [ord := h.ord,a,hp,ij := h.left_integral inside,mj := prior j hj ej,it,mem,same]
    exact separated_multiplier ord a hp ij mj it mem (separates_symm same)

#print axioms Valid.layer_multiplier

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassTable
