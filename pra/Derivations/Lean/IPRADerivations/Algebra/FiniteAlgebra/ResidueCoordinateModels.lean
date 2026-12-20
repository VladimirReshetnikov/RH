import IPRADerivations.Algebra.FiniteAlgebra.ResidueProducts
import IPRADerivations.Foundations.GeneratedModels.TermInduction

/-! A residue vector vanishes at a model point exactly when its entries
vanish at every index named by a term below the dimension. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra.FiniteAlgebra

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalJetResidueProducts (zeroCoordinates)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.GeneratedModels.TermHull (bounded_iff)

variable {M : PRAModel} {x : M.V}

theorem zero_iff (X D : PTm 1) :
    zeroCoordinates X D ∈ theory M x ↔
      ∀ l : PTm 1, lt l D ∈ theory M x → (entry X l ≐ zero) ∈ theory M x := by
  simpa only [zeroCoordinates,Fm.subst_eq,subst_entry,PTm.subst_zero,
    Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero] using
    bounded_iff M x (entry (Syn.shift X) (var 0) ≐ zero) trivial D

theorem exists_nonzero_coordinate {X D : PTm 1} (nz : zeroCoordinates X D ∉ theory M x) :
    ∃ l : PTm 1, lt l D ∈ theory M x ∧ (entry X l ≐ zero) ∉ theory M x := by
  by_contra! gone
  exact nz ((zero_iff X D).mpr gone)

#print axioms zero_iff
#print axioms exists_nonzero_coordinate

end LeanProofs.IPRA.Algebra.FiniteAlgebra
