import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelDegreeTest

/-! # Reflecting the bounded test for a prime multiplication kernel

Check that the given residue is nonzero, then compare its index
with that of every nonzero multiple in the residue box. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.BooleanBits (Bit)
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm bit bit_subst bit_cases bounded_reflection)
open RationalMatrixAlgebra (identityMat subst_identityMat)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def degreeRow (E d p T j : PTm n) :=
  neg (residueFlag (residueCandidate E d p T j) d p ≐ zero) ⟶
    le (kernelDegree E (identityMat d) d T p)
      (kernelDegree E (identityMat d) d (residueCandidate E d p T j) p)

ipra_subst degreeRow [subst_residueFlag,subst_residueCandidate,subst_kernelDegree,subst_identityMat]

def kernelStable (E d p T : PTm n) :=
  neg (residueFlag T d p ≐ zero) ⋏ Fm.all (lt (var 0) (Syn.shift (pw (pw p one) d)) ⟶
    degreeRow (Syn.shift E) (Syn.shift d) (Syn.shift p) (Syn.shift T) (var 0))

ipra_subst kernelStable [subst_residueFlag,subst_degreeRow,pw,subst_ap2]

ipra_bounded kernelStable (E d p T) as stableKernelSyntax stableKernel_formula

private def stability : BFm 4 := stableKernelSyntax (var 0) (var 1) (var 2) (var 3)

def kernelPrimeBit (E d p T : PTm n) := bit stability ![E,d,p,T]

ipra_subst kernelPrimeBit [bit_subst]

theorem kernelPrimeBit_cases (E d p T : PTm n) : Γ ⊢[PRAAx] Bit (kernelPrimeBit E d p T) :=
  bit_cases stability _

theorem kernelPrimeBit_spec (E d p T : PTm n) :
    Γ ⊢[PRAAx] Fm.iff (kernelPrimeBit E d p T ≐ one) (kernelStable E d p T) := by
  have h := bounded_reflection (Γ := Γ) stability ![E,d,p,T]
  rw [stability,stableKernel_formula,subst_kernelStable] at h
  exact h

#print axioms subst_degreeRow
#print axioms subst_kernelStable
#print axioms stableKernel_formula
#print axioms subst_kernelPrimeBit
#print axioms kernelPrimeBit_cases
#print axioms kernelPrimeBit_spec

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
