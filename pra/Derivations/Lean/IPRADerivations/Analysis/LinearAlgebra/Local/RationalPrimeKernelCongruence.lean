import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelReplacement

/-! # Reading the same kernel at equal moduli

Two addresses may compute the same modulus with different terms.
Transport the membership and cancellation tests at the model point. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open RationalCosetCode (latticeMem subst_latticeMem)
open RationalMatrixAlgebra (identityMat)
open RationalBorderScale (subst_border)

variable {M : PRAModel} {x : M.V} {E d p q T V X : PTm 1}

theorem kernel_at_modulus (eq : (p ≐ q) ∈ theory M x)
    (hit : latticeMem (idealKernel E (identityMat d) d T p) d X ∈ theory M x) :
    latticeMem (idealKernel E (identityMat d) d T q) d X ∈ theory M x := by
  ipra_derive [eq,hit]
  ipra_rw [← eq] using [subst_latticeMem,subst_idealKernel]
  exact hit

theorem KernelLE.change_modulus (inc : KernelLE M x E d p T V) (eq : (p ≐ q) ∈ theory M x) :
    KernelLE M x E d q T V := by
  intro Y iy hit
  have back := ipra_fact [eq] => eq.eqSymm
  exact kernel_at_modulus eq (inc Y iy (kernel_at_modulus back hit))

theorem PrimeKernel.change_modulus (k : PrimeKernel M x E d p T) (eq : (p ≐ q) ∈ theory M x) :
    PrimeKernel M x E d q T := by
  refine ⟨k.integral,?_,?_⟩
  · intro off
    apply k.nonzero
    ipra_derive [eq,off]
    ipra_rw [eq] using [subst_latticeMem,subst_border]
    exact off
  · intro A B ia ib out hit
    have back := ipra_fact [eq] => eq.eqSymm
    exact kernel_at_modulus eq (k.cancel A B ia ib (fun h => out (kernel_at_modulus eq h))
      (kernel_at_modulus back hit))

#print axioms kernel_at_modulus
#print axioms KernelLE.change_modulus
#print axioms PrimeKernel.change_modulus

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
