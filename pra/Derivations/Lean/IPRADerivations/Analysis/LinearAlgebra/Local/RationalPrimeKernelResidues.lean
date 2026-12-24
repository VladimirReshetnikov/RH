import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelReplacement

/-! # Changing the representative of a prime multiplication kernel

An equal residue is a multiple by the unit in both directions.
The resulting mutual inclusions transfer cancellation. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations
open GeneratedModels (theory)
open ModelCompleteness (PRAModel)
open RationalIntegralBlocks (integerRect)
open RationalLatticeBox (rectKey)

variable {M : PRAModel} {x : M.V} {E e d D p T Z : PTm 1}

theorem kernelLE_of_residue (ord : orderData E e d D ∈ theory M x)
    (hp : le one p ∈ theory M x) (it : integerRect T d one ∈ theory M x)
    (iz : integerRect Z d one ∈ theory M x)
    (eq : (rectKey Z d one p ≐ rectKey T d one p) ∈ theory M x) :
    KernelLE M x E d p T Z := by
  intro X ix mx
  ipra_derive [ord,hp,it,iz,eq,ix,mx]
  exact kernel_congr_multiple ord (order_ideal ord) it hp ix mx iz ord.andE₂.andE₂.andE₁
    (eq.eqTrans (unit_multiple_key ord hp it))

theorem PrimeKernel.of_residue (k : PrimeKernel M x E d p T) (ord : orderData E e d D ∈ theory M x)
    (hp : le one p ∈ theory M x) (iz : integerRect Z d one ∈ theory M x)
    (eq : (rectKey Z d one p ≐ rectKey T d one p) ∈ theory M x) :
    PrimeKernel M x E d p Z := by
  have it := k.integral
  refine ⟨iz,?_,?_⟩
  · intro hit
    apply k.nonzero
    ipra_derive [ord,hp,it,iz,eq,hit]
    exact residue_equal ord.andE₂.andE₂.andE₂.andE₂ hp iz it eq.eqSymm hit
  · intro X Y ix iy out hit
    have f := kernelLE_of_residue ord hp it iz eq
    have g := kernelLE_of_residue ord hp iz it (ipra_fact [eq] => eq.eqSymm)
    have prod := ipra_fact [ord,ix,iy] => integer_product ord.andE₂.andE₁ ix iy
    exact f Y iy (k.cancel X Y ix iy (fun mx => out (f X ix mx)) (g _ prod hit))

#print axioms kernelLE_of_residue
#print axioms PrimeKernel.of_residue

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
