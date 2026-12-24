import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.ScaledSublatticeCongruence
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalFlatLattice

/-! # A common surface estimate for active ideal classes

The zero coset of each representative contributes the whole class
block. The bound on the representative index controls its error. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.GeneratedModels (theory of_derivation)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open RationalGaugeMinimum (balanceBound)
open RationalIntegralBlocks (integer_zero)
open LatticeCount (scaledSublattice surface)

variable {M : PRAModel} {x : M.V} {E e d D t i : PTm 1}

theorem class_surface (ord : orderData E e d D ∈ theory M x) (ht : le one t ∈ theory M x)
    (on : (classBit E e d D i ≐ one) ∈ theory M x) :
    let C := balanceBound d D e
    scaledSublattice M x (orbitCount E e d D C) d t (orbitSurface d D C)
      (cosetSurface d D C (classBound d D) * surface t d)
      (inst2 flatBlock i (flatBlockData E e d D t)) := by
  intro C
  have alg := ipra_fact [ord] => ord.andE₁.andE₁.andE₁
  have basis := ipra_fact [ord] => ord.andE₂.andE₁
  have ie := ipra_fact [ord] => ord.andE₂.andE₂.andE₁
  have hd := ipra_fact [ord] => ord.andE₂.andE₂.andE₂.andE₂
  have a := ipra_fact [ord,on] => (class_entry ord on).andE₂.andE₁
  have cap := ipra_fact [ord,on] => (class_entry ord on).andE₂.andE₂
  refine (orbit_sublattice D C alg basis ie (ipra_fact [a] => a.andE₁)
    (of_derivation .nil (integer_zero d one)) (ipra_fact [a] => a.andE₂.andE₁) hd ht cap).congr ?_
  exact ipra_fact [ord,on] => (flatBlock_active t ord on).eqSymm

#print axioms class_surface

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
