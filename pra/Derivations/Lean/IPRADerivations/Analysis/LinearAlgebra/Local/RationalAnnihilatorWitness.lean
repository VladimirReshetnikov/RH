import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCoordinateAnnihilator
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIdealRows
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalModularNullVector

/-! # A nonzero annihilator of an ideal member modulo a prime

The prime must divide the relative size. A divisor of the ambient norm
alone may disappear upon passing to coordinates in A. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalBorderScale (border)
open RationalCosetCode (latticeMem modular_null_vector)
open RationalIntegralBlocks (integerRect)

variable {M : PRAModel} {x : M.V} {E e d D A X p : PTm 1}

theorem annihilator_witness (ord : orderData E e d D ∈ theory M x)
    (a : fullIdeal E A d ∈ theory M x) (ix : integerRect X d one ∈ theory M x)
    (mx : latticeMem A d X ∈ theory M x) (hp : prime p ∈ theory M x)
    (div : dvd p (relativeSize E A d X) ∈ theory M x) :
    ∃ Z, integerRect Z d one ∈ theory M x ∧ latticeMem (border p d) d Z ∉ theory M x ∧
      latticeMem (idealKernel E A d Z p) d X ∈ theory M x := by
  have hd := ipra_fact [ord] => ord.andE₂.andE₂.andE₂.andE₂
  have ib := ipra_fact [ord,a,ix,mx] => (fullIdeal_factor ord a ix mx).andE₁
  have db := ipra_fact [ord,a,ix,mx,div] => dvd_congr (ideal_relative_size ord a ix mx) div
  obtain ⟨Z,Y,iz,iy,ne,eq⟩ := modular_null_vector hd hp ib db
  refine ⟨Z,iz,ne,?_⟩
  ipra_derive [ord,a,ix,mx,hp,iz,iy,eq]
  exact coordinate_annihilator ord a ix mx (le_of_lt hp.andE₁) iz iy eq

#print axioms annihilator_witness

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
