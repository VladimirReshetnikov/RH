import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalColumnAffineCoordinates
import IPRADerivations.Analysis.FiniteOperations.FiniteDifferences.AffinePowerTable
import IPRADerivations.Analysis.FiniteOperations.FiniteDifferences.SignedLexVariation

/-! # Signed difference tables for integral columns on an affine line

The column program may use different rational encodings at different
points. Equality of the represented columns suffices for reading the
signed coefficients from degree-one tables. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations
open GeneratedModels (theory of_derivation)
open ModelCompleteness (PRAModel)
open AffineDifference (power_differences linear_value)
open RationalAffineDeterminant (column)
open RationalColumnComparison (coord reader entry_reader coord_affine_of_matEq)
open RationalIntegralBlocks (integerRect)
open RationalMatrixAlgebra (matEq)
open RowVariation (coordinateDifferences)

structure IntegralLine (M : PRAModel) (x : M.V) (X : PTm 2) (P Q d N : PTm 1) : Prop where
  origin : integerRect P d one ∈ theory M x
  direction : integerRect Q d one ∈ theory M x
  integral : ∀ i, le i N ∈ theory M x → integerRect (inst2 X i (var 0)) d one ∈ theory M x
  value : ∀ i, le i N ∈ theory M x → matEq (inst2 X i (var 0)) (column P Q d i) d one ∈ theory M x

variable {M : PRAModel} {x : M.V} {X : PTm 2} {P Q d N i j : PTm 1}

theorem IntegralLine.coordinate (line : IntegralLine M x X P Q d N)
    (hi : le i N ∈ theory M x) (hj : lt j d ∈ theory M x) :
    ZT.eq (coord (inst2 X i (var 0)) j) (coord P j + ZT.ofNat i * coord Q j) ∈ theory M x := by
  ipra_derive [ix := line.integral i hi,hp := line.origin,hq := line.direction,
    eq := line.value i hi,hj]
  exact coord_affine_of_matEq ix hp hq eq hj

theorem IntegralLine.coordinates (line : IntegralLine M x X P Q d N) :
    coordinateDifferences M x reader X d one N := by
  intro j hj
  have h : le (one : PTm 1) one ∈ theory M x := of_derivation .nil (le_refl one)
  refine ⟨_,power_differences (coord P j) (coord Q j) N h,?_⟩
  intro i hi
  rw [entry_reader]
  ipra_derive [eq := line.coordinate hi hj]
  exact ZT.eq_trans (linear_value _ _ _ _) (ZT.eq_symm eq)

#print axioms IntegralLine.coordinate
#print axioms IntegralLine.coordinates

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
