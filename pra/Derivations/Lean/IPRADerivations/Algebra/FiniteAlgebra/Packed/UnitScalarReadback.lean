import IPRADerivations.Algebra.FiniteAlgebra.PrimitiveScalarReadback
import IPRADerivations.Algebra.FiniteAlgebra.Monic.ResidueScalar
import IPRADerivations.Algebra.FiniteAlgebra.Packed.ResidueUnitSearch

/-! # Reading rational integrality with a certified table unit

Multiply the cleared comparison on the right by the first basis vector.
The unit test supplies a primitive coordinate in the resulting product.
This works for arbitrary packed tables, including ramified reductions. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7600

namespace LeanProofs.IPRA.Algebra.FiniteAlgebra

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (packed_vectors_eq_of_entries)
open ModularArithmetic (scalarVector)
open Primes (prime)
open RationalDeterminantPrimeIntegral (integral)
open RationalNormalForm (wellFormed)
open RationalPrimeDivisibility (residue)
open RationalSupMetric (denominatorOf)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPackedProducts (productTable)
open HeckeColengthQuotientWitness (vectorAgreementBit vector_agreement_reflect)
open HeckeColengthResidueAlgebra (productVector product_congr)
open HeckeColengthResidueScalar (product_vector_scale_left)
open HeckeColengthResidueUnitSearch (coordinateVector unitBit unit_bit_coordinate_at)
open HeckeColengthSelectedDeterminant (residueWordVector)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p k c y P C W V : PTm n}

/-- A successful bounded comparison against a certified unit suffices.
Only the basis must have positive width. The unit can have arbitrary
coordinates in this basis. -/
theorem integral_of_unit_agreement (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k)
    (hq : Γ ⊢[PRAAx] modulus P ≐ pw p k) (hm : Γ ⊢[PRAAx] le one (width P))
    (hc : Γ ⊢[PRAAx] le one c) (small : Γ ⊢[PRAAx] lt c (modulus P))
    (hy : Γ ⊢[PRAAx] wellFormed y) (hu : Γ ⊢[PRAAx] unitBit P C W ≐ one)
    (agree : Γ ⊢[PRAAx] vectorAgreementBit
      (scalarVector (modulus P) (width P) (c * residue (modulus P) y)
        (residueWordVector (modulus P) (width P) W))
      (scalarVector (modulus P) (width P) (c * denominatorOf y) V) (width P) ≐ one) :
    Γ ⊢[PRAAx] integral p y := by
  let q := modulus P
  let m := width P
  let T := productTable P C
  let U := residueWordVector q m W
  let E := coordinateVector m zero
  have pos := le_trans hc (le_of_lt small)
  have e : Γ ⊢[PRAAx] scalarVector q m (c * residue q y) U ≐
      scalarVector q m (c * denominatorOf y) V :=
    packed_vectors_eq_of_entries m _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩
      ((vector_agreement_reflect _ _ _).iffMp agree)
  have first : Γ ⊢[PRAAx] entry (productVector q T m U E) zero ≐ one :=
    (unit_bit_coordinate_at P C W zero zero hu hm hm).eqTrans (eqb_of_eq (.eqRefl zero))
  have prim : Γ ⊢[PRAAx] neg (dvd p (entry (productVector q T m U E) zero)) :=
    .impI ((Common.not_dvd_one hp.andE₁).wk.impE (dvd_congr first.wk Prf.hyp0))
  exact integral_of_primitive_residue hp hk hq hc small hy (i := zero) hm prim
    ((product_vector_scale_left q T m _ U E pos).eqSymm.eqTrans
      ((product_congr q T m e (.eqRefl E)).eqTrans (product_vector_scale_left q T m _ V E pos)))

#print axioms integral_of_unit_agreement

end LeanProofs.IPRA.Algebra.FiniteAlgebra
