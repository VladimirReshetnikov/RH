import IPRADerivations.Algebra.PolynomialResidueTransfer
import IPRADerivations.Algebra.DividedPowers.OddMapReduction

/-! # Transfer all three Frobenius polynomials to a second reduction

Only a lift of the velocity multiplier is needed. It determines both
coordinates, including the square on the horizontal numerator. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra.DividedPowers.RationalMap

open Polynomial

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
  {a z l : R} {V P D : R[X]} {ν r : ℕ}

theorem transfer_frobenius_shape (ρ : R →+* S) (φ : R →+* T)
    (kernel : ∀ x, ρ x = 0 → z ∣ x) (zero : φ z = 0)
    (num : V.map ρ = C (ρ l ^ 2) * X^ν) (den : P.map ρ = 1)
    (vel : D.map ρ = C (ρ l) * H (C (ρ a)) X ^ r) :
    V.map φ = C (φ l ^ 2) * X^ν ∧ P.map φ = 1 ∧
      D.map φ = C (φ l) * H (C (φ a)) X ^ r := by
  have v : V.map ρ = (C (l^2) * X^ν).map ρ := by simpa using num
  have q : P.map ρ = (1 : R[X]).map ρ := by simpa using den
  have h : D.map ρ = (C l * H (C a) X ^ r).map ρ := by simpa [H] using vel
  refine ⟨?_, ?_, ?_⟩
  · simpa using polynomial_residue_transfer ρ φ kernel zero v
  · simpa using polynomial_residue_transfer ρ φ kernel zero q
  · simpa [H] using polynomial_residue_transfer ρ φ kernel zero h

#print axioms transfer_frobenius_shape

end LeanProofs.IPRA.Algebra.DividedPowers.RationalMap
