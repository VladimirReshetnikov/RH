import IPRADerivations.Algebra.DividedPowers.OddMapInput

/-! # Horizontal coordinates before adjoining a square root

The pullback and tangent both depend only on the square of the speed.
Store that square over the ground ring and choose a square root only
after mapping to the ring in which the motion will be evaluated. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra.DividedPowers.RationalMap

open Polynomial

variable {R S : Type*} [CommRing R] [CommRing S] {a t z : R} {V P : R[X]} {d : ℕ}

structure TangentCoordinate (a t : R) (V P : R[X]) (d : ℕ) : Prop where
  p0 : P.coeff 0 = 1
  v0 : V.coeff 0 = 0
  tangent : V.coeff 1 = t
  cop : IsCoprime P V
  den : P.natDegree ≤ d
  num : V.natDegree ≤ 2*d+1
  unit : IsUnit (V.coeff (2*d+1))
  pullback : H (C a) X * jacobian V P ^ 2 = C t * oddCubic (C a) V P

theorem OddCoordinate.horizontal (h : OddCoordinate a z V P d) :
    TangentCoordinate a (z^2) V P d :=
  ⟨h.p0, h.v0, h.tangent, h.cop, h.den, h.num, h.unit, by rw [map_pow, h.pullback]⟩

theorem TangentCoordinate.map (h : TangentCoordinate a t V P d) (φ : R →+* S) :
    TangentCoordinate (φ a) (φ t) (V.map φ) (P.map φ) d := by
  refine ⟨?_, ?_, ?_, h.cop.map (mapRingHom φ), natDegree_map_le.trans h.den,
    natDegree_map_le.trans h.num, ?_, ?_⟩
  · rw [coeff_map, h.p0, map_one]
  · rw [coeff_map, h.v0, map_zero]
  · rw [coeff_map, h.tangent]
  · rw [coeff_map]
    exact h.unit.map φ
  · simpa [H, oddCubic, jacobian] using congrArg (Polynomial.map φ) h.pullback

theorem TangentCoordinate.with_speed (h : TangentCoordinate a t V P d) (square : z^2 = t) :
    OddCoordinate a z V P d :=
  ⟨h.p0, h.v0, h.tangent.trans square.symm, h.cop, h.den, h.num, h.unit,
    by rw [← map_pow, square, h.pullback]⟩

#print axioms OddCoordinate.horizontal
#print axioms TangentCoordinate.map
#print axioms TangentCoordinate.with_speed

end LeanProofs.IPRA.Algebra.DividedPowers.RationalMap
