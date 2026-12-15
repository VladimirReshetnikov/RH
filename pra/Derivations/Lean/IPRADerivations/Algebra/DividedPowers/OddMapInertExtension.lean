import IPRADerivations.Algebra.DividedPowers.OddMapInertVelocity
import IPRADerivations.Algebra.DividedPowers.OddMapInert
import IPRADerivations.Algebra.DividedPowers.OddMapBaseChange
import IPRADerivations.Algebra.DividedPowers.OddMapSign

/-! # Detecting inert reduction over an extension

Only the auxiliary coordinate needs to live over the extension.
Apply the velocity test after extending scalars and perform both
contractions in the common residue domain. The integral velocity and
the identities used for the action stay over the original ring. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra.DividedPowers.RationalMap

open Polynomial

variable {R M S : Type*} [CommRing R] [CommRing M] [CommRing S]
  {a z : R} {V P : R[X]} {d p : ℕ}

theorem OddCoordinate.map (h : OddCoordinate a z V P d) (ι : R →+* M) :
    OddCoordinate (ι a) (ι z) (V.map ι) (P.map ι) d := by
  refine ⟨?_, ?_, ?_, h.cop.map (mapRingHom ι), natDegree_map_le.trans h.den,
    natDegree_map_le.trans h.num, ?_, ?_⟩
  · rw [coeff_map, h.p0, map_one]
  · rw [coeff_map, h.v0, map_zero]
  · rw [coeff_map, h.tangent, map_pow]
  · rw [coeff_map]
    exact h.unit.map ι
  · simpa [H, oddCubic, jacobian] using congrArg (Polynomial.map ι) h.pullback

def InertSpeed (M : Type*) [CommRing M] (a : R) (ρ : R →+* S) (p : ℕ) : Prop :=
  ∃ (ι : R →+* M) (φ : M →+* S) (y : M) (U Q : M[X]) (e : ℕ),
    φ.comp ι = ρ ∧ OddCoordinate (ι a) y U Q e ∧ (φ y)^p ≠ φ y

variable [IsDomain M] [CharZero M] [IsDomain R] [IsIntegrallyClosed R]
  [IsDomain S] [CharP S p] {ρ : R →+* S}

theorem OddCoordinate.inert_sign_of_speed (h : OddCoordinate a z V P d)
    (aux : InertSpeed M a ρ p) (hp : p.Prime) (degree : 2*d+1 = p*p)
    (two : IsUnit (2 : R)) (nz : z ≠ 0) (zero : ρ z = 0)
    (good : IsUnit ((ρ a)^4 - 64)) (ne : ρ a ≠ 0) (fixed : ((ρ a)^2)^(p*p) = (ρ a)^2) :
    ∃ (D : R[X]) (j : ℕ), jacobian V P = C z * D ∧ OddIdentities a z V P D d ∧
      (j = 1 ∨ j = p-1) ∧ V.map ρ = C ((j : S)^2) * X^(p*p) ∧ P.map ρ = 1 ∧
      D.map ρ = C (j : S) * H (C (ρ a)) X ^ d := by
  obtain ⟨ι, φ, y, U, Q, e, rfl, k, diff⟩ := aux
  obtain ⟨D, jac, ids, cover⟩ := h.integral_cover two nz
  have unit : IsUnit (2 : S) := by simpa only [map_ofNat] using two.map (φ.comp ι)
  have j : jacobian (V.map (φ.comp ι)) (P.map (φ.comp ι)) = 0 := by
    simpa [jacobian, zero] using congrArg (Polynomial.map (φ.comp ι)) jac
  have odd := hp.eq_two_or_odd.resolve_left (by intro eq; rw [eq] at degree; omega)
  have half : 2*(p/2)+1 = p := by omega
  have reduced := cover.map (φ.comp ι)
  obtain ⟨b, _, root, num, den, vel⟩ :=
    reduced.inert_shape_of_contraction hp half degree unit good j (by
      intro E row first
      have ji : jacobian (V.map ι) (P.map ι) = C (ι z) * D.map ι := by
        simpa [jacobian] using congrArg (Polynomial.map ι) jac
      have vanish := (h.map ι).inert_velocity k ji φ half unit diff (E := E)
        (by rw [map_map]; exact row)
      rw [first.tangent unit good, vanish, zero_pow (by decide : 2 ≠ 0)])
  obtain ⟨j, sign, eq⟩ := reduced.sign_numeral hp degree (sq p).symm root num den vel ne fixed
  exact ⟨D, j, jac, ids, sign, by rw [eq, num], den, by rw [eq, vel]⟩

#print axioms OddCoordinate.map
#print axioms OddCoordinate.inert_sign_of_speed

end LeanProofs.IPRA.Algebra.DividedPowers.RationalMap
