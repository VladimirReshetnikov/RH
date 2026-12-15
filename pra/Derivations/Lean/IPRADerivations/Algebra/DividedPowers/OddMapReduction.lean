import IPRADerivations.Algebra.DividedPowers.OddMap

/-! # Transport the cleared identities of an odd map

Record just the two motion equations and the theta equation. These
identities pass to every coefficient ring, even when the images of
the speed and the top row of the denominator cease to be units. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra.DividedPowers.RationalMap

open Polynomial

variable {R S : Type*} [CommRing R] [CommRing S]
  {a z : R} {V P D : R[X]} {d : ℕ}

structure OddIdentities (a z : R) (V P D : R[X]) (d : ℕ) : Prop where
  motion :
    P ^ 2 * derivative V - V * derivative (P ^ 2) = C z * (P * D) ∧
      (P ^ 2 * derivative (P * D) - 2 * (P * D) * derivative (P ^ 2)) * H (C a) X +
        P * D * P ^ 2 * K (C a) X =
          C z * P ^ 2 * (2 * (P ^ 2) ^ 2 + 6 * V ^ 2 + C a ^ 2 * V * P ^ 2)
  theta :
    H (C a) X * (derivative (derivative P) * P - derivative P ^ 2) +
        K (C a) X * derivative P * P =
      (C (2 * (d : R) + 1) * X + C (2 * P.coeff 1)) * P ^ 2 - C z ^ 2 * V

theorem OddMap.identities (h : OddMap a z V P D d) : OddIdentities a z V P D d :=
  ⟨h.motion, h.theta⟩

theorem OddIdentities.map (h : OddIdentities a z V P D d) (f : R →+* S) :
    OddIdentities (f a) (f z) (V.map f) (P.map f) (D.map f) d := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · simpa only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, map_C, ← derivative_map] using
      congrArg (Polynomial.map f) h.motion.1
  · simpa only [H, K, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
      Polynomial.map_pow, Polynomial.map_ofNat, map_X, map_C, ← derivative_map] using
      congrArg (Polynomial.map f) h.motion.2
  · simpa only [H, K, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
      Polynomial.map_pow, Polynomial.map_ofNat, map_X, map_C, ← derivative_map, coeff_map,
      map_mul, map_add, map_natCast, map_ofNat, map_one,
      Polynomial.map_natCast, Polynomial.map_one] using
      congrArg (Polynomial.map f) h.theta

theorem OddIdentities.reflect (f : R →+* S) (inj : Function.Injective f)
    (h : OddIdentities (f a) (f z) (V.map f) (P.map f) (D.map f) d) :
    OddIdentities a z V P D d := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · apply Polynomial.map_injective f inj
    simpa only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, map_C, ← derivative_map] using h.motion.1
  · apply Polynomial.map_injective f inj
    simpa only [H, K, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
      Polynomial.map_pow, Polynomial.map_ofNat, map_X, map_C, ← derivative_map] using h.motion.2
  · apply Polynomial.map_injective f inj
    simpa only [H, K, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
      Polynomial.map_pow, Polynomial.map_ofNat, map_X, map_C, ← derivative_map, coeff_map,
      map_mul, map_add, map_natCast, map_ofNat, map_one,
      Polynomial.map_natCast, Polynomial.map_one] using h.theta

#print axioms OddIdentities.map
#print axioms OddIdentities.reflect

end LeanProofs.IPRA.Algebra.DividedPowers.RationalMap
