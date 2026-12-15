import IPRADerivations.Algebra.AdjoinRootLocal
import IPRADerivations.Algebra.NegativeSevenResidue
import IPRADerivations.Algebra.DividedPowers.SepticUnitExtension
import IPRADerivations.Algebra.DividedPowers.OddMapQuadraticSpeed

/-! # A local integral model with the septic tangent over a quartic residue field

The model is independent of the precision. The generator can be
sent to any fourth root of 63 where polynomial values congruent
to one modulo p are invertible. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra.DividedPowers.RationalMap

open Polynomial

theorem septic_unramified_model {p : ℕ} (hp : p.Prime) (mod4 : p % 4 = 1)
    (ns : ¬ IsSquare (-7 : ZMod p)) :
    ∃ (K : Type) (_ : Field K) (_ : CharP K p)
      (L : Type) (_ : CommRing L) (_ : IsDomain L) (_ : CharZero L)
      (_ : IsIntegrallyClosed L) (χ : L →+* K) (v : L),
      (∀ x, χ x = 0 → (p : L) ∣ x) ∧ IsUnit (2 : L) ∧ IsUnit (v^4 - 64) ∧
      InertTangent L v χ p ∧
      ∀ {T : Type} [CommRing T] (a : T), a^4 = 63 →
        (∀ P : Polynomial ℤ, IsUnit (1 + p * aeval a P)) → ∃ φ : L →+* T, φ v = a := by
  haveI : Fact p.Prime := ⟨hp⟩
  let F : Polynomial ℤ := Polynomial.X^4 - C 63
  have monic : F.Monic := monic_X_pow_sub_C _ (by decide)
  have irr : Irreducible (F.map (Int.castRingHom (ZMod p))) := by
    unfold F
    rw [Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, map_ofNat]
    exact quartic_sixty_three mod4 ns
  obtain ⟨K, field, ch, L, ringL, dom, char, loc, normal, χ, localχ, v, kernel, root, lift⟩ :=
    adjoin_root_local.{0} monic irr
  have large : 3 < p := by have := hp.two_le; omega
  have unit (i : ℕ) (pos : 0 < i) (small : i < p) : IsUnit (i : L) := by
    apply isUnit_of_map_unit χ
    rw [map_natCast, isUnit_iff_ne_zero, Ne, CharP.cast_eq_zero_iff K p]
    exact Nat.not_dvd_of_pos_of_lt pos small
  have two : IsUnit (2 : L) := by simpa using unit 2 (by decide) (by omega)
  have three : IsUnit (3 : L) := by simpa using unit 3 (by decide) large
  obtain ⟨j, hj⟩ := three.exists_right_inv
  have hv : v^4 = 63 := by simpa only [F, map_sub, map_pow, aeval_X, aeval_C, map_ofNat, sub_eq_zero] using root
  obtain ⟨_, _, good, tangent⟩ := septic_of_fourth_root v j hv hj
  have aux : InertTangent L v χ p :=
    InertTangent.of_nonsquare (δ := 7) χ (by simpa using tangent) hp two (by simpa using ns)
  refine ⟨K, field, ch, L, ringL, dom, char, normal, χ, v, kernel, two, good, aux, ?_⟩
  intro T _ a ha units
  exact lift a (by simp only [F, map_sub, map_pow, aeval_X, map_ofNat, ha, sub_self]) units

#print axioms septic_unramified_model

end LeanProofs.IPRA.Algebra.DividedPowers.RationalMap
