import IPRADerivations.Algebra.SimpleResidueLocalization
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma

/-! # A characteristic-zero local model of a simple residue root

Choose a prime polynomial factor vanishing at the residue root.
Its derivative is still nonzero there, so it has positive degree.
Adjoin this root and localize at the residue kernel. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra

open Polynomial

theorem prime_factor_in_kernel {R S : Type*} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] [CommRing S] [IsDomain S] (f : R →+* S) (x : R)
    (nz : x ≠ 0) (kill : f x = 0) : ∃ y, Prime y ∧ y ∣ x ∧ f y = 0 := by
  induction x using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact (nz rfl).elim
  | h₂ a u => exact ((u.map f).ne_zero kill).elim
  | h₃ a b ha hb ih =>
    rw [map_mul] at kill
    rcases mul_eq_zero.mp kill with h | h
    · exact ⟨b, hb, dvd_mul_right _ _, h⟩
    obtain ⟨y, hy, d, zero⟩ := ih ha h
    exact ⟨y, hy, dvd_mul_of_dvd_right d _, zero⟩

namespace SimpleResiduePresentation

variable {p : ℕ} [Fact p.Prime] {a : ZMod p} {F : ℤ[X]}

theorem local_root (root : aeval a F = 0) (simple : aeval a F.derivative ≠ 0) :
    ∃ (L : Type) (_ : CommRing L) (_ : IsDomain L) (_ : CharZero L) (_ : IsLocalRing L)
      (π : L →+* ZMod p) (g : L), π g = a ∧ aeval g F = 0 ∧
        Nonempty (SimpleResiduePresentation π) := by
  have nz : F ≠ 0 := by
    rintro rfl
    simp at simple
  obtain ⟨Q, prime, dvd, vanish⟩ := prime_factor_in_kernel
    (aeval (R := ℤ) a).toRingHom F nz root
  change aeval a Q = 0 at vanish
  have test : aeval a Q.derivative ≠ 0 := by
    obtain ⟨T, eq⟩ := dvd
    intro bad
    apply simple
    rw [eq, derivative_mul, map_add, map_mul, map_mul, bad, vanish, zero_mul, zero_mul, add_zero]
  have deg : Q.degree ≠ 0 := by
    intro h
    have d : Q.natDegree = 0 := by simp [natDegree, h]
    apply test
    rw [eq_C_of_natDegree_eq_zero d, derivative_C, map_zero]
  haveI := AdjoinRoot.isDomain_of_prime prime
  haveI : CharZero (AdjoinRoot Q) := by
    constructor
    intro i j h
    exact Nat.cast_injective (R := ℤ)
      (AdjoinRoot.of.injective_of_degree_ne_zero deg (by rw [map_natCast, map_natCast, h]))
  rw [aeval_def] at vanish
  let ρ := AdjoinRoot.lift (algebraMap ℤ (ZMod p)) a vanish
  let v := AdjoinRoot.root Q
  have image : ρ v = a := AdjoinRoot.lift_root vanish
  have read (P : ℤ[X]) : aeval v P = AdjoinRoot.mk Q P := AdjoinRoot.aeval_eq P
  have test' : ρ (aeval v Q.derivative) ≠ 0 := by
    have eq : aeval (ρ v) Q.derivative = ρ (aeval v Q.derivative) :=
      aeval_algHom_apply ρ.toIntAlgHom v _
    rwa [← eq, image]
  have clear (x : AdjoinRoot Q) :
      ∃ B A : ℤ[X], ρ (aeval v B) ≠ 0 ∧ aeval v B * x = aeval v A := by
    obtain ⟨A, eq⟩ := AdjoinRoot.mk_surjective x
    exact ⟨1, A, by simp, by rw [map_one, one_mul, read, eq]⟩
  let s : SimpleResiduePresentation ρ := ⟨v, Q,
    (read Q).trans (AdjoinRoot.mk_eq_zero.mpr (dvd_refl _)), test',
    fun P h => AdjoinRoot.mk_eq_zero.mp ((read P).symm.trans h), clear⟩
  obtain ⟨L, ringL, domainL, charL, localL, ι, π, extend, model⟩ := s.localize
  refine ⟨L, ringL, domainL, charL, localL, π, ι v, (extend v).trans image, ?_, model⟩
  have eq : aeval (ι v) F = ι (aeval v F) := aeval_algHom_apply ι.toIntAlgHom v F
  rw [eq, read, AdjoinRoot.mk_eq_zero.mpr dvd, map_zero]

theorem local_power_root {n : ℕ} {b : ℤ} (root : a^n = (b : ZMod p)) (nz : a ≠ 0)
    (order : (n : ZMod p) ≠ 0) :
    ∃ (L : Type) (_ : CommRing L) (_ : IsDomain L) (_ : CharZero L) (_ : IsLocalRing L)
      (π : L →+* ZMod p) (g : L), π g = a ∧ g^n = (b : L) ∧
        Nonempty (SimpleResiduePresentation π) := by
  let F : ℤ[X] := X^n - C b
  have zero : aeval a F = 0 := by
    unfold F
    rw [map_sub, map_pow, aeval_X, aeval_C, root]
    exact sub_self _
  have simple : aeval a F.derivative ≠ 0 := by
    simp only [F, derivative_sub, derivative_X_pow, derivative_C, sub_zero, map_mul,
      map_natCast, map_pow, aeval_X]
    exact mul_ne_zero order (pow_ne_zero _ nz)
  obtain ⟨L, r, d, c, l, π, g, image, eq, model⟩ := local_root zero simple
  refine ⟨L, r, d, c, l, π, g, image, ?_, model⟩
  unfold F at eq
  rw [map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero] at eq
  exact eq

#print axioms local_power_root
#print axioms prime_factor_in_kernel
#print axioms local_root

end SimpleResiduePresentation
end LeanProofs.IPRA.Algebra
