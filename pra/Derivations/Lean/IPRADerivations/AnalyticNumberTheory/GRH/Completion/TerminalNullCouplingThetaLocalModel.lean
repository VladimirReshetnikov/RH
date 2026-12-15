import IPRADerivations.Algebra.SimpleResidueLocalization
import IPRADerivations.Algebra.SimpleResidueGenerator
import IPRADerivations.Algebra.LocalResidueUnits
import IPRADerivations.Algebra.SimpleResidueLocal
import IPRADerivations.Algebra.RamifiedQuadraticLocal
import IPRADerivations.Algebra.RamifiedRoot
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaInertSimpleModel
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaRamifiedSimpleModel

/-! # One tangent coordinate for the two nonsplit tests

At an inert prime use the tangent directly. At the prime equal to
the degree, adjoin the square root of the tangent and transfer the
same polynomial identities to the resulting normal domain. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra
open DividedPowers.RationalMap
open LeanProofs.IPRA.PTm (num)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem nonsplit_local_model {L : Type*} [CommRing L] [IsDomain L] [CharZero L] [IsLocalRing L]
    {p₀ r : ℕ} {v : L} {V P : Polynomial L} {π : L →+* ZMod p₀}
    (presentation : SimpleResiduePresentation π)
    (tangent : TangentCoordinate v (-((2*r+1 : ℕ) : L)) V P r)
    (prime₀ : p₀.Prime) (good : (π v)^4 ≠ 64)
    (place : 2*r+1 = p₀ ∨ ¬ IsSquare (-((2*r+1 : ℕ) : ZMod p₀))) :
    let p := (num p₀ : PTm n)
    ∃ b : PTm n, (Γ ⊢[PRAAx] neg (rem b p ≐ zero)) ∧
    ∀ d S : PTm n, (Γ ⊢[PRAAx] le one d) →
      (2*r+1 = p₀ → ramifiedModelTests Γ p b d S) ∧
      (¬ IsSquare (-((2*r+1 : ℕ) : ZMod p₀)) → ∀ s, inertModelTests r Γ p b d S s) := by
  intro p
  haveI : Fact p₀.Prime := ⟨prime₀⟩
  haveI := presentation.normal
  have odd : p₀ ≠ 2 := place.elim (fun h => by omega) ne_two_of_nonsquare
  have twoUnit : IsUnit (2 : L) := by
    simpa only [Nat.cast_ofNat] using prime_unit_of_distinct π Nat.prime_two odd
  have smooth : IsUnit (v^4 - 64) := unit_of_residue π _ (by
    rw [map_sub, map_pow, map_ofNat]
    exact sub_ne_zero.mpr good)
  have disjoint (degree : 2*r+1 = p₀) : IsSquare (-((2*r+1 : ℕ) : ZMod p₀)) := by
    rw [degree, ZMod.natCast_self, neg_zero]
    exact ⟨0, by simp⟩
  rcases place with degree | ns
  · let M := RamifiedRoot L p₀
    let ι := algebraMap L M
    let y : M := QuadraticAlgebra.omega
    have ext : RamifiedQuadraticBasis π ι y := RamifiedRoot.basis presentation.local_kernel
    haveI : IsDomain M := RamifiedRoot.domain prime₀ presentation.local_kernel
    haveI := presentation.noetherian
    haveI : IsIntegrallyClosed M := ext.normal
    have coord := (tangent.map ι).with_speed (z := y) (by
      rw [map_neg, map_natCast, degree, ext.square])
    obtain ⟨b, hb, tests⟩ := ramified_simple_model (Γ := Γ) presentation ext coord prime₀ degree
      (by simpa only [map_ofNat] using twoUnit.map ι)
      (by simpa only [map_sub, map_pow, map_ofNat] using smooth.map ι)
    exact ⟨b, hb, fun d S hd => ⟨fun _ => tests d S hd, fun ns => (ns (disjoint degree)).elim⟩⟩
  · obtain ⟨b, hb, tests⟩ := inert_simple_model (Γ := Γ) π presentation.local_kernel
      presentation tangent prime₀ twoUnit smooth ns
    exact ⟨b, hb, fun d S hd =>
      ⟨fun degree => (ns (disjoint degree)).elim, fun _ s => tests d S s hd⟩⟩

/-- Start with the tangent over the common coefficient domain and
localize at a simple root of any monic relation of its generator. -/
theorem nonsplit_order_model {L : Type*} [CommRing L] [IsDomain L] [CharZero L]
    {p₀ r : ℕ} {v : L} {V P : Polynomial L} {π : L →+* ZMod p₀}
    {g : L} {F : Polynomial ℤ} (monic : F.Monic) (root : Polynomial.aeval g F = 0)
    (simple : π (Polynomial.aeval g F.derivative) ≠ 0)
    (clear : ∀ x : L, ∃ B A : Polynomial ℤ,
      π (Polynomial.aeval g B) ≠ 0 ∧ Polynomial.aeval g B * x = Polynomial.aeval g A)
    (tangent : TangentCoordinate v (-((2*r+1 : ℕ) : L)) V P r)
    (prime₀ : p₀.Prime) (good : (π v)^4 ≠ 64)
    (place : 2*r+1 = p₀ ∨ ¬ IsSquare (-((2*r+1 : ℕ) : ZMod p₀))) :
    let p := (num p₀ : PTm n)
    ∃ b : PTm n, (Γ ⊢[PRAAx] neg (rem b p ≐ zero)) ∧
    ∀ d S : PTm n, (Γ ⊢[PRAAx] le one d) →
      (2*r+1 = p₀ → ramifiedModelTests Γ p b d S) ∧
      (¬ IsSquare (-((2*r+1 : ℕ) : ZMod p₀)) → ∀ s, inertModelTests r Γ p b d S s) := by
  haveI : Fact p₀.Prime := ⟨prime₀⟩
  obtain ⟨presentation⟩ := SimpleResiduePresentation.of_monic monic root simple clear
  obtain ⟨M, ringM, domainM, charM, localM, ι, χ, extend, ⟨model⟩⟩ := presentation.localize
  have coord := tangent.map ι
  rw [map_neg, map_natCast] at coord
  exact nonsplit_local_model model coord prime₀ (by rw [extend]; exact good) place

#print axioms nonsplit_local_model
#print axioms nonsplit_order_model

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
