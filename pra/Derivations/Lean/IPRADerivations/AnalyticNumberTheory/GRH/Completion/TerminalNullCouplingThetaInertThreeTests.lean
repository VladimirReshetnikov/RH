import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaInertSepticTests
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaInertThreeResidue
import IPRADerivations.Algebra.DividedPowers.SepticNorm
import IPRADerivations.Algebra.DividedPowers.TableSquareRoot

/-! # The inert tests at three with the speed 1 + α

The degree-eight curve supplies the ninth derivative residue.
Reading α = iK from the same table as the septic map supplies
α² = −7, the inverse norm with multiplier 2 and the primitive lift. -/

set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra.DividedPowers
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.NumeralPrimes (num_le prime_num not_dvd_num)
open LeanProofs.IPRA.PTm (num)
open Primes (prime)
open Coefficients
open TableRing OrdinaryRing
open RationalMap
open HeckeColengthResidueSums (scalarVector)
open ModularArithmetic (primePowerInverse)
open TerminalJetExponential (inertDegree)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem norm_inverse_three :
    Γ ⊢[PRAAx] rem (two * mixedNorm (num 7 : PTm n) one one) (num 3) ≐ one := by
  refine (div_mod_unique (K' := two) (q := num 5) ?_ (num_le (a := 2) (b := 3) (by decide))).andE₂
  unfold mixedNorm
  ipra_ring

theorem inert_three_tests (φ ψ : PTm 2) (d S J r s x y α A B C h P e w : PTm n)
    (hd : Γ ⊢[PRAAx] le one d)
    (split :
      let p : PTm n := num 3
      let q := pw p (d+d)
      let R := weightedRoot q p (pred q * primePowerInverse p (d+d) two)
      Γ ⊢[PRAAx] splitCoeffMap φ ψ q (inertDegree p) R S J r s x y)
    (lin :
      let p : PTm n := num 3
      let q := pw p (d+d)
      let R := weightedRoot q p (pred q * primePowerInverse p (d+d) two)
      Γ ⊢[PRAAx] coeffLinear φ ψ q (inertDegree p) R S J r s x y)
    (hA : Γ ⊢[PRAAx] entry A zero ≐ coeffZero (pw (num 3) (d+d)) J)
    (hB : Γ ⊢[PRAAx] entry B zero ≐ coeffUnit (pw (num 3) (d+d)) J r s)
    (hα : let q := pw (num 3) (d+d)
      Γ ⊢[PRAAx] coeffMul q J r s (coeffUnit q J r s) α ≐ α)
    (hP : Γ ⊢[PRAAx] entry P zero ≐ coeffUnit (pw (num 3) (d+d)) J r s)
    (norm : Γ ⊢[PRAAx] coeffScale (pw (num 3) (d+d)) J one (inst2 φ h x) ≐ inst2 φ h x)
    (he : let q := pw (num 3) (d+d)
      Γ ⊢[PRAAx] coeffScale q J (pred q) e ≐ coeffScale q J two w)
    (balance : let q := pw (num 3) (d+d)
      let H := inst2 φ h x
      Γ ⊢[PRAAx] coeffAdd q J (coeffScale q J (num 3) w)
        (coeffMul q J r s (coeffPower q J r s α two) H) ≐ coeffScale q J (num 7) H)
    (rows :
      let p : PTm n := num 3
      let q := pw p (d+d)
      let D := inertDegree p
      let R := weightedRoot q p (pred q * primePowerInverse p (d+d) two)
      let X := MonicBasis.basis q D one
      let a := septicThreeCoefficient q D R S X (primePowerInverse p (d+d) (num 32)) (d+d)
      let hq := le_trans (num_le (a := 2) (b := 3) (by decide)) (le_base_pw (le_trans hd (le_add_right d d)))
      let ctx : TableContext Γ := ⟨q, J, r, s, d, hq, split.andE₁, split.andE₂.andE₁⟩
      let E := constantTable ctx
      ∃ i k : Carrier ctx, i ^ 2 = -1 ∧ k ^ 2 = 7 ∧ E (inst2 φ a x) ^ 2 = 3 * k ∧
        E α = i * k ∧ E e = 4 * k ∧
        (∀ j, j ≤ 12 → TableRing.rowValue ctx A j = septicRowA k j) ∧
        (∀ j, j ≤ 12 → TableRing.rowValue ctx B j = septicRowB k j) ∧
        (∀ j, j ≤ 12 → TableRing.rowValue ctx C j = septicRowC i k j) ∧
        (∀ j, j ≤ 3 → TableRing.rowValue ctx P j = septicRowP k j)) :
    let p : PTm n := num 3
    let q := pw p (d+d)
    let D := inertDegree p
    let u := pred q * primePowerInverse p (d+d) two
    let R := weightedRoot q p u
    let L := actionScalar q D R S
    let V := scalarVector q D (pred q) (L two)
    let X := MonicBasis.basis q D one
    let a := septicThreeCoefficient q D R S X (primePowerInverse p (d+d) (num 32)) (d+d)
    let Z := linearSpeed q J r s one one α
    let z := coeffLift p (d+d) J r s Z
    let g := polynomialMapAction q J r s d (inst2 φ a x) (num 11) A B C
    let E := inertCoordinate φ ψ p (d+d) D D d a J r s x y one one α g
    Γ ⊢[PRAAx] parameterPacket q p D D R S (L u) V ⋏ curveDilation p d D D R S V a ⋏
      integralTwist p (d+d) J r s d two z two
        (jetMap φ (succ d) x (curveSeries p (d+d) D R S X d a h)) ⋏
      inertLogResult p d R S V a h (inertLogCoefficient p d R S (L u) a E) := by
  intro p q D u R L V X a Z z g E
  have hp : Γ ⊢[PRAAx] prime p := prime_num 3 1 (by decide) (by decide) (by decide)
  have odd : Γ ⊢[PRAAx] rem p two ≐ one :=
    (div_mod_unique (z := succ two) (q := one) (r := one) (K' := one)
      (by ipra_ring) (le_refl two)).andE₂
  have hc : Γ ⊢[PRAAx] neg (dvd p two) :=
    .impI (not_dvd_num 2 3 (by decide) (by decide) (.eqRefl _) .hyp0)
  have hδ : Γ ⊢[PRAAx] neg (dvd p (num 7)) :=
    .impI (not_dvd_num 7 3 (by decide) (by decide) (.eqRefl _) .hyp0)
  have hk := le_trans hd (le_add_right d d)
  have hq := le_trans hp.andE₁ (le_base_pw hk)
  let ctx : TableContext Γ := ⟨q, J, r, s, d, hq, split.andE₁, split.andE₂.andE₁⟩
  obtain ⟨i,k,hi,hk₂,ha,hz,hE,rA,rB,rC,rP⟩ := rows
  have sqα := coeff_square_of_table ctx α 7 hd hα (by
    change constantTable ctx α = i * k at hz
    rw [hz, _root_.mul_pow, hi, hk₂]
    norm_num)
  have seed := septic_primitive_three (d+d) J r s α hk split.andE₁ split.andE₂.andE₁ sqα
  refine inert_septic_tests φ ψ p d S a two J r s x y one one α two (septicNormError q J r s α)
    A B C h P e w hp hd odd hc hc (le_refl _) (le_refl _) ?_ hA hB hα sqα hδ norm_inverse_three
    hP norm he balance ?_
  · exact .andI split (.andI lin (.andI seed.andE₁ (.andI seed.andE₂
      (.impI (inert_three_residue (d+d) S hk).wk))))
  · refine ⟨i,k,hi,hk₂,ha,hz,?_,rA,rB,rC,rP⟩
    change 14 * constantTable ctx (coeffZero ctx.q ctx.F) + constantTable ctx e = 4 * k
    change constantTable ctx e = 4 * k at hE
    rw [constant_table_zero, hE]
    ring

#print axioms inert_three_tests

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
