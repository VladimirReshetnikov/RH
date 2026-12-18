import IPRADerivations.Algebra.DividedPowers.IntegerRowThree
import IPRADerivations.Algebra.DividedPowers.SepticThetaTest

/-! # Divided-power table certificates and iPRA derivations for speeds two and three

Instantiate the universal rational-map, theta, Euler-grid, and characteristic-three
identities of `IntegerRowThree` inside the embedded iPRA divided-power ring
`TableRing.Carrier c`, producing `curvePolynomialCertificate`, `curveThetaTest`
with zero correction (`e = 0`), and `Γ ⊢[PRAAx]` table equations for the
integer-row Euler step and Frobenius reduction at three. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers

namespace RationalMap

variable {R : Type*} [CommRing R]

def twoRowP : ℕ → R
  | 0 => 1
  | 2 => -1
  | _ => 0

def twoRowA (a : R) : ℕ → R
  | 1 => 4
  | 2 => a ^ 2
  | 3 => 4
  | _ => 0

def twoRowB : ℕ → R
  | 0 => 1
  | 2 => -2
  | 4 => 1
  | _ => 0

def twoRowC (a : R) : ℕ → R
  | 0 => 2
  | 1 => a ^ 2
  | 2 => 10
  | 4 => -10
  | 5 => -a ^ 2
  | 6 => -2
  | _ => 0

def threeRowP (a : R) : ℕ → R
  | 0 => 1
  | 2 => -6
  | 3 => -a ^ 2
  | 4 => -3
  | _ => 0

def threeRowA (a : R) : ℕ → R
  | 1 => 9
  | 2 => 6 * a ^ 2
  | 3 => 36 + a ^ 4
  | 4 => 12 * a ^ 2
  | 5 => 30
  | 6 => -2 * a ^ 2
  | 7 => -12
  | 9 => 1
  | _ => 0

def threeRowB (a : R) : ℕ → R
  | 0 => 1
  | 2 => -12
  | 3 => -2 * a ^ 2
  | 4 => 30
  | 5 => 12 * a ^ 2
  | 6 => 36 + a ^ 4
  | 7 => 6 * a ^ 2
  | 8 => 9
  | _ => 0

def threeRowC (a : R) : ℕ → R
  | 0 | 16 => 3
  | 1 | 15 => 4 * a ^ 2
  | 2 | 14 => 72 + a ^ 4
  | 3 | 13 => 28 * a ^ 2
  | 4 | 12 => -364
  | 5 | 11 => -364 * a ^ 2
  | 6 | 10 => -(1288 + 105 * a ^ 4)
  | 7 | 9 => -(692 * a ^ 2 + 16 * a ^ 6)
  | 8 => -(942 + 176 * a ^ 4 + a ^ 8)
  | _ => 0

open TableRing (finiteValue)

theorem two_values (a x : R) :
    let f (r : ℕ → R) := finiteValue r x 6
    let g (r : ℕ → R) := finiteValue (fun j => ((j : R) + 1) * r (j + 1)) x 5
    f (twoRowA a) = twoA a x ∧ f twoRowB = twoB x ∧
    f (twoRowC a) = twoC a x ∧ g (twoRowA a) = twoAx a x ∧
    g twoRowB = twoBx x ∧ g (twoRowC a) = twoCx a x := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    (norm_num [finiteValue, twoRowA, twoRowB, twoRowC, twoA, twoB, twoC,
      twoAx, twoBx, twoCx]; try ring)

theorem three_values (a x : R) :
    let f (r : ℕ → R) := finiteValue r x 16
    let g (r : ℕ → R) := finiteValue (fun j => ((j : R) + 1) * r (j + 1)) x 15
    f (threeRowA a) = threeA a x ∧ f (threeRowB a) = threeB a x ∧
    f (threeRowC a) = threeC a x ∧ g (threeRowA a) = threeAx a x ∧
    g (threeRowB a) = threeBx a x ∧ g (threeRowC a) = threeCx a x := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    (norm_num [finiteValue, threeRowA, threeRowB, threeRowC, threeA, threeB, threeC,
      threeAx, threeBx, threeCx]; try ring)

#print axioms two_values
#print axioms three_values

end RationalMap

namespace TableRing

open_ipra
open LeanProofs.IPRA.PTm (num)
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence)
open Coefficients
open RationalMap

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)} (c : TableContext Γ)

theorem of_table_twoP (x P : PTm n)
    (hP : ∀ j, j ≤ 2 → rowValue c P j = twoRowP j) :
    let Px := polyDerivative c.q c.F (succ (num 1)) P
    let Pxx := polyDerivative c.q c.F (succ (num 0)) Px
    ofTable c (evalTable c.q c.F c.R c.S (num 2) (succ c.N) x P) = twoP (ofTable c x) ∧
    ofTable c (evalTable c.q c.F c.R c.S (num 1) (succ c.N) x Px) = twoPx (ofTable c x) ∧
    ofTable c (evalTable c.q c.F c.R c.S (num 0) (succ c.N) x Pxx) = twoPxx := by
  refine ⟨(of_table_finite_of_rows c x P 2 _ hP).trans ?_,
    (of_table_finite_derivative_of_rows c x P 1 _ hP).trans ?_,
    (of_table_finite_second_derivative_of_rows c x P 0 _ hP).trans ?_⟩
  all_goals
    (norm_num [finiteValue, twoRowP, twoP, twoPx, twoPxx]; try ring)

theorem two_certificate (a b z A B C : PTm n)
    (hz : ofTable c (jetConst c.q c.F c.N z) = 2)
    (hA : ∀ j, j ≤ 6 → rowValue c A j = twoRowA (ofTable c (jetConst c.q c.F c.N a)) j)
    (hB : ∀ j, j ≤ 6 → rowValue c B j = twoRowB j)
    (hC : ∀ j, j ≤ 6 → rowValue c C j = twoRowC (ofTable c (jetConst c.q c.F c.N a)) j) :
    curvePolynomialCertificate c a b z (num 5) A B C := by
  let e := ofTable c (jetConst c.q c.F c.N a)
  let H := curveHistory c.q c.F c.R c.S a b c.N
  let x := sequence readX (succ c.N) H
  obtain ⟨vA, vB, vC, dA, dB, dC⟩ := two_values e (ofTable c x)
  unfold curvePolynomialCertificate
  dsimp only at vA vB vC dA dB dC ⊢
  rw [of_table_const_long c _ a (le_succ_self _), hz,
    of_table_finite_derivative_of_rows c x A 5 _ hA,
    of_table_finite_derivative_of_rows c x B 5 _ hB,
    of_table_finite_derivative_of_rows c x C 5 _ hC,
    show succ (num 5 : PTm n) = num 6 from rfl,
    of_table_finite_of_rows c x A 6 _ hA,
    of_table_finite_of_rows c x B 6 _ hB,
    of_table_finite_of_rows c x C 6 _ hC, vA, vB, vC, dA, dB, dC]
  exact ⟨two_X e _, two_V e _⟩

theorem two_theta_test (a b z A B C P : PTm n)
    (hz : ofTable c (jetConst c.q c.F c.N z) = 2)
    (iA : Γ ⊢[PRAAx] entry A zero ≐ coeffZero c.q c.F)
    (iB : Γ ⊢[PRAAx] entry B zero ≐ coeffUnit c.q c.F c.R c.S)
    (hA : ∀ j, j ≤ 6 → rowValue c A j = twoRowA (ofTable c (jetConst c.q c.F c.N a)) j)
    (hB : ∀ j, j ≤ 6 → rowValue c B j = twoRowB j)
    (hC : ∀ j, j ≤ 6 → rowValue c C j = twoRowC (ofTable c (jetConst c.q c.F c.N a)) j)
    (hP : ∀ j, j ≤ 2 → rowValue c P j = twoRowP j) :
    curveThetaTest c a b z (num 4) (num 0) P 0 := by
  let e := ofTable c (jetConst c.q c.F c.N a)
  let H := curveHistory c.q c.F c.R c.S a b c.N
  let x := sequence readX (succ c.N) H
  have cert := two_certificate c a b z A B C hz hA hB hC
  refine curve_theta_of_map c a b z _ _ A B C _ P 0 iA iB cert ?_
  obtain ⟨vA, vB, _⟩ := two_values e (ofTable c x)
  obtain ⟨vP, dP, ddP⟩ := of_table_twoP c x P hP
  dsimp only at vA vB vP dP ddP ⊢
  rw [show succ (num 1 : PTm n) = num 2 from rfl] at dP ddP
  rw [show succ (num 0 : PTm n) = num 1 from rfl] at ddP
  rw [hz, theta_exponent_num, show succ (num 5 : PTm n) = num 6 from rfl,
    of_table_finite_of_rows c x A 6 _ hA, of_table_finite_of_rows c x B 6 _ hB,
    vA, vB, show succ (num 0 : PTm n) = num 1 from rfl,
    show succ (num 1 : PTm n) = num 2 from rfl, vP, dP, ddP]
  refine ⟨two_B_square _, (two_theta e _).trans ?_⟩
  norm_num
  ring

theorem of_table_threeP (x P : PTm n) (e : Carrier c)
    (hP : ∀ j, j ≤ 4 → rowValue c P j = threeRowP e j) :
    let Px := polyDerivative c.q c.F (succ (num 3)) P
    let Pxx := polyDerivative c.q c.F (succ (num 2)) Px
    ofTable c (evalTable c.q c.F c.R c.S (num 4) (succ c.N) x P) = threeP e (ofTable c x) ∧
    ofTable c (evalTable c.q c.F c.R c.S (num 3) (succ c.N) x Px) = threePx e (ofTable c x) ∧
    ofTable c (evalTable c.q c.F c.R c.S (num 2) (succ c.N) x Pxx) = threePxx e (ofTable c x) := by
  refine ⟨(of_table_finite_of_rows c x P 4 _ hP).trans ?_,
    (of_table_finite_derivative_of_rows c x P 3 _ hP).trans ?_,
    (of_table_finite_second_derivative_of_rows c x P 2 _ hP).trans ?_⟩
  all_goals
    (norm_num [finiteValue, threeRowP, threeP, threePx, threePxx]; try ring)

theorem three_certificate (a b z A B C : PTm n)
    (hz : ofTable c (jetConst c.q c.F c.N z) = 3)
    (hA : ∀ j, j ≤ 16 → rowValue c A j = threeRowA (ofTable c (jetConst c.q c.F c.N a)) j)
    (hB : ∀ j, j ≤ 16 → rowValue c B j = threeRowB (ofTable c (jetConst c.q c.F c.N a)) j)
    (hC : ∀ j, j ≤ 16 → rowValue c C j = threeRowC (ofTable c (jetConst c.q c.F c.N a)) j) :
    curvePolynomialCertificate c a b z (num 15) A B C := by
  let e := ofTable c (jetConst c.q c.F c.N a)
  let H := curveHistory c.q c.F c.R c.S a b c.N
  let x := sequence readX (succ c.N) H
  obtain ⟨vA, vB, vC, dA, dB, dC⟩ := three_values e (ofTable c x)
  unfold curvePolynomialCertificate
  dsimp only at vA vB vC dA dB dC ⊢
  rw [of_table_const_long c _ a (le_succ_self _), hz,
    of_table_finite_derivative_of_rows c x A 15 _ hA,
    of_table_finite_derivative_of_rows c x B 15 _ hB,
    of_table_finite_derivative_of_rows c x C 15 _ hC,
    show succ (num 15 : PTm n) = num 16 from rfl,
    of_table_finite_of_rows c x A 16 _ hA,
    of_table_finite_of_rows c x B 16 _ hB,
    of_table_finite_of_rows c x C 16 _ hC, vA, vB, vC, dA, dB, dC]
  exact ⟨three_X e _, three_V e _⟩

theorem three_theta_test (a b z A B C P : PTm n)
    (hz : ofTable c (jetConst c.q c.F c.N z) = 3)
    (iA : Γ ⊢[PRAAx] entry A zero ≐ coeffZero c.q c.F)
    (iB : Γ ⊢[PRAAx] entry B zero ≐ coeffUnit c.q c.F c.R c.S)
    (hA : ∀ j, j ≤ 16 → rowValue c A j = threeRowA (ofTable c (jetConst c.q c.F c.N a)) j)
    (hB : ∀ j, j ≤ 16 → rowValue c B j = threeRowB (ofTable c (jetConst c.q c.F c.N a)) j)
    (hC : ∀ j, j ≤ 16 → rowValue c C j = threeRowC (ofTable c (jetConst c.q c.F c.N a)) j)
    (hP : ∀ j, j ≤ 4 → rowValue c P j = threeRowP (ofTable c (jetConst c.q c.F c.N a)) j) :
    curveThetaTest c a b z (num 9) (num 2) P 0 := by
  let e := ofTable c (jetConst c.q c.F c.N a)
  let H := curveHistory c.q c.F c.R c.S a b c.N
  let x := sequence readX (succ c.N) H
  have cert := three_certificate c a b z A B C hz hA hB hC
  refine curve_theta_of_map c a b z _ _ A B C _ P 0 iA iB cert ?_
  obtain ⟨vA, vB, _⟩ := three_values e (ofTable c x)
  obtain ⟨vP, dP, ddP⟩ := of_table_threeP c x P e hP
  dsimp only at vA vB vP dP ddP ⊢
  rw [show succ (num 3 : PTm n) = num 4 from rfl] at dP ddP
  rw [show succ (num 2 : PTm n) = num 3 from rfl] at ddP
  rw [hz, theta_exponent_num, show succ (num 15 : PTm n) = num 16 from rfl,
    of_table_finite_of_rows c x A 16 _ hA, of_table_finite_of_rows c x B 16 _ hB,
    vA, vB, show succ (num 2 : PTm n) = num 3 from rfl,
    show succ (num 3 : PTm n) = num 4 from rfl, vP, dP, ddP]
  refine ⟨three_B_square e _, (three_theta e _).trans ?_⟩
  norm_num
  ring

/-- Embedded iPRA derivation of the integer-row Euler step `P₃ + x A₂ = P₂²`
on divided-power polynomial evaluations in `TableContext Γ`. -/
theorem integer_grid_three_derivation (x P₂ A₂ P₃ : PTm n) (e : Carrier c)
    (hP₂ : ∀ j, j ≤ 2 → rowValue c P₂ j = twoRowP j)
    (hA₂ : ∀ j, j ≤ 6 → rowValue c A₂ j = twoRowA e j)
    (hP₃ : ∀ j, j ≤ 4 → rowValue c P₃ j = threeRowP e j) :
    let E₂ := evalTable c.q c.F c.R c.S (num 2) (succ c.N) x P₂
    let EA₂ := evalTable c.q c.F c.R c.S (num 6) (succ c.N) x A₂
    let E₃ := evalTable c.q c.F c.R c.S (num 4) (succ c.N) x P₃
    Γ ⊢[PRAAx]
      reduceTable c (jetAdd c.q c.F c.N E₃ (tableMul c.q c.F c.R c.S c.N x EA₂)) ≐
      reduceTable c (tableMul c.q c.F c.R c.S c.N E₂ E₂) := by
  intro E₂ EA₂ E₃
  apply (of_table_eq c).1
  rw [of_table_add, of_table_mul, of_table_mul,
    (of_table_threeP c x P₃ e hP₃).1,
    (of_table_finite_of_rows c x A₂ 6 _ hA₂).trans (two_values e (ofTable c x)).1,
    (of_table_twoP c x P₂ hP₂).1]
  have hgrid := integer_grid_three e (ofTable c x)
  unfold oneP at hgrid
  linear_combination hgrid

/-- Embedded iPRA derivations of the characteristic-three Frobenius reduction
`(A₃, P₃, B₃) ≡ (x⁹, 1, 1)` on coded divided-power tables when `3 = 0` and `a² = 0`. -/
theorem three_reduction_derivation (x A₃ P₃ B₃ : PTm n) (e : Carrier c)
    (h3 : (3 : Carrier c) = 0) (he : e ^ 2 = 0)
    (hA₃ : ∀ j, j ≤ 16 → rowValue c A₃ j = threeRowA e j)
    (hP₃ : ∀ j, j ≤ 4 → rowValue c P₃ j = threeRowP e j)
    (hB₃ : ∀ j, j ≤ 16 → rowValue c B₃ j = threeRowB e j) :
    let EA := evalTable c.q c.F c.R c.S (num 16) (succ c.N) x A₃
    let EP := evalTable c.q c.F c.R c.S (num 4) (succ c.N) x P₃
    let EB := evalTable c.q c.F c.R c.S (num 16) (succ c.N) x B₃
    (Γ ⊢[PRAAx] reduceTable c EA ≐
      reduceTable c (tablePower c.q c.F c.R c.S (succ c.N) x (num 9))) ∧
    (Γ ⊢[PRAAx] reduceTable c EP ≐ reduceTable c (jetUnit c.q c.F c.R c.S c.N)) ∧
    (Γ ⊢[PRAAx] reduceTable c EB ≐ reduceTable c (jetUnit c.q c.F c.R c.S c.N)) := by
  intro EA EP EB
  obtain ⟨rA, rP, rB, _⟩ := three_reduction e (ofTable c x) h3 he
  obtain ⟨vA, vB, _⟩ := three_values e (ofTable c x)
  dsimp only at vA vB
  refine ⟨(of_table_eq c).1 ?_, (of_table_eq c).1 ?_, (of_table_eq c).1 ?_⟩
  · rw [of_table_finite_of_rows c x A₃ 16 _ hA₃, vA, rA, of_table_power_num]
  · rw [(of_table_threeP c x P₃ e hP₃).1, rP, of_table_one]
  · rw [of_table_finite_of_rows c x B₃ 16 _ hB₃, vB, rB, of_table_one]

#print axioms of_table_twoP
#print axioms two_certificate
#print axioms two_theta_test
#print axioms of_table_threeP
#print axioms three_certificate
#print axioms three_theta_test
#print axioms integer_grid_three_derivation
#print axioms three_reduction_derivation

end TableRing
end LeanProofs.IPRA.Algebra.DividedPowers
