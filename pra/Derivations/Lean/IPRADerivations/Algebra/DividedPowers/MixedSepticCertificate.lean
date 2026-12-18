import IPRADerivations.Algebra.DividedPowers.MixedSepticSeeds
import IPRADerivations.Algebra.DividedPowers.SepticThetaTest

/-! # Divided-power table certificates and iPRA derivations for the mixed septic CM seeds

Instantiate the rational-map, theta, composition, and numerical Euler-grid
identities of `MixedSepticSeeds` inside the embedded iPRA divided-power ring
`TableRing.Carrier c`, producing `curvePolynomialCertificate` and `curveThetaTest`
for `ω = (1 + τ)/2` (norm `2`), `1 + τ = 2 ω` (norm `8`), and `2 + τ = 1 + 2 ω`
(norm `11`), together with `Γ ⊢[PRAAx]` table derivations of the composition
factorization `P_{1+τ} + A_ω² = B_ω²` and the numerical Euler grid step
`P_{2+τ} P_τ + x A_{1+τ} = P_{1+τ}²`. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers

namespace RationalMap

variable {R : Type*} [CommRing R]

/-! ## Coefficient rows for `ω = (1 + τ)/2` (norm `2`) -/

def quadRowP (i ω : R) : ℕ → R
  | 0 => 1
  | 1 => -i * ω
  | _ => 0

def quadRowA (i ω : R) : ℕ → R
  | 1 => ω - 2
  | 2 => i * (ω + 1)
  | _ => 0

def quadRowB (i ω : R) : ℕ → R
  | 0 => 1
  | 1 => -2 * i * ω
  | 2 => 2 - ω
  | _ => 0

def quadRowC (i ω : R) : ℕ → R
  | 0 | 2 => ω
  | 1 => i * (3 - ω)
  | _ => 0

/-! ## Coefficient rows for `1 + τ = 2 ω` (norm `8`) -/

def mixedRowP (i ω : R) : ℕ → R
  | 0 | 4 => 1
  | 1 | 3 => -4 * i * ω
  | 2 => 10 - 3 * ω
  | _ => 0

def mixedRowA (i ω : R) : ℕ → R
  | 1 | 7 => -8 + 4 * ω
  | 2 | 6 => 22 * i + 25 * i * ω
  | 3 | 5 => -112 + 68 * ω
  | 4 => 83 * i + 77 * i * ω
  | _ => 0

def mixedRowB (i ω : R) : ℕ → R
  | 0 | 8 => 1
  | 1 | 7 => -8 * i * ω
  | 2 | 6 => 52 - 22 * ω
  | 3 | 5 => -48 * i - 64 * i * ω
  | 4 => 148 - 83 * ω
  | _ => 0

def mixedRowC (i ω : R) : ℕ → R
  | 0 => 2 * ω
  | 1 => 36 * i - 11 * i * ω
  | 2 => 18 + 124 * ω
  | 3 => 621 * i - 179 * i * ω
  | 4 => 6 + 846 * ω
  | 5 => 1710 * i - 374 * i * ω
  | 6 => -108 + 876 * ω
  | 8 => 108 - 876 * ω
  | 9 => -1710 * i + 374 * i * ω
  | 10 => -6 - 846 * ω
  | 11 => -621 * i + 179 * i * ω
  | 12 => -18 - 124 * ω
  | 13 => -36 * i + 11 * i * ω
  | 14 => -2 * ω
  | _ => 0

/-! ## Coefficient rows for `2 + τ = 1 + 2 ω` (norm `11`) -/

def elevenRowP (i ω : R) : ℕ → R
  | 0 => 1
  | 1 => -2 * i - 4 * i * ω
  | 2 => 17 - 10 * ω
  | 3 => -11 * i - 11 * i * ω
  | 4 => 13 - 7 * ω
  | 5 => -i - 2 * i * ω
  | _ => 0

def elevenRowA (i ω : R) : ℕ → R
  | 1 => -7 + 8 * ω
  | 2 => 82 * i + 10 * i * ω
  | 3 => -137 + 243 * ω
  | 4 => 708 * i - 14 * i * ω
  | 5 => -311 + 753 * ω
  | 6 => 980 * i - 42 * i * ω
  | 7 => -247 + 474 * ω
  | 8 => 250 * i + 38 * i * ω
  | 9 => -62 + 52 * ω
  | 10 => 4 * i + 8 * i * ω
  | 11 => -1
  | _ => 0

def elevenRowB (i ω : R) : ℕ → R
  | 0 => 1
  | 1 => -4 * i - 8 * i * ω
  | 2 => 62 - 52 * ω
  | 3 => -250 * i - 38 * i * ω
  | 4 => 247 - 474 * ω
  | 5 => -980 * i + 42 * i * ω
  | 6 => 311 - 753 * ω
  | 7 => -708 * i + 14 * i * ω
  | 8 => 137 - 243 * ω
  | 9 => -82 * i - 10 * i * ω
  | 10 => 7 - 8 * ω
  | _ => 0

def elevenRowC (i ω : R) : ℕ → R
  | 0 | 20 => 1 + 2 * ω
  | 1 | 19 => 52 * i - 28 * i * ω
  | 2 | 18 => 211 + 213 * ω
  | 3 | 17 => 2044 * i - 1236 * i * ω
  | 4 | 16 => 3498 + 4103 * ω
  | 5 | 15 => 21052 * i - 9664 * i * ω
  | 6 | 14 => 4689 + 29446 * ω
  | 7 | 13 => 82300 * i - 12080 * i * ω
  | 8 | 12 => -50085 + 92779 * ω
  | 9 | 11 => 151596 * i + 23008 * i * ω
  | 10 => -110935 + 135528 * ω
  | _ => 0

open TableRing (finiteValue)

theorem quad_values (i ω x : R) :
    let f (r : ℕ → R) := finiteValue r x 2
    let g (r : ℕ → R) := finiteValue (fun j => ((j : R) + 1) * r (j + 1)) x 1
    f (quadRowA i ω) = quadA i ω x ∧ f (quadRowB i ω) = quadB i ω x ∧
    f (quadRowC i ω) = quadC i ω x ∧ g (quadRowA i ω) = quadAx i ω x ∧
    g (quadRowB i ω) = quadBx i ω x ∧ g (quadRowC i ω) = quadCx i ω x := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    (norm_num [finiteValue, quadRowA, quadRowB, quadRowC, quadA, quadB, quadC,
      quadAx, quadBx, quadCx]; try ring)

theorem mixed_values (i ω x : R) :
    let f (r : ℕ → R) := finiteValue r x 14
    let g (r : ℕ → R) := finiteValue (fun j => ((j : R) + 1) * r (j + 1)) x 13
    f (mixedRowA i ω) = mixedA i ω x ∧ f (mixedRowB i ω) = mixedB i ω x ∧
    f (mixedRowC i ω) = mixedC i ω x ∧ g (mixedRowA i ω) = mixedAx i ω x ∧
    g (mixedRowB i ω) = mixedBx i ω x ∧ g (mixedRowC i ω) = mixedCx i ω x := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    (norm_num [finiteValue, mixedRowA, mixedRowB, mixedRowC, mixedA, mixedB, mixedC,
      mixedAx, mixedBx, mixedCx]; try ring)

theorem eleven_values (i ω x : R) :
    let f (r : ℕ → R) := finiteValue r x 20
    let g (r : ℕ → R) := finiteValue (fun j => ((j : R) + 1) * r (j + 1)) x 19
    f (elevenRowA i ω) = elevenA i ω x ∧ f (elevenRowB i ω) = elevenB i ω x ∧
    f (elevenRowC i ω) = elevenC i ω x ∧ g (elevenRowA i ω) = elevenAx i ω x ∧
    g (elevenRowB i ω) = elevenBx i ω x ∧ g (elevenRowC i ω) = elevenCx i ω x := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    (norm_num [finiteValue, elevenRowA, elevenRowB, elevenRowC, elevenA, elevenB, elevenC,
      elevenAx, elevenBx, elevenCx]; try ring)

#print axioms quad_values
#print axioms mixed_values
#print axioms eleven_values

end RationalMap

namespace TableRing

open_ipra
open LeanProofs.IPRA.PTm (num)
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence)
open Coefficients
open RationalMap

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)} (c : TableContext Γ)

/-! ## Theta certificate for `ω = (1 + τ)/2` -/

theorem of_table_quadP (x P : PTm n) (i ω : Carrier c)
    (hP : ∀ j, j ≤ 2 → rowValue c P j = quadRowP i ω j) :
    let Px := polyDerivative c.q c.F (succ (num 1)) P
    let Pxx := polyDerivative c.q c.F (succ (num 0)) Px
    ofTable c (evalTable c.q c.F c.R c.S (num 2) (succ c.N) x P) = quadP i ω (ofTable c x) ∧
    ofTable c (evalTable c.q c.F c.R c.S (num 1) (succ c.N) x Px) = quadPx i ω ∧
    ofTable c (evalTable c.q c.F c.R c.S (num 0) (succ c.N) x Pxx) = quadPxx := by
  refine ⟨(of_table_finite_of_rows c x P 2 _ hP).trans ?_,
    (of_table_finite_derivative_of_rows c x P 1 _ hP).trans ?_,
    (of_table_finite_second_derivative_of_rows c x P 0 _ hP).trans ?_⟩
  all_goals
    (norm_num [finiteValue, quadRowP, quadP, quadPx, quadPxx]; try ring)

theorem quad_rows_certificate (a b z A B C : PTm n) (i ω : Carrier c)
    (hi : i ^ 2 = -1) (hw : ω ^ 2 = ω - 2)
    (ha : ofTable c (jetConst c.q c.F c.N a) ^ 2 = -3 * i * (2 * ω - 1))
    (hz : ofTable c (jetConst c.q c.F c.N z) = ω)
    (hA : ∀ j, j ≤ 2 → rowValue c A j = quadRowA i ω j)
    (hB : ∀ j, j ≤ 2 → rowValue c B j = quadRowB i ω j)
    (hC : ∀ j, j ≤ 2 → rowValue c C j = quadRowC i ω j) :
    curvePolynomialCertificate c a b z (num 1) A B C := by
  let H := curveHistory c.q c.F c.R c.S a b c.N
  let x := sequence readX (succ c.N) H
  obtain ⟨vA, vB, vC, dA, dB, dC⟩ := quad_values i ω (ofTable c x)
  unfold curvePolynomialCertificate
  dsimp only at vA vB vC dA dB dC ⊢
  rw [of_table_const_long c _ a (le_succ_self _), hz,
    of_table_finite_derivative_of_rows c x A 1 _ hA,
    of_table_finite_derivative_of_rows c x B 1 _ hB,
    of_table_finite_derivative_of_rows c x C 1 _ hC,
    show succ (num 1 : PTm n) = num 2 from rfl,
    of_table_finite_of_rows c x A 2 _ hA,
    of_table_finite_of_rows c x B 2 _ hB,
    of_table_finite_of_rows c x C 2 _ hC, vA, vB, vC, dA, dB, dC]
  exact ⟨quadratic_X i ω _ hi hw, quadratic_V _ i ω _ hi hw ha⟩

theorem quadratic_theta_test (a b z A B C P : PTm n) (i ω e : Carrier c)
    (hi : i ^ 2 = -1) (hw : ω ^ 2 = ω - 2)
    (ha : ofTable c (jetConst c.q c.F c.N a) ^ 2 = -3 * i * (2 * ω - 1))
    (hz : ofTable c (jetConst c.q c.F c.N z) = ω)
    (he : (4 - ω) * ofTable c (jetConst c.q c.F c.N b) + e = -2 * i * ω)
    (iA : Γ ⊢[PRAAx] entry A zero ≐ coeffZero c.q c.F)
    (iB : Γ ⊢[PRAAx] entry B zero ≐ coeffUnit c.q c.F c.R c.S)
    (hA : ∀ j, j ≤ 2 → rowValue c A j = quadRowA i ω j)
    (hB : ∀ j, j ≤ 2 → rowValue c B j = quadRowB i ω j)
    (hC : ∀ j, j ≤ 2 → rowValue c C j = quadRowC i ω j)
    (hP : ∀ j, j ≤ 2 → rowValue c P j = quadRowP i ω j) :
    curveThetaTest c a b z (num 2) (num 0) P e := by
  let H := curveHistory c.q c.F c.R c.S a b c.N
  let x := sequence readX (succ c.N) H
  have cert := quad_rows_certificate c a b z A B C i ω hi hw ha hz hA hB hC
  refine curve_theta_of_map c a b z _ _ A B C _ P e iA iB cert ?_
  obtain ⟨vA, vB, _⟩ := quad_values i ω (ofTable c x)
  obtain ⟨vP, dP, ddP⟩ := of_table_quadP c x P i ω hP
  dsimp only at vA vB vP dP ddP ⊢
  rw [show succ (num 1 : PTm n) = num 2 from rfl] at dP ddP
  rw [show succ (num 0 : PTm n) = num 1 from rfl] at ddP
  rw [hz, theta_exponent_num, show succ (num 1 : PTm n) = num 2 from rfl,
    of_table_finite_of_rows c x A 2 _ hA, of_table_finite_of_rows c x B 2 _ hB,
    vA, vB, show succ (num 0 : PTm n) = num 1 from rfl,
    show succ (num 1 : PTm n) = num 2 from rfl, vP, dP, ddP]
  refine ⟨quad_B_square i ω _ hi hw, (quadratic_theta _ i ω _ hi hw ha).trans ?_⟩
  have hw' : (2 : Carrier c) - ω ^ 2 = 4 - ω := by
    rw [hw]
    ring
  rw [Nat.cast_ofNat, hw']
  linear_combination -(quadP i ω (ofTable c x)) ^ 2 * he

/-! ## Map and theta certificates for `1 + τ = 2 ω` -/

theorem of_table_mixedP (x P : PTm n) (i ω : Carrier c)
    (hP : ∀ j, j ≤ 4 → rowValue c P j = mixedRowP i ω j) :
    let Px := polyDerivative c.q c.F (succ (num 3)) P
    let Pxx := polyDerivative c.q c.F (succ (num 2)) Px
    ofTable c (evalTable c.q c.F c.R c.S (num 4) (succ c.N) x P) = mixedP i ω (ofTable c x) ∧
    ofTable c (evalTable c.q c.F c.R c.S (num 3) (succ c.N) x Px) = mixedPx i ω (ofTable c x) ∧
    ofTable c (evalTable c.q c.F c.R c.S (num 2) (succ c.N) x Pxx) = mixedPxx i ω (ofTable c x) := by
  refine ⟨(of_table_finite_of_rows c x P 4 _ hP).trans ?_,
    (of_table_finite_derivative_of_rows c x P 3 _ hP).trans ?_,
    (of_table_finite_second_derivative_of_rows c x P 2 _ hP).trans ?_⟩
  all_goals
    (norm_num [finiteValue, mixedRowP, mixedP, mixedPx, mixedPxx]; try ring)

theorem mixed_certificate (a b z A B C : PTm n) (i ω : Carrier c)
    (hi : i ^ 2 = -1) (hw : ω ^ 2 = ω - 2)
    (ha : ofTable c (jetConst c.q c.F c.N a) ^ 2 = -3 * i * (2 * ω - 1))
    (hz : ofTable c (jetConst c.q c.F c.N z) = 2 * ω)
    (hA : ∀ j, j ≤ 14 → rowValue c A j = mixedRowA i ω j)
    (hB : ∀ j, j ≤ 14 → rowValue c B j = mixedRowB i ω j)
    (hC : ∀ j, j ≤ 14 → rowValue c C j = mixedRowC i ω j) :
    curvePolynomialCertificate c a b z (num 13) A B C := by
  let H := curveHistory c.q c.F c.R c.S a b c.N
  let x := sequence readX (succ c.N) H
  obtain ⟨vA, vB, vC, dA, dB, dC⟩ := mixed_values i ω (ofTable c x)
  unfold curvePolynomialCertificate
  dsimp only at vA vB vC dA dB dC ⊢
  rw [of_table_const_long c _ a (le_succ_self _), hz,
    of_table_finite_derivative_of_rows c x A 13 _ hA,
    of_table_finite_derivative_of_rows c x B 13 _ hB,
    of_table_finite_derivative_of_rows c x C 13 _ hC,
    show succ (num 13 : PTm n) = num 14 from rfl,
    of_table_finite_of_rows c x A 14 _ hA,
    of_table_finite_of_rows c x B 14 _ hB,
    of_table_finite_of_rows c x C 14 _ hC, vA, vB, vC, dA, dB, dC]
  exact ⟨mixed_X i ω _ hi hw, mixed_V _ i ω _ hi hw ha⟩

theorem mixed_theta_test (a b z A B C P : PTm n) (i ω e : Carrier c)
    (hi : i ^ 2 = -1) (hw : ω ^ 2 = ω - 2)
    (ha : ofTable c (jetConst c.q c.F c.N a) ^ 2 = -3 * i * (2 * ω - 1))
    (hz : ofTable c (jetConst c.q c.F c.N z) = 2 * ω)
    (he : (16 - 4 * ω) * ofTable c (jetConst c.q c.F c.N b) + e = -8 * i * ω)
    (iA : Γ ⊢[PRAAx] entry A zero ≐ coeffZero c.q c.F)
    (iB : Γ ⊢[PRAAx] entry B zero ≐ coeffUnit c.q c.F c.R c.S)
    (hA : ∀ j, j ≤ 14 → rowValue c A j = mixedRowA i ω j)
    (hB : ∀ j, j ≤ 14 → rowValue c B j = mixedRowB i ω j)
    (hC : ∀ j, j ≤ 14 → rowValue c C j = mixedRowC i ω j)
    (hP : ∀ j, j ≤ 4 → rowValue c P j = mixedRowP i ω j) :
    curveThetaTest c a b z (num 8) (num 2) P e := by
  let H := curveHistory c.q c.F c.R c.S a b c.N
  let x := sequence readX (succ c.N) H
  have cert := mixed_certificate c a b z A B C i ω hi hw ha hz hA hB hC
  refine curve_theta_of_map c a b z _ _ A B C _ P e iA iB cert ?_
  obtain ⟨vA, vB, _⟩ := mixed_values i ω (ofTable c x)
  obtain ⟨vP, dP, ddP⟩ := of_table_mixedP c x P i ω hP
  dsimp only at vA vB vP dP ddP ⊢
  rw [show succ (num 3 : PTm n) = num 4 from rfl] at dP ddP
  rw [show succ (num 2 : PTm n) = num 3 from rfl] at ddP
  rw [hz, theta_exponent_num, show succ (num 13 : PTm n) = num 14 from rfl,
    of_table_finite_of_rows c x A 14 _ hA, of_table_finite_of_rows c x B 14 _ hB,
    vA, vB, show succ (num 2 : PTm n) = num 3 from rfl,
    show succ (num 3 : PTm n) = num 4 from rfl, vP, dP, ddP]
  refine ⟨mixed_B_square i ω _ hi hw, (mixed_theta _ i ω _ hi hw ha).trans ?_⟩
  have hw' : (8 : Carrier c) - (2 * ω) ^ 2 = 16 - 4 * ω := by
    calc (8 : Carrier c) - (2 * ω) ^ 2 = 8 - 4 * ω ^ 2 := by ring
      _ = 8 - 4 * (ω - 2) := by rw [hw]
      _ = 16 - 4 * ω := by ring
  rw [Nat.cast_ofNat, hw']
  linear_combination -(mixedP i ω (ofTable c x)) ^ 2 * he

/-! ## Map and theta certificates for `2 + τ = 1 + 2 ω` -/

theorem of_table_elevenP (x P : PTm n) (i ω : Carrier c)
    (hP : ∀ j, j ≤ 5 → rowValue c P j = elevenRowP i ω j) :
    let Px := polyDerivative c.q c.F (succ (num 4)) P
    let Pxx := polyDerivative c.q c.F (succ (num 3)) Px
    ofTable c (evalTable c.q c.F c.R c.S (num 5) (succ c.N) x P) = elevenP i ω (ofTable c x) ∧
    ofTable c (evalTable c.q c.F c.R c.S (num 4) (succ c.N) x Px) = elevenPx i ω (ofTable c x) ∧
    ofTable c (evalTable c.q c.F c.R c.S (num 3) (succ c.N) x Pxx) = elevenPxx i ω (ofTable c x) := by
  refine ⟨(of_table_finite_of_rows c x P 5 _ hP).trans ?_,
    (of_table_finite_derivative_of_rows c x P 4 _ hP).trans ?_,
    (of_table_finite_second_derivative_of_rows c x P 3 _ hP).trans ?_⟩
  all_goals
    (norm_num [finiteValue, elevenRowP, elevenP, elevenPx, elevenPxx]; try ring)

theorem eleven_certificate (a b z A B C : PTm n) (i ω : Carrier c)
    (hi : i ^ 2 = -1) (hw : ω ^ 2 = ω - 2)
    (ha : ofTable c (jetConst c.q c.F c.N a) ^ 2 = -3 * i * (2 * ω - 1))
    (hz : ofTable c (jetConst c.q c.F c.N z) = 1 + 2 * ω)
    (hA : ∀ j, j ≤ 20 → rowValue c A j = elevenRowA i ω j)
    (hB : ∀ j, j ≤ 20 → rowValue c B j = elevenRowB i ω j)
    (hC : ∀ j, j ≤ 20 → rowValue c C j = elevenRowC i ω j) :
    curvePolynomialCertificate c a b z (num 19) A B C := by
  let H := curveHistory c.q c.F c.R c.S a b c.N
  let x := sequence readX (succ c.N) H
  obtain ⟨vA, vB, vC, dA, dB, dC⟩ := eleven_values i ω (ofTable c x)
  unfold curvePolynomialCertificate
  dsimp only at vA vB vC dA dB dC ⊢
  rw [of_table_const_long c _ a (le_succ_self _), hz,
    of_table_finite_derivative_of_rows c x A 19 _ hA,
    of_table_finite_derivative_of_rows c x B 19 _ hB,
    of_table_finite_derivative_of_rows c x C 19 _ hC,
    show succ (num 19 : PTm n) = num 20 from rfl,
    of_table_finite_of_rows c x A 20 _ hA,
    of_table_finite_of_rows c x B 20 _ hB,
    of_table_finite_of_rows c x C 20 _ hC, vA, vB, vC, dA, dB, dC]
  exact ⟨eleven_X i ω _ hi hw, eleven_V _ i ω _ hi hw ha⟩

theorem eleven_theta_test (a b z A B C P : PTm n) (i ω e : Carrier c)
    (hi : i ^ 2 = -1) (hw : ω ^ 2 = ω - 2)
    (ha : ofTable c (jetConst c.q c.F c.N a) ^ 2 = -3 * i * (2 * ω - 1))
    (hz : ofTable c (jetConst c.q c.F c.N z) = 1 + 2 * ω)
    (he : (18 - 8 * ω) * ofTable c (jetConst c.q c.F c.N b) + e = -4 * i - 8 * i * ω)
    (iA : Γ ⊢[PRAAx] entry A zero ≐ coeffZero c.q c.F)
    (iB : Γ ⊢[PRAAx] entry B zero ≐ coeffUnit c.q c.F c.R c.S)
    (hA : ∀ j, j ≤ 20 → rowValue c A j = elevenRowA i ω j)
    (hB : ∀ j, j ≤ 20 → rowValue c B j = elevenRowB i ω j)
    (hC : ∀ j, j ≤ 20 → rowValue c C j = elevenRowC i ω j)
    (hP : ∀ j, j ≤ 5 → rowValue c P j = elevenRowP i ω j) :
    curveThetaTest c a b z (num 11) (num 3) P e := by
  let H := curveHistory c.q c.F c.R c.S a b c.N
  let x := sequence readX (succ c.N) H
  have cert := eleven_certificate c a b z A B C i ω hi hw ha hz hA hB hC
  refine curve_theta_of_map c a b z _ _ A B C _ P e iA iB cert ?_
  obtain ⟨vA, vB, _⟩ := eleven_values i ω (ofTable c x)
  obtain ⟨vP, dP, ddP⟩ := of_table_elevenP c x P i ω hP
  dsimp only at vA vB vP dP ddP ⊢
  rw [show succ (num 4 : PTm n) = num 5 from rfl] at dP ddP
  rw [show succ (num 3 : PTm n) = num 4 from rfl] at ddP
  rw [hz, theta_exponent_num, show succ (num 19 : PTm n) = num 20 from rfl,
    of_table_finite_of_rows c x A 20 _ hA, of_table_finite_of_rows c x B 20 _ hB,
    vA, vB, show succ (num 3 : PTm n) = num 4 from rfl,
    show succ (num 4 : PTm n) = num 5 from rfl, vP, dP, ddP]
  refine ⟨eleven_B_square i ω _ hi hw, (eleven_theta _ i ω _ hi hw ha).trans ?_⟩
  have hw' : (11 : Carrier c) - (1 + 2 * ω) ^ 2 = 18 - 8 * ω := by
    calc (11 : Carrier c) - (1 + 2 * ω) ^ 2 = 10 - 4 * ω - 4 * ω ^ 2 := by ring
      _ = 10 - 4 * ω - 4 * (ω - 2) := by rw [hw]
      _ = 18 - 8 * ω := by ring
  rw [Nat.cast_ofNat, hw']
  linear_combination -(elevenP i ω (ofTable c x)) ^ 2 * he

/-! ## Embedded `Γ ⊢[PRAAx]` derivations of the composition and Euler grid steps -/

/-- Embedded iPRA derivation of `P_{1+τ} + A_ω² = B_ω²` on divided-power tables. -/
theorem mixed_P_from_quad_derivation (x A₂ B₂ P₈ : PTm n) (i ω : Carrier c)
    (hi : i ^ 2 = -1) (hw : ω ^ 2 = ω - 2)
    (hA₂ : ∀ j, j ≤ 2 → rowValue c A₂ j = quadRowA i ω j)
    (hB₂ : ∀ j, j ≤ 2 → rowValue c B₂ j = quadRowB i ω j)
    (hP₈ : ∀ j, j ≤ 4 → rowValue c P₈ j = mixedRowP i ω j) :
    let EA₂ := evalTable c.q c.F c.R c.S (num 2) (succ c.N) x A₂
    let EB₂ := evalTable c.q c.F c.R c.S (num 2) (succ c.N) x B₂
    let E₈ := evalTable c.q c.F c.R c.S (num 4) (succ c.N) x P₈
    Γ ⊢[PRAAx]
      reduceTable c (jetAdd c.q c.F c.N E₈ (tableMul c.q c.F c.R c.S c.N EA₂ EA₂)) ≐
      reduceTable c (tableMul c.q c.F c.R c.S c.N EB₂ EB₂) := by
  intro EA₂ EB₂ E₈
  obtain ⟨vA₂, vB₂, _⟩ := quad_values i ω (ofTable c x)
  dsimp only at vA₂ vB₂
  apply (of_table_eq c).1
  rw [of_table_add, of_table_mul, of_table_mul,
    (of_table_mixedP c x P₈ i ω hP₈).1,
    of_table_finite_of_rows c x A₂ 2 _ hA₂,
    of_table_finite_of_rows c x B₂ 2 _ hB₂, vA₂, vB₂]
  linear_combination mixed_P_from_quad i ω (ofTable c x) hi hw

/-- Embedded iPRA derivation of the numerical Euler grid step
`P_{2+τ} P_τ + x A_{1+τ} = P_{1+τ}²` on divided-power tables in `TableContext Γ`. -/
theorem mixed_septic_euler_grid_derivation (x P₇ P₈ A₈ P₁₁ : PTm n) (i ω : Carrier c)
    (hi : i ^ 2 = -1) (hw : ω ^ 2 = ω - 2)
    (hP₇ : ∀ j, j ≤ 3 → rowValue c P₇ j = septicRowP (septicK i ω) j)
    (hP₈ : ∀ j, j ≤ 4 → rowValue c P₈ j = mixedRowP i ω j)
    (hA₈ : ∀ j, j ≤ 14 → rowValue c A₈ j = mixedRowA i ω j)
    (hP₁₁ : ∀ j, j ≤ 5 → rowValue c P₁₁ j = elevenRowP i ω j) :
    let E₇ := evalTable c.q c.F c.R c.S (num 3) (succ c.N) x P₇
    let E₈ := evalTable c.q c.F c.R c.S (num 4) (succ c.N) x P₈
    let EA₈ := evalTable c.q c.F c.R c.S (num 14) (succ c.N) x A₈
    let E₁₁ := evalTable c.q c.F c.R c.S (num 5) (succ c.N) x P₁₁
    Γ ⊢[PRAAx]
      reduceTable c (jetAdd c.q c.F c.N
        (tableMul c.q c.F c.R c.S c.N E₁₁ E₇)
        (tableMul c.q c.F c.R c.S c.N x EA₈)) ≐
      reduceTable c (tableMul c.q c.F c.R c.S c.N E₈ E₈) := by
  intro E₇ E₈ EA₈ E₁₁
  obtain ⟨vA₈, _⟩ := mixed_values i ω (ofTable c x)
  dsimp only at vA₈
  apply (of_table_eq c).1
  rw [of_table_add, of_table_mul, of_table_mul, of_table_mul,
    (of_table_elevenP c x P₁₁ i ω hP₁₁).1,
    (of_table_septicP c x P₇ (septicK i ω) hP₇).1,
    (of_table_mixedP c x P₈ i ω hP₈).1,
    of_table_finite_of_rows c x A₈ 14 _ hA₈, vA₈]
  linear_combination mixed_septic_euler_grid_step i ω (ofTable c x) hi hw

#print axioms of_table_quadP
#print axioms quad_rows_certificate
#print axioms quadratic_theta_test
#print axioms of_table_mixedP
#print axioms mixed_certificate
#print axioms mixed_theta_test
#print axioms of_table_elevenP
#print axioms eleven_certificate
#print axioms eleven_theta_test
#print axioms mixed_P_from_quad_derivation
#print axioms mixed_septic_euler_grid_derivation

end TableRing
end LeanProofs.IPRA.Algebra.DividedPowers
