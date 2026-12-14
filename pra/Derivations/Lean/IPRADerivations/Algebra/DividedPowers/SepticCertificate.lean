import IPRADerivations.Algebra.DividedPowers.SepticMap
import IPRADerivations.Algebra.DividedPowers.TableFinite
import IPRADerivations.Algebra.DividedPowers.CurvePolynomialCertificate

/-! # The degree-seven certificate from coefficient rows

Read A, B and C through the same degree twelve. Padding A and B by
zero allows all three derivatives to use the same bound eleven. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers

namespace RationalMap

variable {R : Type*} [CommRing R]

def septicRowA (k : R) : ℕ → R
  | 1 => -7
  | 2 => -(14 * k)
  | 3 => -77
  | 4 => -(30 * k)
  | 5 => -42
  | 6 => -(4 * k)
  | 7 => -1
  | _ => 0

def septicRowB (k : R) : ℕ → R
  | 0 => 1
  | 1 => 4 * k
  | 2 => 42
  | 3 => 30 * k
  | 4 => 77
  | 5 => 14 * k
  | 6 => 7
  | _ => 0

def septicRowC (i k : R) (j : ℕ) : R :=
  i * match j with
    | 0 | 12 => k
    | 1 | 11 => 28
    | 2 | 10 => 47 * k
    | 3 | 9 => 316
    | 4 | 8 => 201 * k
    | 5 | 7 => 668
    | 6 => 267 * k
    | _ => 0

open TableRing (finiteValue)

theorem septic_values (i k x : R) :
    let f (r : ℕ → R) := finiteValue r x 12
    let g (r : ℕ → R) := finiteValue (fun j => ((j : R) + 1) * r (j + 1)) x 11
    f (septicRowA k) = septicA k x ∧ f (septicRowB k) = septicB k x ∧
    f (septicRowC i k) = septicC i k x ∧ g (septicRowA k) = septicAx k x ∧
    g (septicRowB k) = septicBx k x ∧ g (septicRowC i k) = septicCx i k x := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    norm_num [finiteValue, septicRowA, septicRowB, septicRowC, septicA, septicB, septicC,
      septicAx, septicBx, septicCx] <;> ring

#print axioms septic_values

end RationalMap

namespace TableRing

open_ipra
open LeanProofs.IPRA.PTm (num)
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence)
open RationalMap

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)} (c : TableContext Γ)

theorem septic_certificate (a b z A B C : PTm n) (i k : Carrier c)
    (hi : i ^ 2 = -1) (hk : k ^ 2 = 7)
    (ha : ofTable c (jetConst c.q c.F c.N a) ^ 2 = 3 * k)
    (hz : ofTable c (jetConst c.q c.F c.N z) = i * k)
    (hA : ∀ j, j ≤ 12 → rowValue c A j = septicRowA k j)
    (hB : ∀ j, j ≤ 12 → rowValue c B j = septicRowB k j)
    (hC : ∀ j, j ≤ 12 → rowValue c C j = septicRowC i k j) :
    curvePolynomialCertificate c a b z (num 11) A B C := by
  let H := curveHistory c.q c.F c.R c.S a b c.N
  let x := sequence readX (succ c.N) H
  obtain ⟨vA, vB, vC, dA, dB, dC⟩ := septic_values i k (ofTable c x)
  unfold curvePolynomialCertificate
  dsimp only at vA vB vC dA dB dC ⊢
  rw [of_table_const_long c _ a (le_succ_self _), hz,
    of_table_finite_derivative_of_rows c x A 11 _ hA, of_table_finite_derivative_of_rows c x B 11 _ hB,
    of_table_finite_derivative_of_rows c x C 11 _ hC, show succ (num 11 : PTm n) = num 12 from rfl,
    of_table_finite_of_rows c x A 12 _ hA, of_table_finite_of_rows c x B 12 _ hB,
    of_table_finite_of_rows c x C 12 _ hC, vA, vB, vC, dA, dB, dC]
  exact ⟨septic_X i k _ hi hk, septic_V _ i k _ hk ha⟩

#print axioms septic_certificate

end TableRing
end LeanProofs.IPRA.Algebra.DividedPowers
