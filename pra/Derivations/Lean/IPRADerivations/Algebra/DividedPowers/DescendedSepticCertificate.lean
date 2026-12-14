import IPRADerivations.Algebra.DividedPowers.DescendedSepticMap
import IPRADerivations.Algebra.DividedPowers.TableFinite
import IPRADerivations.Algebra.DividedPowers.CurvePolynomialCertificate

/-! # Coefficient rows for the descended degree-seven map

Read A, B and C through the same degree twelve. Padding A and B by
zero allows all three derivatives to use the same bound eleven. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers

namespace RationalMap

variable {R : Type*} [CommRing R]

def descendedRowA (w : R) : ℕ → R
  | 1 => -7
  | 2 => -14
  | 3 => 14 * w - 21
  | 4 => 18 * w - 16
  | 5 => 11 * w + 5
  | 6 => 2 * w + 6
  | 7 => 1
  | _ => 0

def descendedRowB (w : R) : ℕ → R
  | 0 => 1
  | 1 => 2 * w + 6
  | 2 => 11 * w + 5
  | 3 => 18 * w - 16
  | 4 => 14 * w - 21
  | 5 => -14
  | 6 => -7
  | _ => 0

def descendedRowC (w : R) : ℕ → R
  | 0 | 12 => 2 * w - 1
  | 1 | 11 => 8 * w - 4
  | 2 | 10 => 19 * w + 36
  | 3 | 9 => 120 * w + 172
  | 4 | 8 => 312 * w + 309
  | 5 | 7 => 412 * w + 304
  | 6 => 369 * w + 302
  | _ => 0

open TableRing (finiteValue)

theorem descended_values (w x : R) :
    let f (r : ℕ → R) := finiteValue r x 12
    let g (r : ℕ → R) := finiteValue (fun j => ((j : R) + 1) * r (j + 1)) x 11
    f (descendedRowA w) = descendedA w x ∧ f (descendedRowB w) = descendedB w x ∧
    f (descendedRowC w) = descendedC w x ∧ g (descendedRowA w) = descendedAx w x ∧
    g (descendedRowB w) = descendedBx w x ∧ g (descendedRowC w) = descendedCx w x := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    norm_num [finiteValue, descendedRowA, descendedRowB, descendedRowC, descendedA, descendedB, descendedC,
      descendedAx, descendedBx, descendedCx] <;> ring

#print axioms descended_values

end RationalMap

namespace TableRing

open_ipra
open LeanProofs.IPRA.PTm (num)
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence)
open RationalMap

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)} (c : TableContext Γ)

theorem descended_certificate (a b z A B C : PTm n) (w : Carrier c)
    (hw : w ^ 2 + 2 = w)
    (ha : ofTable c (jetConst c.q c.F c.N a) ^ 2 = 6 + 3 * w)
    (hz : ofTable c (jetConst c.q c.F c.N z) = 2 * w - 1)
    (hA : ∀ j, j ≤ 12 → rowValue c A j = descendedRowA w j)
    (hB : ∀ j, j ≤ 12 → rowValue c B j = descendedRowB w j)
    (hC : ∀ j, j ≤ 12 → rowValue c C j = descendedRowC w j) :
    curvePolynomialCertificate c a b z (num 11) A B C := by
  let H := curveHistory c.q c.F c.R c.S a b c.N
  let x := sequence readX (succ c.N) H
  obtain ⟨vA, vB, vC, dA, dB, dC⟩ := descended_values w (ofTable c x)
  unfold curvePolynomialCertificate
  dsimp only at vA vB vC dA dB dC ⊢
  rw [of_table_const_long c _ a (le_succ_self _), hz,
    of_table_finite_derivative_of_rows c x A 11 _ hA, of_table_finite_derivative_of_rows c x B 11 _ hB,
    of_table_finite_derivative_of_rows c x C 11 _ hC, show succ (num 11 : PTm n) = num 12 from rfl,
    of_table_finite_of_rows c x A 12 _ hA, of_table_finite_of_rows c x B 12 _ hB,
    of_table_finite_of_rows c x C 12 _ hC, vA, vB, vC, dA, dB, dC]
  exact ⟨descended_X w _ hw, descended_V _ w _ hw ha⟩

#print axioms descended_certificate

end TableRing
end LeanProofs.IPRA.Algebra.DividedPowers
