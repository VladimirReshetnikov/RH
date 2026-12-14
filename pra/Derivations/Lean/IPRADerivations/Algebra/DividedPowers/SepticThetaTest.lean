import IPRADerivations.Algebra.DividedPowers.ThetaRationalMap
import IPRADerivations.Algebra.DividedPowers.SepticCertificate
import IPRADerivations.Algebra.DividedPowers.SepticThetaValues

/-! # A theta certificate at discriminant −7

The sum of the contributions from the stored coefficient b and
the correction e must be 4k. Choosing b = 0 still gives a test
at primes dividing 7, since no division by k is required. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded)
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

open RationalMap
open LeanProofs.IPRA.PTm (num)

variable [ModularCoefficients] (c : TableContext Γ)

theorem theta_exponent_num (j : ℕ) :
    ofTable c (thetaExponent c (num j)) = j := by
  induction j with
  | zero => exact (theta_exponent_zero c).trans (Nat.cast_zero.symm)
  | succ j ih => rw [num, theta_exponent_succ, ih, Nat.cast_succ]

theorem septic_theta_test (a b z A B C P : PTm n) (i k e : Carrier c)
    (hi : i ^ 2 = -1) (hk : k ^ 2 = 7)
    (ha : ofTable c (jetConst c.q c.F c.N a) ^ 2 = 3 * k)
    (hz : ofTable c (jetConst c.q c.F c.N z) = i * k)
    (he : 14 * ofTable c (jetConst c.q c.F c.N b) + e = 4 * k)
    (iA : Γ ⊢[PRAAx] entry A zero ≐ coeffZero c.q c.F)
    (iB : Γ ⊢[PRAAx] entry B zero ≐ coeffUnit c.q c.F c.R c.S)
    (hA : ∀ j, j ≤ 12 → rowValue c A j = septicRowA k j)
    (hB : ∀ j, j ≤ 12 → rowValue c B j = septicRowB k j)
    (hC : ∀ j, j ≤ 12 → rowValue c C j = septicRowC i k j)
    (hP : ∀ j, j ≤ 3 → rowValue c P j = septicRowP k j) :
    curveThetaTest c a b z (num 7) one P e := by
  let H := curveHistory c.q c.F c.R c.S a b c.N
  let x := sequence readX (succ c.N) H
  have cert := septic_certificate c a b z A B C i k hi hk ha hz hA hB hC
  refine curve_theta_of_map c a b z _ _ A B C _ P e iA iB cert ?_
  obtain ⟨vA, vB, _⟩ := septic_values i k (ofTable c x)
  obtain ⟨vP, dP, ddP⟩ := of_table_septicP c x P k hP
  dsimp only at vA vB vP dP ddP ⊢
  rw [show succ (num 2 : PTm n) = num 3 from rfl] at dP ddP
  rw [show succ (num 1 : PTm n) = num 2 from rfl] at ddP
  rw [hz, theta_exponent_num, show succ (num 11 : PTm n) = num 12 from rfl,
    of_table_finite_of_rows c x A 12 _ hA, of_table_finite_of_rows c x B 12 _ hB,
    vA, vB, show (one : PTm n) = num 1 from rfl,
    show succ (num 1 : PTm n) = num 2 from rfl,
    show succ (num 2 : PTm n) = num 3 from rfl, vP, dP, ddP]
  refine ⟨septic_B_square _ _ hk, (septic_theta _ i k _ hi hk ha).trans ?_⟩
  rw [_root_.mul_pow, hi, hk]
  norm_num
  linear_combination -(septicP k (ofTable c x)) ^ 2 * he

#print axioms theta_exponent_num
#print axioms septic_theta_test

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
