import IPRADerivations.Algebra.DividedPowers.SepticThetaTest
import IPRADerivations.Algebra.DividedPowers.DescendedSepticCertificate
import IPRADerivations.Algebra.DividedPowers.DescendedSepticThetaValues

/-! # A theta certificate on the descended degree-seven curve

The stored coefficient b and the correction e satisfy
14b + e = 6 + 2w. At the ramified prime one can take b = 0 and
e = 6 + 2w without dividing by 7. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence)
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

open RationalMap
open LeanProofs.IPRA.PTm (num)

variable [ModularCoefficients] (c : TableContext Γ)

theorem descended_theta_test (a b z A B C P : PTm n) (w e : Carrier c)
    (hw : w ^ 2 + 2 = w)
    (ha : ofTable c (jetConst c.q c.F c.N a) ^ 2 = 6 + 3 * w)
    (hz : ofTable c (jetConst c.q c.F c.N z) = 2 * w - 1)
    (he : 14 * ofTable c (jetConst c.q c.F c.N b) + e = 6 + 2 * w)
    (iA : Γ ⊢[PRAAx] entry A zero ≐ coeffZero c.q c.F)
    (iB : Γ ⊢[PRAAx] entry B zero ≐ coeffUnit c.q c.F c.R c.S)
    (hA : ∀ j, j ≤ 12 → rowValue c A j = descendedRowA w j)
    (hB : ∀ j, j ≤ 12 → rowValue c B j = descendedRowB w j)
    (hC : ∀ j, j ≤ 12 → rowValue c C j = descendedRowC w j)
    (hP : ∀ j, j ≤ 3 → rowValue c P j = descendedRowP w j) :
    curveThetaTest c a b z (num 7) one P e := by
  let H := curveHistory c.q c.F c.R c.S a b c.N
  let x := sequence readX (succ c.N) H
  have cert := descended_certificate c a b z A B C w hw ha hz hA hB hC
  refine curve_theta_of_map c a b z _ _ A B C _ P e iA iB cert ?_
  obtain ⟨vA, vB, _⟩ := descended_values w (ofTable c x)
  obtain ⟨vP, dP, ddP⟩ := of_table_descendedP c x P w hP
  dsimp only at vA vB vP dP ddP ⊢
  rw [show succ (num 2 : PTm n) = num 3 from rfl] at dP ddP
  rw [show succ (num 1 : PTm n) = num 2 from rfl] at ddP
  rw [hz, theta_exponent_num, show succ (num 11 : PTm n) = num 12 from rfl,
    of_table_finite_of_rows c x A 12 _ hA, of_table_finite_of_rows c x B 12 _ hB,
    vA, vB, show (one : PTm n) = num 1 from rfl,
    show succ (num 1 : PTm n) = num 2 from rfl,
    show succ (num 2 : PTm n) = num 3 from rfl, vP, dP, ddP]
  refine ⟨descended_B_square _ _ hw, (descended_theta _ w _ hw ha).trans ?_⟩
  rw [descended_speed_square w hw]
  norm_num
  linear_combination -(descendedP w (ofTable c x)) ^ 2 * he

#print axioms descended_theta_test

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
