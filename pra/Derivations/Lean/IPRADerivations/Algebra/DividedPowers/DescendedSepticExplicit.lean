import IPRADerivations.Algebra.DividedPowers.DescendedSepticTables
import IPRADerivations.Algebra.DividedPowers.DescendedSepticThetaTest

/-! # Degree-seven certificates from one coefficient

The four stored arrays are computed directly from W. The hypotheses
concern just the scalar equations for the curve and its speed. -/

set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open Coefficients

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}
variable (c : TableContext Γ)

open LeanProofs.IPRA.PTm (num)

theorem descended_explicit_certificate (a b z W : PTm n)
    (hw : constantTable c W ^ 2 + 2 = constantTable c W)
    (ha : constantTable c a ^ 2 = 6 + 3 * constantTable c W)
    (hz : constantTable c z = 2 * constantTable c W - 1) :
    curvePolynomialCertificate c a b z (num 11)
      (descendedTableA c.q c.F c.R c.S W)
      (descendedTableB c.q c.F c.R c.S W)
      (descendedTableC c.q c.F c.R c.S W) :=
  descended_certificate c a b z _ _ _ (constantTable c W) hw ha hz
    (descended_table_a c W) (descended_table_b c W) (descended_table_c c W)

theorem descended_explicit_theta_test (a b z W : PTm n) (e : Carrier c)
    (hw : constantTable c W ^ 2 + 2 = constantTable c W)
    (ha : constantTable c a ^ 2 = 6 + 3 * constantTable c W)
    (hz : constantTable c z = 2 * constantTable c W - 1)
    (he : 14 * constantTable c b + e = 6 + 2 * constantTable c W) :
    curveThetaTest c a b z (num 7) one (descendedTableP c.q c.F c.R c.S W) e :=
  descended_theta_test c a b z _ _ _ _ (constantTable c W) e hw ha hz he
    (descended_table_a_initial _ _ _ _ W) (descended_table_b_initial _ _ _ _ W)
    (descended_table_a c W) (descended_table_b c W) (descended_table_c c W) (descended_table_p c W)

#print axioms descended_explicit_certificate
#print axioms descended_explicit_theta_test

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
