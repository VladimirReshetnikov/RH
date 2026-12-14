import IPRADerivations.Algebra.DividedPowers.CurveThetaQuotient
import IPRADerivations.Algebra.DividedPowers.TableGaussian

/-! # Polynomial theta quotients with and without a Gaussian

At a vanishing correction the identity follows using the unit and
zero tables. In the general case the factor is computed by a
two-row recurrence, even when 2 is a zero divisor. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded)
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

variable [ModularCoefficients] (c : TableContext Γ)

theorem curve_theta_gaussian (a b z k m P e : PTm n)
    (hP : Γ ⊢[PRAAx] entry P zero ≐ coeffUnit c.q c.F c.R c.S)
    (test : curveThetaTest c a b z k m P (ofTable c (jetConst c.q c.F c.N e))) :
    let M := succ c.N
    let H := curveHistory c.q c.F c.R c.S a b c.N
    let X := sequence readX M H
    let T := sequence readT M H
    let D := jetRescale c.q c.F c.R c.S M z
    let j := ofTable (atLength c M)
    j (D T) = j (tablePower c.q c.F c.R c.S M T k) * j (gaussian c.q c.F c.R c.S M e) *
      j (evalTable c.q c.F c.R c.S (succ (succ m)) M X P) := by
  refine curve_theta_corrected c a b z k m P _ _ hP (linear_initial _ _ _ e (Common.one_le_succ _))
    (gaussian_initial _ _ _ _ _ e (Common.one_le_succ _)) (slope_gaussian c e) ?_
  rwa [slope_linear]

theorem curve_theta_quotient (a b z k m P : PTm n)
    (hP : Γ ⊢[PRAAx] entry P zero ≐ coeffUnit c.q c.F c.R c.S)
    (test : curveThetaTest c a b z k m P 0) :
    let M := succ c.N
    let H := curveHistory c.q c.F c.R c.S a b c.N
    let X := sequence readX M H
    let T := sequence readT M H
    let D := jetRescale c.q c.F c.R c.S M z
    let j := ofTable (atLength c M)
    j (D T) = j (tablePower c.q c.F c.R c.S M T k) *
      j (evalTable c.q c.F c.R c.S (succ (succ m)) M X P) := by
  let M := succ c.N
  let W := jetZero c.q c.F M
  let Z := jetUnit c.q c.F c.R c.S M
  have sZ : slope c Z = -(ofTable c W) * ofTable c Z := by
    rw [slope_unit c M (le_refl _), of_table_zero_long c M (le_succ_self _)]
    ring
  have act := curve_theta_corrected c a b z k m P W Z hP
    (jet_zero_at _ _ _ _ (Common.one_le_succ _))
    (jet_unit_at_zero _ _ _ _ _ (Common.one_le_succ _)) sZ (by rwa [slope_zero])
  dsimp only at act ⊢
  rw [of_table_unit_long (atLength c M) M (le_refl _), _root_.mul_one] at act
  exact act

#print axioms curve_theta_gaussian
#print axioms curve_theta_quotient

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
