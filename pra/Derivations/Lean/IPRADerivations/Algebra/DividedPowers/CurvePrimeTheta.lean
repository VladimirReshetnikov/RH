import IPRADerivations.Algebra.DividedPowers.CurveThetaLog
import IPRADerivations.Algebra.DividedPowers.TablePrimeLog

/-! # Identifying the first horizontal row from a ramified theta map

For α² = −p the derivative of the theta denominator has a prime
row controlled by the tangent calibration. This gives the horizontal
row of order p−1 up to a multiple of ρ after cancelling p. -/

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

open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)

theorem curve_integral_row (a b p : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hi : Γ ⊢[PRAAx] lt p c.N) :
    let H := curveHistory c.q c.F c.R c.S a b c.N
    let v := sequence readV (succ c.N) H
    row c p hi (ofTable c v) = constantTable c (inst2 readX (pred p) H) := by
  intro H v
  have ep := Common.pos_of_two_le hp
  have live := le_congr ep (.eqRefl _) (le_of_lt hi)
  have low := Common.le_of_lt_succ (le_congr (.eqRefl two) ep hp)
  have eq : Γ ⊢[PRAAx] entry v p ≐
      coeffAdd c.q c.F (coeffZero c.q c.F) (inst2 readX (pred p) H) := by
    refine (entry_congr (.eqRefl v) ep).eqTrans ((table_diff_at _ _ _ live).eqSymm.eqTrans ?_)
    have rel := curve_diff_v _ _ _ _ _ _ _ _ (curve_history_equations (Γ := Γ)
      c.q c.F c.R c.S a b c.N)
    refine (entry_congr rel (.eqRefl _)).eqTrans ((jet_add_at _ _ _ _ _ _ live).eqTrans ?_)
    refine sum_congr _ _ ((sequence_decode constantBody live).eqTrans ?_)
      (sequence_decode readX (lt_of_lt_of_le live (le_succ_self _)))
    ipra_rw [Common.pos_of_one_le low,constant_succ] using [subst_inst2]
  rw [row_table, constant_table_congr c eq, constant_table_add, constant_table_zero, _root_.zero_add]

theorem curve_prime_theta (a p ρ α m P e A : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hi : Γ ⊢[PRAAx] lt p c.N)
    (hP : Γ ⊢[PRAAx] entry P zero ≐ coeffUnit c.q c.F c.R c.S)
    (square : constantTable c α ^ 2 = -tableScalar c p)
    (factor : ∃ M : Carrier c, constantTable c α = constantTable c ρ * M)
    (corr : constantTable c e = -(4 * constantTable c ρ * constantTable c A))
    (test : curveThetaTest c a (coeffZero c.q c.F) α p m P (constantTable c e))
    (div : let H := curveHistory c.q c.F c.R c.S a (coeffZero c.q c.F) c.N
      let x := sequence readX (succ c.N) H
      let dP := polyDerivative c.q c.F (succ (succ m)) P
      let B := evalTable c.q c.F c.R c.S (succ m) (succ c.N) x dP
      ∃ U : Carrier c, ofTable c B = constantTable c ρ * U)
    (cal : let H := curveHistory c.q c.F c.R c.S a (coeffZero c.q c.F) c.N
      ∃ Z : Carrier c, constantTable c ρ * constantTable c (inst2 readY p H) =
        -tableScalar c p + tableScalar c p * constantTable c ρ * Z) :
    let H := curveHistory c.q c.F c.R c.S a (coeffZero c.q c.F) c.N
    ∃ Z : Carrier c, tableScalar c p * constantTable c (inst2 readX (pred p) H) =
      tableScalar c p * (4 * constantTable c A) + tableScalar c p * constantTable c ρ * Z := by
  intro H
  let b := coeffZero c.q c.F
  let M := succ c.N
  let x := sequence readX M H
  let y := sequence readY M H
  let v := sequence readV M H
  let K := jetConst c.q c.F M
  let X := jetRescale c.q c.F c.R c.S M α x
  let D := evalTable c.q c.F c.R c.S (succ (succ m)) M x P
  let u := velocity c.q c.F c.R c.S M (K a) x y
  have hn := le_trans (le_trans Common.one_le_two hp.andE₁) (le_of_lt hi)
  have init := curve_point_initial c a b
  have hx : row c zero hn (ofTable c x) = 0 := row_initial_zero c hn init.1
  have hy : row c zero hn (ofTable c y) = 0 := row_initial_zero c hn init.2
  have hv : row c zero hn (ofTable c v) = 0 := row_initial_zero c hn (curve_theta_initial c a b).1
  have hb : row c zero hn (ofTable c (K b)) = 0 := by
    rw [show ofTable c (K b) = constantTable c b from of_table_const_long c _ _ (le_succ_self _),
      row_constant, constant_table_zero]
  have hX : row c zero hn (ofTable c X) = 0 := by
    unfold X M
    rw [row_rescale c zero α x hn, hx]
    ring
  have hD : row c zero hn (ofTable c D) = 1 := row_initial_unit c hn
    (eval_table_unit_at_zero _ _ _ _ _ _ _ _ c.hq c.hF c.hR init.1 hP)
  have hu : row c zero hn (ofTable c u) = 0 := row_initial_zero c hn
    (velocity_initial _ _ _ _ _ _ _ _ (Common.one_le_succ _) init.1 init.2)
  have first := (theta_polynomial_initial c (K a) x X (K α) (thetaExponent c p) (K b) m P e
    hn init.1 hX hb hP test).trans corr
  have vel := row_prime_velocity c p a x y ρ hp hn hi hx hy (curve_point c a b) (by
    rw [row_table, constant_table_congr c (show Γ ⊢[PRAAx] entry y p ≐ inst2 readY p H from
      sequence_decode readY (lt_of_lt_of_le hi (le_succ_self _)))]
    exact cal)
  have terms := speed_factor c p ρ α e v hn hv square factor
    ⟨-(4 * constantTable c A), by rw [corr]; ring⟩
  rw [← curve_integral_row c a b p hp.andE₁ hi]
  exact row_prime_log c p ρ hp hn hi (ofTable c D) _ _ _ _ _ hD hu terms.1 div terms.2 vel
    (row_prime_speed c p ρ α e v hp hi square factor) first (curve_theta_log c a b α p m P e hP test)

#print axioms curve_integral_row
#print axioms curve_prime_theta

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
