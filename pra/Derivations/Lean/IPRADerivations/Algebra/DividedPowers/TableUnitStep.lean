import IPRADerivations.Algebra.DividedPowers.TableCancellation
import IPRADerivations.Algebra.DividedPowers.TableRestriction
import IPRADerivations.Algebra.FiniteSeries.CoefficientPeriodic
import IPRADerivations.Algebra.FiniteSeries.PrimeScalar
import IPRADerivations.Algebra.FiniteSeries.UnitTail

/-! # Advancing a zero table with a unit multiplier

Only the constant coefficient of B acts on the last possible nonzero
row of the derivative. Form 1−B at length N+1 so its constant term is
available even when the current length is zero. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open Coefficients

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem table_unit_step (c : TableContext Γ) (B E : PTm n)
    (hb : Γ ⊢[PRAAx] entry B zero ≐ coeffUnit c.q c.F c.R c.S)
    (init : Γ ⊢[PRAAx] entry E zero ≐ coeffZero c.q c.F)
    (he : ofTable c E = 0) (hd : ofTable c B * slope c E = 0) :
    ofTable (atLength c (succ c.N)) E = 0 := by
  let U := jetUnit c.q c.F c.R c.S (succ c.N)
  let X := jetAdd c.q c.F (succ c.N) U (jetScale c.q c.F (succ c.N) (pred c.q) B)
  have hx : Γ ⊢[PRAAx] entry X zero ≐ coeffZero c.q c.F := by
    have h := Common.one_le_succ (Γ := Γ) c.N
    refine (jet_add_at _ _ _ _ _ _ h).eqTrans ?_
    refine (sum_congr _ _ (jet_unit_at_zero _ _ _ _ _ h)
      ((jet_scale_at _ _ _ _ _ _ h).eqTrans (scalar_right_congr _ _ _ hb))).eqTrans ?_
    exact coeff_add_inverse _ _ _ (le_trans Common.one_le_two c.hq)
      (coeff_unit_one _ _ _ _ c.hq c.hF c.hR)
  have vanish := zero_times_slope c X E hx he
  have len := le_succ_self (Γ := Γ) c.N
  unfold X U at vanish
  rw [of_table_add_long c _ _ _ len, of_table_unit_long c _ len, of_table_neg_long c _ _ len,
    _root_.add_mul, _root_.one_mul, _root_.neg_mul, hd] at vanish
  exact of_table_zero_of_slope c E init (by simpa using vanish)

#print axioms table_unit_step

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
