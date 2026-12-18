import IPRADerivations.Algebra.DividedPowers.TablePowerRule
import IPRADerivations.Algebra.DividedPowers.TableLogDerivative
import IPRADerivations.Algebra.DividedPowers.TableCoefficient

/-! # The `q`-th power of a divided-power table is a constant

In a divided-power ring `n^j = j!·n^[j]`, so modulo `q` the `q`-th power of
`a + n` is `a^q`. For the table ring over a packet modulo `q`, and an exponent
`k+1` divisible by `q`, with `k` a term:

* `table_power_at_zero`: the constant term of a power is the power of the
  constant term;
* `table_power_constant`: `f^(k+1)` is the constant table `f(0)^(k+1)`;
* `table_power_nilpotent`: if `f(0) = 0` then `f^(k+1) = 0`. The tables with
  zero constant term form a nil ideal of exponent `q`.

As for `table_power_one`, the power is not expanded: it has zero slope by the
power rule, and a table with zero slope is determined by its constant term.
Neither the length nor the modulus needs a numeral bound. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

/-- The constant term of a constant table. -/
theorem jet_const_at_zero (q F N X : PTm n) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] entry (jetConst q F N X) zero ≐ X :=
  (sequence_decode constantBody (i := zero) hN).eqTrans (constant_zero _ _ _)

/-- The constant term of a power of a table is the power of the constant term. -/
theorem table_power_at_zero (q F R S N A m : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] entry (tablePower q F R S N A m) zero ≐
      coeffPower q F R S (entry A zero) m := by
  ipra_induct m using [subst_tablePower,subst_entry,subst_coeffPower]
  · refine (entry_congr (table_power_zero _ _ _ _ _ _) (.eqRefl _)).eqTrans ?_
    exact (jet_unit_at_zero _ _ _ _ _ hN).eqTrans (coeff_power_zero _ _ _ _ _).eqSymm
  · ipra_step [ih] with [hq,hN] using [subst_tablePower,subst_entry,subst_coeffPower]
    refine (entry_congr (table_power_succ _ _ _ _ _ _ _) (.eqRefl _)).eqTrans ?_
    exact (table_mul_at_zero _ _ _ _ _ _ _ hq hN).eqTrans
      ((mul_pair_congr _ _ _ _ ih (.eqRefl _)).eqTrans (coeff_power_succ _ _ _ _ _ _).eqSymm)

variable [ModularCoefficients] (c : TableContext Γ)

/-- If the modulus divides `k+1`, the power `f^(k+1)` of a table is the constant `f(0)^(k+1)`. -/
theorem table_power_constant (f k : PTm n) (hk : Γ ⊢[PRAAx] dvd c.q (succ k)) :
    ofTable c (tablePower c.q c.F c.R c.S (succ c.N) f (succ k)) =
      constantTable c (coeffPower c.q c.F c.R c.S (entry f zero) (succ k)) := by
  have pos := table_modulus_pos c
  have red : Γ ⊢[PRAAx] coeffScale c.q c.F one
      (coeffPower c.q c.F c.R c.S (entry f zero) (succ k)) ≐
      coeffPower c.q c.F c.R c.S (entry f zero) (succ k) :=
    (scalar_right_congr _ _ _ (coeff_power_succ _ _ _ _ _ _)).eqTrans
      ((one_product _ _ _ _ _ _ pos).eqTrans (coeff_power_succ _ _ _ _ _ _).eqSymm)
  have e : ofTable (atLength c (succ c.N)) (tablePower c.q c.F c.R c.S (succ c.N) f (succ k)) =
      ofTable (atLength c (succ c.N))
        (jetConst c.q c.F (succ c.N) (coeffPower c.q c.F c.R c.S (entry f zero) (succ k))) :=
    table_same_slope_initial c
      (table_power_at_zero _ _ _ _ _ _ _ pos (Common.one_le_succ _))
      (jet_const_at_zero _ _ _ _ (Common.one_le_succ _)) red
      ((slope_table_power_zero c f k hk).trans (slope_const c _ _ (le_refl _)).symm)
  have r := congrArg (restrict (atLength c (succ c.N)) c.N (le_succ_self c.N)) e
  exact r.trans (of_table_const_long c _ _ (le_succ_self _))

/-- A table with zero constant term is nilpotent: `f^(k+1) = 0` whenever the modulus divides
`k+1`. -/
theorem table_power_nilpotent (f k : PTm n) (hk : Γ ⊢[PRAAx] dvd c.q (succ k))
    (hf : Γ ⊢[PRAAx] entry f zero ≐ coeffZero c.q c.F) :
    ofTable c (tablePower c.q c.F c.R c.S (succ c.N) f (succ k)) = 0 := by
  have z : Γ ⊢[PRAAx] coeffPower c.q c.F c.R c.S (entry f zero) (succ k) ≐ coeffZero c.q c.F :=
    (coeff_power_succ _ _ _ _ _ _).eqTrans
      ((mul_pair_congr _ _ _ _ (.eqRefl _) hf).eqTrans (empty_product _ _ _ _ _))
  exact (table_power_constant c f k hk).trans
    ((constant_table_congr c z).trans (constant_table_zero c))

#print axioms jet_const_at_zero
#print axioms table_power_at_zero
#print axioms table_power_constant
#print axioms table_power_nilpotent

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
