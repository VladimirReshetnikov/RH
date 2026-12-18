import IPRADerivations.Algebra.DividedPowers.TableAntiderivative
import IPRADerivations.Algebra.DividedPowers.TableScalars
import IPRADerivations.Algebra.DividedPowers.TableCoefficient

/-! # Scaling a divided-power table by a term

For a table context over any coefficient packet and a term `m`:

* `of_table_scale_term`: the class of `m·X` is the scalar `m` times the class
  of `X`. The library had this for numerals (`of_table_scale_succ`,
  `of_table_scale_two`) and for monic packets (`of_table_scale`);
* `slope_scale`: the slope of `m·X` is `m` times the slope of `X`;
* `table_log_power`: if `h` is a logarithm of `f` then `(k+1)·h` is a
  logarithm of `f^(k+1)`, from the power rule `slope_table_power`.

The first compares the two tables after reduction, entry by entry: both
entries are `m·(1·x)`. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_eq_of_entries)
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

/-- After multiplication by the unit, scaling by `m` and multiplying by `m·1` agree. -/
theorem unit_scale_entry (q F R S m x : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] coeffMul q F R S (coeffUnit q F R S) (coeffScale q F m x) ≐
      coeffMul q F R S (coeffUnit q F R S)
        (coeffMul q F R S (coeffScale q F m (coeffUnit q F R S)) x) := by
  have pos := le_trans Common.one_le_two hq
  have l : Γ ⊢[PRAAx] coeffMul q F R S (coeffUnit q F R S) (coeffScale q F m x) ≐
      coeffScale q F m (coeffMul q F R S (coeffUnit q F R S) x) :=
    coeff_scalar_right q F R S m _ x pos hF
  have r : Γ ⊢[PRAAx] coeffMul q F R S (coeffUnit q F R S)
      (coeffMul q F R S (coeffScale q F m (coeffUnit q F R S)) x) ≐
      coeffScale q F m (coeffMul q F R S (coeffUnit q F R S) x) :=
    (mul_pair_congr q F R S (.eqRefl _) (coeff_scalar_left q F R S m _ x pos)).eqTrans
      ((coeff_scalar_right q F R S m _ _ pos hF).eqTrans
        (scalar_right_congr q F m
          ((coeff_mul_assoc q F R S _ _ x hq hF hR).eqSymm.eqTrans
            (mul_pair_congr q F R S (unit_square q F R S hq hF hR) (.eqRefl x)))))
  exact l.eqTrans r.eqSymm

variable [ModularCoefficients] (c : TableContext Γ)

omit [ModularCoefficients] in
/-- The class of `m·X` is the scalar `m` times the class of `X`, for a term `m`. -/
theorem of_table_scale_term (m X : PTm n) :
    ofTable c (jetScale c.q c.F c.N m X) = tableScalar c m * ofTable c X := by
  have hq := c.hq
  have hF := c.hF
  have hR := c.hR
  refine Eq.trans ?_ (of_table_act c (coeffScale c.q c.F m (coeffUnit c.q c.F c.R c.S)) X)
  rw [of_table_eq]
  unfold reduceTable
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hi] with [hq,hF,hR] using [subst_jetAct,subst_jetScale,subst_coeffUnit,subst_coeffScale,
    subst_entry]
  refine (jet_act_at _ _ _ _ _ _ _ _ hi).eqTrans (Prf.eqTrans ?_ (jet_act_at _ _ _ _ _ _ _ _ hi).eqSymm)
  refine (mul_pair_congr _ _ _ _ (.eqRefl _) (jet_scale_at _ _ _ _ _ _ hi)).eqTrans
    (Prf.eqTrans ?_ (mul_pair_congr _ _ _ _ (.eqRefl _) (jet_act_at _ _ _ _ _ _ _ _ hi)).eqSymm)
  exact unit_scale_entry _ _ _ _ _ _ hq hF hR

omit [ModularCoefficients] in
/-- The slope of `m·X` is `m` times the slope of `X`, for a term `m`. -/
theorem slope_scale (M m X : PTm n) (hM : Γ ⊢[PRAAx] le (succ c.N) M) :
    slope c (jetScale c.q c.F M m X) = tableScalar c m * slope c X :=
  (of_table_congr c (table_diff_scale _ _ _ _ _ _ hM)).trans (of_table_scale_term c m _)

/-- If `h` is a logarithm of `f`, then `(k+1)·h` is a logarithm of `f^(k+1)`. -/
theorem table_log_power {f h : PTm n} (k : PTm n)
    (e : slope c h * ofTable c f = slope c f) :
    slope c (jetScale c.q c.F (succ c.N) (succ k) h) *
        ofTable c (tablePower c.q c.F c.R c.S (succ c.N) f (succ k)) =
      slope c (tablePower c.q c.F c.R c.S (succ c.N) f (succ k)) := by
  rw [slope_scale c _ _ _ (le_refl _), slope_table_power, theta_exponent_scalar,
    of_table_congr c (table_power_succ c.q c.F c.R c.S (succ c.N) f k),
    of_table_mul_long c _ _ _ (le_succ_self _), ← e]
  ring

#print axioms unit_scale_entry
#print axioms of_table_scale_term
#print axioms slope_scale
#print axioms table_log_power

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
