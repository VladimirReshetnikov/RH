import IPRADerivations.Algebra.DividedPowers.ThetaPower
import IPRADerivations.Algebra.DividedPowers.TableVanishing
import IPRADerivations.Algebra.DividedPowers.TableRestriction
import IPRADerivations.Algebra.DividedPowers.ReductionUnits
import IPRADerivations.Algebra.FiniteSeries.CoefficientPeriodic

/-! # The power rule for divided-power tables, and units of the table ring

The exponent is an iPRA term.

* `slope_table_power`: `(f^(k+1))′ = (k+1)·f^k·f′`, with no hypothesis on `f`.
* `slope_table_power_zero`: if the modulus `q` divides `k+1`, the power
  `f^(k+1)` has zero slope.
* `table_same_slope_initial`: two tables with the same reduced constant term
  and the same slope agree one row further.
* `table_power_one`: a table with constant term one has `f^(k+1) = 1`
  whenever `q ∣ k+1`, one row beyond the length of the context.
* `table_inverse_of_initial_unit`: so `f^k·f = 1`.
* `table_unit_of_constant_inverse`: a table whose constant term has an
  inverse in the coefficient packet is a unit of the table ring.

Neither the length nor the modulus needs a numeral bound. In a divided-power
ring `n^j = j!·n^[j]`, so `(1+n)^q = 1 + Σ_{j≥1} q(q−1)⋯(q−j+1)·n^[j] = 1`
modulo `q`; the proof does not expand the power, it differentiates it. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open Coefficients

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)} (c : TableContext Γ)

private def powerSlopeRule (f k : PTm n) :=
  slope c (tablePower c.q c.F c.R c.S (succ c.N) f (succ k)) =
    ofTable c (thetaExponent c (succ k)) *
      ofTable c (tablePower c.q c.F c.R c.S (succ c.N) f k) * slope c f

private theorem power_slope_base (f : PTm n) : powerSlopeRule c f zero := by
  unfold powerSlopeRule
  rw [slope_congr c (table_power_succ _ _ _ _ _ _ _), slope_mul c _ _ _ (le_refl _),
    slope_congr c (table_power_zero _ _ _ _ _ _), slope_unit c _ (le_refl _),
    of_table_congr c (table_power_zero _ _ _ _ _ _), of_table_unit_long c _ (le_succ_self _),
    show succ (zero : PTm n) = one from rfl, theta_exponent_one]
  ring

private theorem power_slope_step (f k : PTm n) (ih : powerSlopeRule c f k) :
    powerSlopeRule c f (succ k) := by
  unfold powerSlopeRule at ih ⊢
  rw [slope_congr c (table_power_succ _ _ _ _ _ _ (succ k)), slope_mul c _ _ _ (le_refl _), ih,
    theta_exponent_succ c (succ k),
    of_table_congr c (table_power_succ c.q c.F c.R c.S (succ c.N) f k),
    of_table_mul_long c _ _ _ (le_succ_self _)]
  ring

/-- The power rule for a table, with an exponent that is a term. -/
theorem slope_table_power (f k : PTm n) :
    slope c (tablePower c.q c.F c.R c.S (succ c.N) f (succ k)) =
      ofTable c (thetaExponent c (succ k)) *
        ofTable c (tablePower c.q c.F c.R c.S (succ c.N) f k) * slope c f := by
  unfold slope
  rw [← of_table_mul, ← of_table_mul, of_table_eq]
  unfold reduceTable thetaExponent
  ipra_induct_upto k using [subst_jetAct,subst_coeffUnit,subst_tablePower,subst_coeffScalar,
    subst_tableDiff,subst_tableMul,subst_jetScale,subst_jetConst]
  · exact (of_table_eq c).1 (power_slope_base c f)
  · ipra_step [ih,_hi] using [subst_jetAct,subst_coeffUnit,subst_tablePower,subst_coeffScalar,
      subst_tableDiff,subst_tableMul,subst_jetScale,subst_jetConst,Syn.shift]
    exact (of_table_eq (shifted c _ _)).1 (power_slope_step _ (Syn.shift f) (var 0)
      ((of_table_eq _).2 ih))

omit [ModularCoefficients] in
/-- The table of an exponent represents the scalar. -/
theorem theta_exponent_scalar (m : PTm n) : ofTable c (thetaExponent c m) = tableScalar c m :=
  of_table_const_long c _ _ (le_succ_self _)

/-- If the modulus divides `k+1`, the power `f^(k+1)` has zero slope. -/
theorem slope_table_power_zero (f k : PTm n) (hk : Γ ⊢[PRAAx] dvd c.q (succ k)) :
    slope c (tablePower c.q c.F c.R c.S (succ c.N) f (succ k)) = 0 := by
  rw [slope_table_power, theta_exponent_scalar, table_scalar_zero_of_dvd c hk]
  ring

/-- Two tables with the same reduced constant term and the same slope agree one row further. -/
theorem table_same_slope_initial {X Y a : PTm n}
    (hx : Γ ⊢[PRAAx] entry X zero ≐ a) (hy : Γ ⊢[PRAAx] entry Y zero ≐ a)
    (ha : Γ ⊢[PRAAx] coeffScale c.q c.F one a ≐ a) (eq : slope c X = slope c Y) :
    ofTable (atLength c (succ c.N)) X = ofTable (atLength c (succ c.N)) Y := by
  have pos := Common.one_le_succ (Γ := Γ) c.N
  have init : Γ ⊢[PRAAx] entry (jetAdd c.q c.F (succ c.N) X
      (jetScale c.q c.F (succ c.N) (pred c.q) Y)) zero ≐ coeffZero c.q c.F :=
    (jet_add_at _ _ _ _ _ _ pos).eqTrans
      ((sum_congr _ _ hx ((jet_scale_at _ _ _ _ _ _ pos).eqTrans
        (scalar_right_congr _ _ _ hy))).eqTrans
        (coeff_add_inverse c.q c.F a (table_modulus_pos c) ha))
  have sl : slope c (jetAdd c.q c.F (succ c.N) X
      (jetScale c.q c.F (succ c.N) (pred c.q) Y)) = 0 := by
    rw [slope_add c _ _ _ (le_refl _), slope_neg c _ _ (le_refl _), eq]
    exact add_neg_cancel _
  have z : ofTable (atLength c (succ c.N)) (jetAdd c.q c.F (succ c.N) X
      (jetScale c.q c.F (succ c.N) (pred c.q) Y)) = 0 := of_table_zero_of_slope c _ init sl
  rw [of_table_add_long _ _ _ _ (le_refl _), of_table_neg_long _ _ _ (le_refl _)] at z
  exact sub_eq_zero.mp (by simpa [sub_eq_add_neg] using z)

/-- A table with constant term one has `f^(k+1) = 1` whenever the modulus divides `k+1`, one row
beyond the length of the context. -/
theorem table_power_one (f k : PTm n) (hk : Γ ⊢[PRAAx] dvd c.q (succ k))
    (hf : Γ ⊢[PRAAx] entry f zero ≐ coeffUnit c.q c.F c.R c.S) :
    ofTable (atLength c (succ c.N)) (tablePower c.q c.F c.R c.S (succ c.N) f (succ k)) = 1 := by
  have ured : Γ ⊢[PRAAx] coeffScale c.q c.F one (coeffUnit c.q c.F c.R c.S) ≐
      coeffUnit c.q c.F c.R c.S :=
    (scalar_right_congr _ _ _ (unit_square c.q c.F c.R c.S c.hq c.hF c.hR).eqSymm).eqTrans
      ((one_product c.q c.F c.R c.S _ _ (table_modulus_pos c)).eqTrans
        (unit_square c.q c.F c.R c.S c.hq c.hF c.hR))
  exact (table_same_slope_initial c (theta_power_initial c f (succ k) hf)
    (jet_unit_at_zero c.q c.F c.R c.S (succ c.N) (Common.one_le_succ _)) ured
    ((slope_table_power_zero c f k hk).trans (slope_unit c _ (le_refl _)).symm)).trans
    (of_table_one (atLength c (succ c.N)))

/-- For a table with constant term one, `f^k` is inverse to `f` whenever the modulus divides
`k+1`. -/
theorem table_inverse_of_initial_unit (f k : PTm n) (hk : Γ ⊢[PRAAx] dvd c.q (succ k))
    (hf : Γ ⊢[PRAAx] entry f zero ≐ coeffUnit c.q c.F c.R c.S) :
    ofTable c (tablePower c.q c.F c.R c.S (succ c.N) f k) * ofTable c f = 1 := by
  have e : ofTable (atLength c (succ c.N)) (tablePower c.q c.F c.R c.S (succ c.N) f k) *
      ofTable (atLength c (succ c.N)) f = 1 :=
    (of_table_congr (atLength c (succ c.N)) (table_power_succ _ _ _ _ _ _ _)).symm.trans
      (table_power_one c f k hk hf)
  have r := congrArg (restrict (atLength c (succ c.N)) c.N (le_succ_self c.N)) e
  rw [map_mul, map_one] at r
  exact r

/-- A table whose constant term has an inverse in the coefficient packet is a unit. -/
theorem table_unit_of_constant_inverse (A b : PTm n)
    (h : Γ ⊢[PRAAx] coeffMul c.q c.F c.R c.S b (entry A zero) ≐ coeffUnit c.q c.F c.R c.S) :
    IsUnit (ofTable c A) := by
  have pos := table_modulus_pos c
  have hk : Γ ⊢[PRAAx] dvd c.q (succ (pred c.q)) :=
    dvd_congr (Common.pos_of_one_le pos)
      (LeanProofs.IPRA.DiophantineNumberTheory.Coprime.dvd_self' (Common.pos_of_one_le pos))
  have init : Γ ⊢[PRAAx] entry (jetAct c.q c.F c.R c.S (succ c.N) b A) zero ≐
      coeffUnit c.q c.F c.R c.S :=
    (jet_act_at c.q c.F c.R c.S (succ c.N) b A zero (Common.one_le_succ _)).eqTrans h
  have inv := table_inverse_of_initial_unit c (jetAct c.q c.F c.R c.S (succ c.N) b A) (pred c.q)
    hk init
  rw [of_table_act_long c (succ c.N) b A (le_succ_self _)] at inv
  refine IsUnit.of_mul_eq_one (ofTable c (tablePower c.q c.F c.R c.S (succ c.N)
    (jetAct c.q c.F c.R c.S (succ c.N) b A) (pred c.q)) *
      ofTable c (jetConst c.q c.F c.N b)) ?_
  rw [← inv]
  ring

#print axioms slope_table_power
#print axioms theta_exponent_scalar
#print axioms slope_table_power_zero
#print axioms table_same_slope_initial
#print axioms table_power_one
#print axioms table_inverse_of_initial_unit
#print axioms table_unit_of_constant_inverse

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
