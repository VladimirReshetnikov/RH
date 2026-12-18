import IPRADerivations.Algebra.DividedPowers.TablePowerRule
import IPRADerivations.Algebra.DividedPowers.TablePrefix
import IPRADerivations.Algebra.FiniteSeries.Convolution

/-! # The antiderivative and the logarithm of a divided-power table

In a divided-power table the derivative shifts the entries down, so an
antiderivative shifts them up and needs no division.

* `tableAntiderivative q F N A`: the table with constant term zero and entry `i+1`
  equal to entry `i` of `A` (`table_antiderivative_zero`, `table_antiderivative_succ`);
* `slope_table_antiderivative`: its slope is the class of `A`;
* `slope_surjective`: every class of tables is the slope of a table with
  constant term zero.

A logarithm of `f` is a table `h` with `h(0) = 0` and `h′·f = f′`:

* `table_log_of_inverse`: it exists when the class of `f` has an inverse `g`;
  it is the antiderivative of `f′·g`;
* `table_log`: it exists when the constant term of `f` is one, the inverse
  being `f^(q−1)` (`table_inverse_of_initial_unit`);
* `table_log_of_unit`: it exists when the class of `f` is a unit;
* `table_log_unique`: two logarithms of a unit agree one row further.

Neither the length nor the modulus needs a numeral bound, and no entry is
divided by an integer. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence
  sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Signum (sg sg_zero sg_succ)
open LeanProofs.IPRA.Analysis.RationalArithmetic (select subst_select select_zero select_one)
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def antiderivativeData (q F A : PTm n) := pairT (pairT q F) A
omit [Coefficients] in
ipra_subst antiderivativeData

def antiderivativeBody : PTm 2 :=
  select (sg (var 0)) (coeffZero (fstT (fstT (var 1))) (sndT (fstT (var 1))))
    (entry (sndT (var 1)) (pred (var 0)))

/-- The table with constant term zero whose entry `i+1` is entry `i` of `A`. -/
def tableAntiderivative (q F N A : PTm n) := sequence antiderivativeBody N (antiderivativeData q F A)
omit [Coefficients] in
ipra_subst tableAntiderivative [subst_sequence,subst_antiderivativeData]

private theorem antiderivative_at (q F A i : PTm n) :
    Γ ⊢[PRAAx] inst2 antiderivativeBody i (antiderivativeData q F A) ≐
      select (sg i) (coeffZero q F) (entry A (pred i)) := by
  ipra_eval [antiderivativeBody,antiderivativeData,subst_coeffZero,subst_select,subst_entry,sg,pred]

theorem table_antiderivative_zero (q F N A : PTm n) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] entry (tableAntiderivative q F N A) zero ≐ coeffZero q F :=
  (sequence_decode antiderivativeBody (i := zero) hN).eqTrans
    ((antiderivative_at _ _ _ _).eqTrans (select_zero _ _ _ sg_zero))

theorem table_antiderivative_succ (q F N A i : PTm n) (hi : Γ ⊢[PRAAx] lt (succ i) N) :
    Γ ⊢[PRAAx] entry (tableAntiderivative q F N A) (succ i) ≐ entry A i :=
  (sequence_decode antiderivativeBody hi).eqTrans
    ((antiderivative_at _ _ _ _).eqTrans ((select_one _ _ _ (sg_succ i)).eqTrans
      (entry_congr (.eqRefl A) (pred_succ i))))

/-- An entry of the derivative of the antiderivative. -/
theorem table_diff_antiderivative_at (q F N A i : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] entry (tableDiff N (tableAntiderivative q F (succ N) A)) i ≐ entry A i :=
  (table_diff_at _ _ _ hi).eqTrans (table_antiderivative_succ _ _ _ _ _ (Common.succ_le_succ hi))

variable [ModularCoefficients] (c : TableContext Γ)

omit [ModularCoefficients] in
/-- The slope of the antiderivative of `A` is the class of `A`. -/
theorem slope_table_antiderivative (A : PTm n) :
    slope c (tableAntiderivative c.q c.F (succ c.N) A) = ofTable c A := by
  unfold slope
  refine of_table_prefix c _ _ ?_
  ipra_enter [hi] using [subst_tableDiff,subst_tableAntiderivative,subst_entry]
  exact table_diff_antiderivative_at _ _ _ _ _ hi

omit [ModularCoefficients] in
/-- Every class of tables is the slope of a table with constant term zero. -/
theorem slope_surjective (a : Carrier c) :
    ∃ X : PTm n, (Γ ⊢[PRAAx] entry X zero ≐ coeffZero c.q c.F) ∧ slope c X = a := by
  induction a using table_ind c with
  | _ A =>
    exact ⟨_, table_antiderivative_zero _ _ _ _ (Common.one_le_succ _), slope_table_antiderivative c A⟩

/-- A logarithm of `f`, when the class of `f` has an inverse: a table `h` with `h(0) = 0` and
`h′·f = f′`. -/
theorem table_log_of_inverse (f : PTm n) {g : Carrier c} (hg : g * ofTable c f = 1) :
    ∃ h : PTm n, (Γ ⊢[PRAAx] entry h zero ≐ coeffZero c.q c.F) ∧
      slope c h * ofTable c f = slope c f := by
  obtain ⟨h, h0, hs⟩ := slope_surjective c (slope c f * g)
  refine ⟨h, h0, ?_⟩
  rw [hs, _root_.mul_assoc, hg, _root_.mul_one]

/-- A logarithm of a table with constant term one. -/
theorem table_log (f : PTm n) (hf : Γ ⊢[PRAAx] entry f zero ≐ coeffUnit c.q c.F c.R c.S) :
    ∃ h : PTm n, (Γ ⊢[PRAAx] entry h zero ≐ coeffZero c.q c.F) ∧
      slope c h * ofTable c f = slope c f := by
  have pos := table_modulus_pos c
  have hk : Γ ⊢[PRAAx] dvd c.q (succ (pred c.q)) :=
    dvd_congr (Common.pos_of_one_le pos)
      (LeanProofs.IPRA.DiophantineNumberTheory.Coprime.dvd_self' (Common.pos_of_one_le pos))
  exact table_log_of_inverse c f (table_inverse_of_initial_unit c f (pred c.q) hk hf)

/-- A logarithm of a table whose class is a unit. -/
theorem table_log_of_unit (f : PTm n) (u : IsUnit (ofTable c f)) :
    ∃ h : PTm n, (Γ ⊢[PRAAx] entry h zero ≐ coeffZero c.q c.F) ∧
      slope c h * ofTable c f = slope c f := by
  obtain ⟨g, hg⟩ := u.exists_left_inv
  exact table_log_of_inverse c f hg

/-- Two logarithms of a unit agree one row beyond the length of the context. -/
theorem table_log_unique {f h₁ h₂ : PTm n} (u : IsUnit (ofTable c f))
    (z₁ : Γ ⊢[PRAAx] entry h₁ zero ≐ coeffZero c.q c.F)
    (z₂ : Γ ⊢[PRAAx] entry h₂ zero ≐ coeffZero c.q c.F)
    (e₁ : slope c h₁ * ofTable c f = slope c f) (e₂ : slope c h₂ * ofTable c f = slope c f) :
    ofTable (atLength c (succ c.N)) h₁ = ofTable (atLength c (succ c.N)) h₂ :=
  table_same_slope_initial c z₁ z₂ (scalar_zero_vec _ _ _) (u.mul_right_cancel (e₁.trans e₂.symm))

#print axioms table_antiderivative_zero
#print axioms table_antiderivative_succ
#print axioms table_diff_antiderivative_at
#print axioms slope_table_antiderivative
#print axioms slope_surjective
#print axioms table_log_of_inverse
#print axioms table_log
#print axioms table_log_of_unit
#print axioms table_log_unique

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
