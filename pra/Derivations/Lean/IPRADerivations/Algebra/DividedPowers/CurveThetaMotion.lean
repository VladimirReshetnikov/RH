import IPRADerivations.Algebra.DividedPowers.CurveEquations
import IPRADerivations.Algebra.DividedPowers.CurveRescale

/-! # Motion of the logarithmic derivative and the theta factor

Read the last two coordinates of the history at full precision.
The raw derivative of V is b + X and that of T is −V T.
A common rescaling changes their speed and preserves their initial values. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (sequence_eq_of_entries)
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem curve_diff_v (q F R S a b N H : PTm n)
    (eqs : Γ ⊢[PRAAx] curveEquations q F R S a b N H) :
    let x := sequence readX (succ N) H
    let v := sequence readV (succ N) H
    Γ ⊢[PRAAx] tableDiff N v ≐ jetAdd q F N (jetConst q F N b) x := by
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hi] with [eqs] using
    [subst_curveEquations,subst_tableDiff,subst_sequence,subst_jetAdd,subst_jetConst]
  have next := Common.succ_le_succ hi
  refine (table_diff_at _ _ _ hi).eqTrans ((sequence_decode readV next).eqTrans ?_)
  refine (readV_row (curve_equations_at eqs hi)).eqTrans (Prf.eqTrans ?_ (jet_add_at _ _ _ _ _ _ hi).eqSymm)
  exact (sum_congr _ _ (sequence_decode constantBody hi) (sequence_decode readX (le_of_lt next))).eqSymm

theorem curve_diff_t (q F R S a b N H : PTm n)
    (eqs : Γ ⊢[PRAAx] curveEquations q F R S a b N H) :
    let v := sequence readV (succ N) H
    let t := sequence readT (succ N) H
    Γ ⊢[PRAAx] tableDiff N t ≐ jetScale q F N (pred q) (tableMul q F R S N t v) := by
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hi] with [eqs] using
    [subst_curveEquations,subst_tableDiff,subst_sequence,subst_jetScale,subst_tableMul]
  have next := Common.succ_le_succ hi
  have live := le_of_lt next
  refine (table_diff_at _ _ _ hi).eqTrans ((sequence_decode readT next).eqTrans ?_)
  refine (readT_row (curve_equations_at eqs hi)).eqTrans (Prf.eqTrans ?_ (jet_scale_at _ _ _ _ _ _ hi).eqSymm)
  refine (scalar_right_congr _ _ _ ?_).eqSymm
  refine (table_mul_at _ _ _ _ _ _ _ _ hi).eqTrans ?_
  exact binomial_convolution_congr _ _ _ _ _ _ _ _ _ _ _ _ _
    (table_read readT _ _ _ live) (table_read readV _ _ _ live)

variable (c : TableContext Γ)

theorem curve_theta_initial (a b : PTm n) :
    let H := curveHistory c.q c.F c.R c.S a b c.N
    let v := sequence readV (succ c.N) H
    let t := sequence readT (succ c.N) H
    (Γ ⊢[PRAAx] entry v zero ≐ coeffZero c.q c.F) ∧
      (Γ ⊢[PRAAx] entry t zero ≐ coeffUnit c.q c.F c.R c.S) := by
  have eq := curve_history_zero (Γ := Γ) c.q c.F c.R c.S a b c.N
  have hi := Common.lt_succ_of_le (zero_le (Γ := Γ) c.N)
  exact ⟨(sequence_decode readV hi).eqTrans (readV_row eq), (sequence_decode readT hi).eqTrans (readT_row eq)⟩

theorem curve_theta_rescaled_initial (z a b : PTm n) :
    let H := curveHistory c.q c.F c.R c.S a b c.N
    let D := jetRescale c.q c.F c.R c.S (succ c.N) z
    let v := D (sequence readV (succ c.N) H)
    let t := D (sequence readT (succ c.N) H)
    (Γ ⊢[PRAAx] entry v zero ≐ coeffZero c.q c.F) ∧
      (Γ ⊢[PRAAx] entry t zero ≐ coeffUnit c.q c.F c.R c.S) := by
  have init := curve_theta_initial c a b
  have hi := Common.lt_succ_of_le (zero_le (Γ := Γ) c.N)
  constructor
  · refine (jet_rescale_at _ _ _ _ _ _ _ _ hi).eqTrans ?_
    exact (mul_pair_congr _ _ _ _ (.eqRefl _) init.1).eqTrans (empty_product _ _ _ _ _)
  · refine (jet_rescale_at _ _ _ _ _ _ _ _ hi).eqTrans ?_
    exact (mul_pair_congr _ _ _ _ (coeff_power_zero _ _ _ _ _) init.2).eqTrans
      (unit_square _ _ _ _ c.hq c.hF c.hR)

variable [ModularCoefficients]

def thetaMotion (b x v t : PTm n) (r : Carrier c) : Prop :=
  slope c v = r * (ofTable c b + ofTable c x) ∧ slope c t = -(r * ofTable c v) * ofTable c t

theorem curve_theta_motion (a b : PTm n) :
    let H := curveHistory c.q c.F c.R c.S a b c.N
    let x := sequence readX (succ c.N) H
    let v := sequence readV (succ c.N) H
    let t := sequence readT (succ c.N) H
    thetaMotion c (jetConst c.q c.F (succ c.N) b) x v t 1 := by
  have eqs := curve_history_equations (Γ := Γ) c.q c.F c.R c.S a b c.N
  constructor
  · refine (of_table_congr c (curve_diff_v _ _ _ _ _ _ _ _ eqs)).trans ?_
    rw [of_table_add, of_table_const_long c _ _ (le_succ_self c.N), _root_.one_mul]
  · refine (of_table_congr c (curve_diff_t _ _ _ _ _ _ _ _ eqs)).trans ?_
    rw [of_table_neg, of_table_mul, _root_.one_mul, _root_.neg_mul, _root_.mul_comm]

theorem theta_motion_rescale (z : PTm n) {b x v t : PTm n}
    (h : thetaMotion c (jetConst c.q c.F (succ c.N) b) x v t 1) :
    let D := jetRescale c.q c.F c.R c.S (succ c.N) z
    thetaMotion c (jetConst c.q c.F (succ c.N) b) (D x) (D v) (D t) (ofTable c (jetConst c.q c.F c.N z)) := by
  constructor
  · rw [slope_rescale, h.1, _root_.one_mul, map_add, rescale_const c z _ b (le_succ_self _),
      rescale_table_succ]
  · rw [slope_rescale, h.2, _root_.one_mul, map_mul, map_neg, rescale_table_succ, rescale_table_succ]
    ring

theorem curve_theta_rescaled (z a b : PTm n) :
    let H := curveHistory c.q c.F c.R c.S a b c.N
    let D := jetRescale c.q c.F c.R c.S (succ c.N) z
    let x := D (sequence readX (succ c.N) H)
    let v := D (sequence readV (succ c.N) H)
    let t := D (sequence readT (succ c.N) H)
    thetaMotion c (jetConst c.q c.F (succ c.N) b) x v t (ofTable c (jetConst c.q c.F c.N z)) :=
  theta_motion_rescale c z (curve_theta_motion c a b)

#print axioms curve_diff_v
#print axioms curve_diff_t
#print axioms curve_theta_initial
#print axioms curve_theta_rescaled_initial
#print axioms curve_theta_motion
#print axioms theta_motion_rescale
#print axioms curve_theta_rescaled

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
