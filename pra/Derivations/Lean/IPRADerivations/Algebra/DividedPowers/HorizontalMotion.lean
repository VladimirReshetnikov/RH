import IPRADerivations.Algebra.DividedPowers.CurveMotion
import IPRADerivations.Algebra.DividedPowers.TableCoefficient
import IPRADerivations.Algebra.DividedPowers.TableDifferenceSystem

/-! # A horizontal coordinate with arbitrary forcing and linear term

Solve X″ = A + 6X² + CX, with zero initial position and velocity,
by computing the raw derivatives in the coefficient algebra. A and C can
vary with the input. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (sequence_eq_of_entries)
open LeanProofs.IPRA.Foundations.SequenceHistory (history subst_history history_next history_initial history_prefix)
open LeanProofs.IPRA.Foundations.SequencePrefix (sameThrough same_through_at)
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

private def horizontalUpdate (q F R S A C H i : PTm n) :=
  let t := inst2 constantBody i (constantData q F A)
  let xx := binomialConvolution readX readX q F R S H H i
  let v := coeffScale q F two (coeffScale q F (succ two) xx)
  let w := coeffMul q F R S C (inst2 readX i H)
  curveRow (inst2 readY i H) (coeffAdd q F (coeffAdd q F t v) w) zero zero
omit [Coefficients] in
ipra_subst horizontalUpdate [subst_curveRow,subst_inst2,subst_constantData,subst_binomialConvolution,
  subst_coeffScale,subst_coeffMul,subst_coeffAdd]

private def horizontalStep : PTm 3 :=
  let a := fstT (fstT (var 2))
  let b := sndT (fstT (var 2))
  let c := sndT (var 2)
  horizontalUpdate (fstT a) (sndT a) (fstT b) (sndT b) (fstT c) (sndT c) (var 1) (var 0)

def horizontalHistory (q F R S A C d : PTm n) :=
  history curveStart horizontalStep d (productData q F R S A C)
omit [Coefficients] in
ipra_subst horizontalHistory [subst_history,subst_productData]

private theorem horizontal_step (q F R S A C d i : PTm n) (hi : Γ ⊢[PRAAx] lt i d) :
    let H := horizontalHistory q F R S A C d
    Γ ⊢[PRAAx] entry H (succ i) ≐ horizontalUpdate q F R S A C H i := by
  intro H
  let h := horizontalHistory q F R S A C i
  have rows : Γ ⊢[PRAAx] sameThrough h H i := by
    unfold sameThrough h H
    ipra_enter [hj] with [hi] using [subst_horizontalHistory]
    exact history_prefix _ _ _ _ _ _ (le_of_lt hi) hj
  have eq : Γ ⊢[PRAAx] inst3 horizontalStep i h (productData q F R S A C) ≐
      horizontalUpdate q F R S A C h i := by
    ipra_eval [horizontalStep,productData,subst_horizontalUpdate]
  have e := same_through_at rows (le_refl i)
  have X := (readX_at h i).eqTrans ((congrFst (congrFst e)).eqTrans (readX_at H i).eqSymm)
  have Y := (readY_at h i).eqTrans ((congrSnd (congrFst e)).eqTrans (readY_at H i).eqSymm)
  have xx := binomial_convolution_congr _ _ _ _ q F R S _ _ _ _ _ (readX_through rows) (readX_through rows)
  refine (history_next _ _ _ _ _ hi).eqTrans (eq.eqTrans ?_)
  refine Common.congrPairT (Common.congrPairT Y ?_) (.eqRefl _)
  exact sum_congr _ _ (sum_congr _ _ (.eqRefl _) (scalar_right_congr _ _ _
    (scalar_right_congr _ _ _ xx))) (mul_pair_congr _ _ _ _ (.eqRefl _) X)

private theorem horizontal_diff (q F R S A C d : PTm n) :
    let H := horizontalHistory q F R S A C d
    let X := sequence readX (succ d) H
    let U := sequence readY (succ d) H
    Γ ⊢[PRAAx] tableDiff d U ≐ jetAdd q F d
      (jetAdd q F d (jetConst q F d A)
        (jetScale q F d two (jetScale q F d (succ two) (tableMul q F R S d X X))))
      (jetAct q F R S d C X) := by
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hi] using [subst_horizontalHistory,subst_tableDiff,subst_sequence,subst_jetAdd,
    subst_jetConst,subst_jetScale,subst_tableMul,subst_jetAct]
  have next := Common.succ_le_succ hi
  have live := le_of_lt next
  refine (table_diff_at _ _ _ hi).eqTrans ((sequence_decode readY next).eqTrans ?_)
  refine (readY_row (horizontal_step _ _ _ _ _ _ _ _ hi)).eqTrans (Prf.eqTrans ?_ (jet_add_at _ _ _ _ _ _ hi).eqSymm)
  refine (sum_congr _ _ ?_ ?_).eqSymm
  · refine (jet_add_at _ _ _ _ _ _ hi).eqTrans (sum_congr _ _ (sequence_decode constantBody hi) ?_)
    refine (jet_scale_at _ _ _ _ _ _ hi).eqTrans (scalar_right_congr _ _ _ ?_)
    refine (jet_scale_at _ _ _ _ _ _ hi).eqTrans (scalar_right_congr _ _ _ ?_)
    refine (table_mul_at _ _ _ _ _ _ _ _ hi).eqTrans ?_
    exact binomial_convolution_congr _ _ _ _ _ _ _ _ _ _ _ _ _
      (table_read readX _ _ _ live) (table_read readX _ _ _ live)
  · exact (jet_act_at _ _ _ _ _ _ _ _ hi).eqTrans
      (mul_pair_congr _ _ _ _ (.eqRefl _) (sequence_decode readX live))

variable [ModularCoefficients] (c : TableContext Γ)

structure HorizontalMotion (A C : Carrier c) (X U : PTm n) : Prop where
  ix : Γ ⊢[PRAAx] entry X zero ≐ coeffZero c.q c.F
  iu : Γ ⊢[PRAAx] entry U zero ≐ coeffZero c.q c.F
  sx : slope c X = ofTable c U
  su : slope c U = A + 6 * ofTable c X ^ 2 + C * ofTable c X

theorem horizontal_motion (A C : PTm n) :
    let H := horizontalHistory c.q c.F c.R c.S A C c.N
    HorizontalMotion c (constantTable c A) (constantTable c C)
      (sequence readX (succ c.N) H) (sequence readY (succ c.N) H) := by
  intro H
  have init : Γ ⊢[PRAAx] entry H zero ≐ curveInitial c.q c.F c.R c.S :=
    (history_initial curveStart horizontalStep c.N (productData c.q c.F c.R c.S A C)).eqTrans
      (curve_start_at c.q c.F c.R c.S A C)
  have pos := Common.one_le_succ (Γ := Γ) c.N
  refine ⟨(sequence_decode readX pos).eqTrans (readX_row init),
    (sequence_decode readY pos).eqTrans (readY_row init), ?_, ?_⟩
  · unfold slope H
    apply of_table_prefix
    ipra_enter [hi] using [subst_horizontalHistory,subst_tableDiff,subst_sequence,subst_entry]
    have next := Common.succ_le_succ hi
    exact (table_diff_at _ _ _ hi).eqTrans ((sequence_decode readX next).eqTrans
      ((readX_row (horizontal_step _ _ _ _ _ _ _ _ hi)).eqTrans (sequence_decode readY (le_of_lt next)).eqSymm))
  · refine (of_table_congr c (horizontal_diff _ _ _ _ A C _)).trans ?_
    rw [of_table_add, of_table_add, of_table_scale_two, of_table_scale_three, of_table_mul, of_table_act]
    unfold constantTable
    ring

theorem horizontal_unique {A C : Carrier c} {x u X U : PTm n}
    (s : HorizontalMotion c A C x u) (t : HorizontalMotion c A C X U) :
    ofTable c x = ofTable c X := by
  have pair := table_difference_system c 0 1 (6 * (ofTable c x + ofTable c X) + C) 0
    s.ix t.ix s.iu t.iu (by rw [s.sx,t.sx]; ring) (by rw [s.su,t.su]; ring)
  exact congrArg (restrict (atLength c (succ c.N)) c.N (le_succ_self c.N)) pair.1

#print axioms subst_horizontalHistory
#print axioms horizontal_motion
#print axioms horizontal_unique

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
