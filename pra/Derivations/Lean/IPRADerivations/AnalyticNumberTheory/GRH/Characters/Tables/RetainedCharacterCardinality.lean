import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.RetainedCharacterProgressionColumn
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.RetainedCharacterDyadicCycle
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Tables.RetainedCharacterColumnReindex
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Samples.PrincipalMeanFreeTable
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderEulerWeightReadback
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Totient.EulerProduct
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.GaussianRationalFubini
import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.OrderTactics
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Core.RewriteTactics
import IPRADerivations.Core.EvalTactics
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.QSumTactics

/-! Compare the two exact orders of summation of the actual augmented
character table over all residues. -/

set_option autoImplicit false
set_option maxHeartbeats 820000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCharacterCardinality

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi totBody inst2_tot)
open LeanProofs.IPRA.AnalyticNumberTheory.EulerProduct (phi_one)
open LeanProofs.IPRA.Foundations.FiniteSetExponential (rem_of_lt)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusNumerator radius_numerator_norm radius_represents)
open GaussianRationalHorner (qadd qadd_canonical qzero ofGaussian_canonical subst_qzero)
open GaussianRationalFubini (row rowFirst column columnFirst column_first_succ fubini zero_body_sum)
open GaussianRationalFiniteSum (sum sum_canonical)
open GaussianRationalSyntheticDivision (qadd_congr qsub_congr qadd_sub_cancel qzero_add qone)
open GaussianRationalNaturalScale (natScale natScale_as_product natural_point_add)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_radius_mono_same distance_symmetric
  distance_triangle_same)
open GaussianRationalMetric (distanceBounded bounded bounded_to_cleared)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalReconstruction (qsub_zero_right)
open GaussianRationalPowerDifference (distance_refl_zero)
open GaussianRootSchedule (binaryLength binary_length_correct)
open GeneratedExponentTables (count subst_count block subst_block)
open RetainedCharacterColumnReindex (augmentedSample subst_augmentedSample augmented_sample_retained
  augmented_sample_principal sample_body_at augmented_sum)
open RetainedCharacterColumn (characterColumn character_column_at_identity character_column_at_nonunit)
open RetainedCharacterColumnCancellation (columnPrecision nonidentity_column_dyadic)
open RetainedCharacterDyadicCycle (cycleSamplePrecision cycle_dyadic)
open RetainedCharacterCycle (cycleSum modulus_at_least_two)
open CharacterRootPhaseCutoffs (phasePrecisionFloor subst_phasePrecisionFloor)
open GaussianRationalMetric (qsub)
open GaussianReciprocalHorner (qmul_one_right)
open ChangedLevelCharacterSamples (table_sample_at)
open NonprincipalExponentCoefficient (valueTable subst_valueTable subst_naturalPoint)
open PrimeRemainderEulerWeightReadback (natural_zero natural_congr)
open StandardGaussianFiniteFolds (naturalPoint)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem natural_add (a b : PTm n) : Γ ⊢[PRAAx] qadd (naturalPoint a) (naturalPoint b) ≐ naturalPoint (a+b) :=
  (qadd_congr (PrincipalMeanFreeTable.natural_radius a).eqSymm (PrincipalMeanFreeTable.natural_radius b).eqSymm).eqTrans
    ((natural_point_add a b).eqTrans (PrincipalMeanFreeTable.natural_radius (a+b)))

private def natBody (f : PTm 2) : PTm 2 := naturalPoint (inst2 f (var 0) (var 1))

private theorem nat_body_at (f : PTm 2) (j x : PTm n) :
    inst2 (natBody f) j x = naturalPoint (inst2 f j x) := by
  simp only [natBody,inst2,subst_naturalPoint,subst_reindex2,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]

/-- A Gaussian sum of canonical natural rows is the natural embedding of
exactly the same bounded primitive-recursive sum. -/
private theorem natural_sum (f : PTm 2) (M x : PTm n) :
    Γ ⊢[PRAAx] sum (natBody f) M x ≐ naturalPoint (ap2 (sumF f) M x) := by
  ipra_qfind_at M with (sum (natBody f) (var 0) (Syn.shift x) ≐
      naturalPoint (ap2 (sumF f) (var 0) (Syn.shift x)))
    (by trivial) [GaussianRationalFiniteSum.subst_sum, subst_naturalPoint, subst_ap2]
  · exact (GaussianRationalFiniteSum.sum_zero _ _).eqTrans
      (natural_zero.eqSymm.eqTrans (natural_congr (LeanProofs.IPRA.sum_zero f x).eqSymm))
  · ipra_step [ih]
    let j : PTm (n+1) := var 0
    let v := Syn.shift x
    let Δ := (sum (natBody f) j v ≐ naturalPoint (ap2 (sumF f) j v)) :: Γ.map Fm.shift
    have step := GaussianRationalFiniteSum.sum_succ (Γ := Δ) (natBody f) j v
    rw [nat_body_at] at step
    exact step.eqTrans ((qadd_congr ih (.eqRefl _)).eqTrans
      ((natural_add _ _).eqTrans (natural_congr (LeanProofs.IPRA.sum_succ f j v).eqSymm)))

private def characterMatrix : PTm 3 := augmentedSample (fstT (var 2)) (sndT (var 2)) (var 0) (var 1)

private theorem matrix_at (q p i j : PTm n) :
    Γ ⊢[PRAAx] inst3 characterMatrix i j (pairT q p) ≐ augmentedSample q p i j := by
  ipra_eval [characterMatrix, subst_augmentedSample]

private theorem row_at (q p i : PTm n) :
    Γ ⊢[PRAAx] row characterMatrix i (succ (count q)) (pairT q p) ≐ characterColumn q p i := by
  refine (?_ : Γ ⊢[PRAAx] row characterMatrix i (succ (count q)) (pairT q p) ≐
      sum RetainedCharacterColumnReindex.sampleBody (succ (count q))
        (RetainedCharacterColumnReindex.data q p i zero)).eqTrans (augmented_sum q p i zero)
  ipra_qsum_congr using [RetainedCharacterColumnReindex.subst_data]
  exact (matrix_at _ _ _ _).eqTrans (sample_body_at _ _ _ zero _).eqSymm

/-- A retained column reads back the actual unshifted packet cycle. -/
theorem retained_column_cycle (q p j : PTm n) (hq : Γ ⊢[PRAAx] le one q) (hj : Γ ⊢[PRAAx] lt j (count q)) :
    let T := entry (block q) j
    Γ ⊢[PRAAx] column characterMatrix j q (pairT q p) ≐ cycleSum (sndT T) q (fstT T) p := by
  intro T
  unfold cycleSum
  ipra_qsum_congr [upper] with [hq, hj] using [T, subst_block, subst_entry, subst_valueTable, subst_count]
  let sh (x : PTm n) := Syn.shift x
  let t := entry (block (sh q)) (sh j)
  let V := valueTable (sndT t) (sh q) (fstT t) (sh p)
  have qpos := Common.pos_of_one_le hq
  have original := (matrix_at (sh q) (sh p) (var 0) (sh j)).eqTrans
    (augmented_sample_retained (sh q) (sh p) (var 0) (sh j) hj)
  have tab := (entry_congr (.eqRefl V) (rem_of_lt qpos upper).eqSymm).eqTrans
    (table_sample_at (sh q) (sh j) (sh p) (var 0) qpos)
  let Δ := lt (var 0) (sh q) :: Γ.map Fm.shift
  change Δ ⊢[PRAAx] inst3 characterMatrix (var 0) (sh j) (pairT (sh q) (sh p)) ≐
    Syn.subst ![var 0, V] (entry (var 1 : PTm 2) (var 0))
  simpa only [Δ, sh, Syn.shift, subst_entry, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one] using
    original.eqTrans tab.eqSymm

/-- The final principal column is the totient of the actual modulus. -/
theorem principal_column_totient (q p : PTm n) :
    Γ ⊢[PRAAx] column characterMatrix (count q) q (pairT q p) ≐ naturalPoint (phi q) := by
  refine (?_ : Γ ⊢[PRAAx] column characterMatrix (count q) q (pairT q p) ≐
      sum (natBody totBody) q q).eqTrans (natural_sum totBody q q)
  ipra_qsum_congr using [subst_count]
  rw [nat_body_at, inst2_tot]
  exact (matrix_at _ _ _ _).eqTrans (augmented_sample_principal _ _ _)

private def unitSelector : PTm 2 := natBody (LeanProofs.IPRA.dB (var 1))

private theorem selector_at (C i : PTm n) :
    Γ ⊢[PRAAx] inst2 unitSelector i (pairT one C) ≐ naturalPoint (eqb one i*C) := by
  unfold unitSelector
  rw [nat_body_at]
  simpa only [LeanProofs.IPRA.dB, inst2, PTm.subst_mul, subst_eqb, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one] using
    natural_congr (congrMul (Common.congrEqb (fst_pair one C) (.eqRefl i)) (snd_pair one C))

private theorem selector_sum (q C : PTm n) (hq : Γ ⊢[PRAAx] le two q) :
    Γ ⊢[PRAAx] sum unitSelector q (pairT one C) ≐ naturalPoint C :=
  (natural_sum _ q (pairT one C)).eqTrans (natural_congr
    (by simpa only [inst2,Syn.subst_var,Matrix.cons_val_one,Matrix.cons_val_zero] using
      (LeanProofs.IPRA.sum_delta (Γ := Γ) (var 1 : PTm 2) (x := C) hq)))

private theorem distance_to_zero (z A p : PTm n) (hz : Γ ⊢[PRAAx] GaussianRationalHorner.canonical z)
    (h : Γ ⊢[PRAAx] bounded z A (unit p)) : Γ ⊢[PRAAx] distanceBounded z qzero A (unit p) :=
  bound_congr (qsub_zero_right z hz).eqSymm (.eqRefl _) (.eqRefl _) h

private theorem row_against_selector (q p i u : PTm n) (hq : Γ ⊢[PRAAx] le two q)
    (hi : Γ ⊢[PRAAx] lt i q) (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor (columnPrecision q u)) p) :
    Γ ⊢[PRAAx] distanceBounded (row characterMatrix i (succ (count q)) (pairT q p))
      (inst2 unitSelector i (pairT one (succ (count q)))) one (unit u) := by
  let C := succ (count q)
  let E := unit u
  let v := inst2 unitSelector i (pairT one C)
  have qpos := Common.pos_of_one_le (le_trans Common.one_le_two hq)
  have ri := rem_of_lt qpos hi
  have ro := rem_of_lt qpos hq
  have hE := unit_positive (Γ := Γ) u
  have read := row_at (Γ := Γ) q p i
  ipra_rcases eq_or_ne one i as h | h with [hq, hi, hp, qpos, ri, ro, hE, read]
  · let Δ := (one ≐ i) :: Γ
    have atOne := character_column_at_identity q p i qpos (ri.eqTrans (h.eqSymm.eqTrans ro.eqSymm))
    have natural : Δ ⊢[PRAAx] natScale C qone ≐ naturalPoint C :=
      (natScale_as_product C qone).eqTrans
        ((qmul_one_right _ (ofGaussian_canonical _ _ (le_refl one))).eqTrans
          (PrincipalMeanFreeTable.natural_radius C))
    have rhs : Δ ⊢[PRAAx] v ≐ naturalPoint C :=
      (selector_at C i).eqTrans (natural_congr ((congrMul (eqb_of_eq h) (.eqRefl C)).eqTrans (one_mul C)))
    exact distance_radius_mono_same hE (zero_le _)
      (distance_congr (read.eqTrans (atOne.eqTrans natural)).eqSymm rhs.eqSymm (.eqRefl _) (.eqRefl _)
        (distance_refl_zero (naturalPoint C) E hE))
  · let Δ := neg (one ≐ i) :: Γ
    have rhs : Δ ⊢[PRAAx] v ≐ qzero :=
      (selector_at C i).eqTrans
        ((natural_congr ((congrMul (eqb_of_ne h) (.eqRefl C)).eqTrans (zero_mul C))).eqTrans natural_zero)
    have hne : Δ ⊢[PRAAx] neg (rem i q ≐ rem one q) := by
      ipra_enter [heq] with [h, ro, ri]
      exact h.impE (ro.eqSymm.eqTrans (heq.eqSymm.eqTrans ri))
    ipra_rcases eq_or_ne (gcd i q) one as hc | hnc with [hq, hp, qpos, hE, read, rhs, hne]
    · exact distance_congr read.eqSymm rhs.eqSymm (.eqRefl _) (.eqRefl _)
        (distance_to_zero (characterColumn q p i) one u (qadd_canonical _ _)
          (nonidentity_column_dyadic q p i u hq hc hne hp))
    · have z := character_column_at_nonunit q p i qpos hnc
      exact distance_radius_mono_same hE (zero_le _)
        (distance_congr (read.eqTrans z).eqSymm rhs.eqSymm (.eqRefl _) (.eqRefl _)
          (distance_refl_zero qzero E hE))

/-- Summing the residue rows reads the size of the actual augmented
character table up to q dyadic units. -/
theorem residue_total (q p u : PTm n) (hq : Γ ⊢[PRAAx] le two q)
    (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor (columnPrecision q u)) p) :
    Γ ⊢[PRAAx] distanceBounded (rowFirst characterMatrix q (succ (count q)) (pairT q p))
      (naturalPoint (succ (count q))) q (unit u) := by
  let C := succ (count q)
  refine distance_congr (.eqRefl _) (selector_sum q C hq) (Common.mul_one_right q) (.eqRefl _) ?_
  ipra_qsum_dist one (unit u) [hi] with [hq, hp]
    using [C, subst_count, subst_phasePrecisionFloor, RetainedCharacterColumnCancellation.subst_columnPrecision]
  exact row_against_selector _ _ _ _ hq hi hp

/-- Summing the character columns reads the totient up to one dyadic
unit per retained nonprincipal column. -/
theorem character_total (q p u : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hp : Γ ⊢[PRAAx] le (cycleSamplePrecision q u) p) :
    Γ ⊢[PRAAx] distanceBounded (columnFirst characterMatrix q (succ (count q)) (pairT q p))
      (naturalPoint (phi q)) (count q) (unit u) := by
  let X := pairT q p
  let Z := column characterMatrix (count q) q X
  have hU := unit_positive (Γ := Γ) u
  have pre : Γ ⊢[PRAAx] distanceBounded (columnFirst characterMatrix q (count q) (pairT q p))
      (sum (qzero : PTm 2) (count q) zero) (count q*one) (unit u) := by
    ipra_qsum_dist one (unit u) [hj] with [hq, hp]
      using [subst_count, RetainedCharacterDyadicCycle.subst_cycleSamplePrecision, subst_qzero]
    have hq' := Common.pos_of_one_le hq
    simpa only [cycleSum, Syn.shift] using
      distance_congr (retained_column_cycle (Syn.shift q) (Syn.shift p) (var 0) hq hj).eqSymm
        (.eqRefl _) (.eqRefl _) (.eqRefl _)
        (distance_to_zero _ one (Syn.shift u) (sum_canonical _ _ _)
          (cycle_dyadic (Syn.shift q) (var 0) (Syn.shift p) (Syn.shift u) hq' hj hp))
  have joined := GaussianNameArithmetic.sum_distance _ _ _ _ _ _ _ hU pre (distance_refl_zero Z (unit u) hU)
  have last : Γ ⊢[PRAAx] qadd (sum (qzero : PTm 2) (count q) zero) Z ≐ naturalPoint (phi q) :=
    (qadd_congr (zero_body_sum (count q) zero) (.eqRefl Z)).eqTrans
      ((qzero_add Z (sum_canonical _ _ _)).eqTrans (principal_column_totient q p))
  exact distance_congr (column_first_succ characterMatrix q (count q) X).eqSymm last
    ((congrAdd (Common.mul_one_right _) (.eqRefl zero)).eqTrans (add_zero _)) (.eqRefl _) joined

private theorem half_distinct {a b : PTm n} (hlt : Γ ⊢[PRAAx] lt a b)
    (h : Γ ⊢[PRAAx] distanceBounded (naturalPoint a) (naturalPoint b) one two) : Γ ⊢[PRAAx] Fm.bot := by
  let m := monus b a
  have positive : Γ ⊢[PRAAx] le one m := Common.one_le_monus_of_lt a b hlt
  have mCan : Γ ⊢[PRAAx] GaussianRationalHorner.canonical (naturalPoint m) := ofGaussian_canonical _ _ (le_refl one)
  have sumEq : Γ ⊢[PRAAx] qadd (naturalPoint a) (naturalPoint m) ≐ naturalPoint b :=
    (natural_add a m).eqTrans (natural_congr (eq_add_of_le (le_of_lt hlt)).eqSymm)
  have subEq : Γ ⊢[PRAAx] qsub (naturalPoint b) (naturalPoint a) ≐ naturalPoint m :=
    (qsub_congr sumEq.eqSymm (.eqRefl _)).eqTrans (qadd_sub_cancel _ _ mCan)
  have near := bound_congr subEq (.eqRefl _) (.eqRefl _) (distance_symmetric _ _ _ _ Common.one_le_two h)
  have cleared := bounded_to_cleared (naturalPoint m) (radiusNumerator m) one one two (le_refl one) Common.one_le_two
    (radius_represents m one (le_refl one)) near
  have strong : Γ ⊢[PRAAx] le ((two*two)*(m*m)) one :=
    le_congr (congrMul (.eqRefl _) (radius_numerator_norm m)) (by ipra_ring) cleared
  have four : Γ ⊢[PRAAx] le (two*two) ((two*two)*(m*m)) :=
    le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_left (two*two) (Common.mul_le_mul positive positive))
  exact le_lt_absurd _ (by ipra_le! with [four, strong]) (le_refl two)

private theorem natural_eq_of_half (a b : PTm n)
    (h : Γ ⊢[PRAAx] distanceBounded (naturalPoint a) (naturalPoint b) one two) : Γ ⊢[PRAAx] a ≐ b := by
  refine .orE (lt_or_le a b) ?_ ?_
  · exact .botE _ (half_distinct Prf.hyp0 h.wk)
  · refine .orE (lt_or_eq_of_le Prf.hyp0) ?_ (Prf.hyp0.eqSymm)
    exact .botE _ (half_distinct Prf.hyp0 (distance_symmetric _ _ _ _ Common.one_le_two h.wk.wk))

private theorem count_at_least_two (q : PTm n) (hq : Γ ⊢[PRAAx] le two q) :
    Γ ⊢[PRAAx] succ (count q) ≐ phi q := by
  let C := succ (count q)
  let S := q+count q
  let B := binaryLength S
  let u := succ B
  let P := phasePrecisionFloor (columnPrecision q u)
  let K := cycleSamplePrecision q u
  let p := P+K
  let M := rowFirst characterMatrix q C (pairT q p)
  have horizontal := residue_total q p u hq (le_add_right P K)
  have vertical := character_total q p u (by ipra_le! with [hq]) (le_add_left K P)
  have total : Γ ⊢[PRAAx] distanceBounded (naturalPoint C) (naturalPoint (phi q)) S (unit u) :=
    distance_triangle_same _ M _ _ _ _ (unit_positive u)
      (distance_symmetric _ _ _ _ (unit_positive u) horizontal)
      (distance_congr (GaussianRationalFubini.fubini characterMatrix q C (pairT q p)).eqSymm
        (.eqRefl _) (.eqRefl _) (.eqRefl _) vertical)
  have pay : Γ ⊢[PRAAx] le (S*two) (one*unit u) :=
    le_congr (.eqRefl _) ((pw_succ two B).eqSymm.eqTrans (one_mul _).eqSymm)
      (mul_le_mul_right two (binary_length_correct (Γ := Γ) S).andE₁)
  exact natural_eq_of_half C (phi q)
    (distance_radius_mono _ _ _ _ _ _ (unit_positive u) Common.one_le_two pay total)

/-- The number of actual retained exponent codes plus the appended
principal code is exactly the iPRA totient at every positive modulus. -/
theorem augmented_count_eq_totient (q : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] succ (count q) ≐ phi q := by
  ipra_rcases lt_or_le q two as small | h2 with [hq]
  · let Δ := lt q two :: Γ
    have q1 : Δ ⊢[PRAAx] q ≐ one := le_antisymm (by ipra_le! with [small]) hq
    have count0 : Δ ⊢[PRAAx] count q ≐ zero := by
      ipra_rcases zero_or_succ (count q) as hz | hs with [hq, small]
      · exact hz
      · exact .botE _ (le_lt_absurd _
          (modulus_at_least_two q zero (Common.pos_of_one_le hq) (Common.one_le_of_pos hs)) small)
    have tot : Δ ⊢[PRAAx] phi q ≐ phi one := by ipra_rw [q1]
    exact (congrSucc count0).eqTrans (phi_one.eqSymm.eqTrans tot.eqSymm)
  · exact count_at_least_two q h2

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCharacterCardinality
