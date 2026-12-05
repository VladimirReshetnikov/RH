import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.RetainedCharacterProgressionColumn
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.RetainedCharacterDyadicCycle
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Tables.RetainedCharacterColumnReindex
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Samples.PrincipalMeanFreeTable
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderEulerWeightReadback
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Totient.EulerProduct
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.GaussianRationalFubini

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
open GaussianCoefficientNameBounds (unit unit_positive subst_unit bounded_radius_mono)
open GaussianDominantPairAlgebra (radiusNumerator radiusPoint radius_numerator_norm radius_represents radius_congr radius_one)
open GaussianRationalHorner (qadd qadd_canonical qmul qzero ofGaussian_canonical subst_qzero)
open GaussianRationalFubini (row rowBody row_entry rowSumBody row_sum_at rowFirst column columnBody column_entry
  columnSumBody column_sum_at columnFirst column_first_succ fubini zero_body_sum)
open GaussianRationalFiniteSum (sum sum_canonical)
open GaussianRationalSyntheticDivision (qadd_congr qsub_congr qadd_sub_cancel qzero_add qone)
open GaussianRationalNaturalScale (natScale natScale_as_product natural_point_add)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_radius_mono_same distance_symmetric
  distance_triangle_same)
open GaussianRationalMetric (distanceBounded bounded bounded_to_cleared)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalReconstruction (qsub_zero_right)
open GaussianRationalPowerDifference (distance_refl_zero)
open GaussianRootSchedule (binaryLength binary_length_correct subst_binaryLength)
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
open GaussianRationalRiemannRefinement (termsDistance)
open ChangedLevelCharacterSamples (sample table_sample_at)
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
  have all : Γ ⊢[PRAAx] .all (sum (natBody f) (var 0) (Syn.shift x) ≐
      naturalPoint (ap2 (sumF f) (var 0) (Syn.shift x))) := by
    ipra_qfind [GaussianRationalFiniteSum.subst_sum,subst_naturalPoint,subst_ap2]
    · exact (GaussianRationalFiniteSum.sum_zero _ _).eqTrans
        (natural_zero.eqSymm.eqTrans (natural_congr (LeanProofs.IPRA.sum_zero f x).eqSymm))
    · let j : PTm (n+1) := var 0
      let v := Syn.shift x
      let Δ := (sum (natBody f) j v ≐ naturalPoint (ap2 (sumF f) j v)) :: Γ.map Fm.shift
      have step := GaussianRationalFiniteSum.sum_succ (Γ := Δ) (natBody f) j v
      rw [nat_body_at] at step
      exact step.eqTrans ((qadd_congr Prf.hyp0 (.eqRefl _)).eqTrans
        ((natural_add _ _).eqTrans (natural_congr (LeanProofs.IPRA.sum_succ f j v).eqSymm)))
  simpa only [Fm.subst_eq,GaussianRationalFiniteSum.subst_sum,subst_naturalPoint,subst_ap2,Syn.subst_var,Syn.inst_zero,
    Syn.subst_inst_shift] using all.allE M

private def characterMatrix : PTm 3 := augmentedSample (fstT (var 2)) (sndT (var 2)) (var 0) (var 1)

private theorem matrix_at (q p i j : PTm n) :
    Γ ⊢[PRAAx] inst3 characterMatrix i j (pairT q p) ≐ augmentedSample q p i j := by
  simp only [characterMatrix,inst3,subst_augmentedSample,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]
  ipra_congr (augmentedSample (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [fst_pair q p,snd_pair q p,.eqRefl i,.eqRefl j] using [subst_augmentedSample]

private theorem row_at (q p i : PTm n) :
    Γ ⊢[PRAAx] row characterMatrix i (succ (count q)) (pairT q p) ≐ characterColumn q p i := by
  let C := succ (count q)
  let x := RetainedCharacterColumnReindex.data q p i zero
  have eq : Γ ⊢[PRAAx] row characterMatrix i C (pairT q p) ≐ sum RetainedCharacterColumnReindex.sampleBody C x := by
    refine GaussianRationalFiniteSum.sum_congr_bounded _ _ C _ _ (.allI (.impI ?_))
    simp only [x,Syn.shift,subst_pairT,RetainedCharacterColumnReindex.subst_data,PTm.subst_zero]
    exact ((row_entry characterMatrix (Syn.shift i) (var 0) (pairT (Syn.shift q) (Syn.shift p))).eqTrans
      (matrix_at (Syn.shift q) (Syn.shift p) (Syn.shift i) (var 0))).eqTrans
      (sample_body_at (Syn.shift q) (Syn.shift p) (Syn.shift i) zero (var 0)).eqSymm
  exact eq.eqTrans (augmented_sum q p i zero)

/-- A retained column reads back the actual unshifted packet cycle. -/
theorem retained_column_cycle (q p j : PTm n) (hq : Γ ⊢[PRAAx] le one q) (hj : Γ ⊢[PRAAx] lt j (count q)) :
    let T := entry (block q) j
    Γ ⊢[PRAAx] column characterMatrix j q (pairT q p) ≐ cycleSum (sndT T) q (fstT T) p := by
  intro T
  unfold cycleSum
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ q _ _ (.allI (.impI ?_))
  simp only [T,Syn.shift,subst_pairT,subst_entry,subst_block,subst_valueTable,subst_sndT,subst_fstT]
  let sh (x : PTm n) := Syn.shift x
  let i : PTm (n+1) := var 0
  let Δ := lt i (sh q)::Γ.map Fm.shift
  let t := entry (block (sh q)) (sh j)
  let V := valueTable (sndT t) (sh q) (fstT t) (sh p)
  have upper : Δ ⊢[PRAAx] lt i (sh q) := Prf.hyp0
  have qpos := Common.pos_of_one_le ((Order.shift_one_le hq).wk (ψ := lt i (sh q)))
  have live : Δ ⊢[PRAAx] lt (sh j) (count (sh q)) := by
    simpa only [Δ,sh,Syn.shift,subst_count] using (Order.shift_lt hj).wk
  have original := (column_entry (Γ := Δ) characterMatrix i (sh j) (pairT (sh q) (sh p))).eqTrans
    ((matrix_at (sh q) (sh p) i (sh j)).eqTrans (augmented_sample_retained (sh q) (sh p) i (sh j) live))
  have tab := (entry_congr (Γ := Δ) (.eqRefl V) (rem_of_lt qpos upper).eqSymm).eqTrans
    (table_sample_at (sh q) (sh j) (sh p) i qpos)
  change Δ ⊢[PRAAx] inst2 (columnBody characterMatrix) i (pairT (sh j) (pairT (sh q) (sh p))) ≐
    Syn.subst ![i,V] (entry (var 1 : PTm 2) (var 0))
  simpa only [subst_entry,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one] using original.eqTrans tab.eqSymm

/-- The final principal column is the totient of the actual modulus. -/
theorem principal_column_totient (q p : PTm n) :
    Γ ⊢[PRAAx] column characterMatrix (count q) q (pairT q p) ≐ naturalPoint (phi q) := by
  have eq : Γ ⊢[PRAAx] column characterMatrix (count q) q (pairT q p) ≐ sum (natBody totBody) q q := by
    refine GaussianRationalFiniteSum.sum_congr_bounded _ _ q _ _ (.allI (.impI ?_))
    simp only [Syn.shift,subst_pairT,subst_count,nat_body_at,inst2_tot]
    exact ((column_entry characterMatrix (var 0) (count (Syn.shift q)) (pairT (Syn.shift q) (Syn.shift p))).eqTrans
      (matrix_at (Syn.shift q) (Syn.shift p) (var 0) (count (Syn.shift q)))).eqTrans
      (augmented_sample_principal (Syn.shift q) (Syn.shift p) (var 0))
  exact eq.eqTrans (natural_sum totBody q q)

private def unitSelector : PTm 2 := natBody (LeanProofs.IPRA.dB (var 1))

private theorem selector_at (C i : PTm n) :
    Γ ⊢[PRAAx] inst2 unitSelector i (pairT one C) ≐ naturalPoint (eqb one i*C) := by
  unfold unitSelector
  rw [nat_body_at]
  simp only [LeanProofs.IPRA.dB,inst2,subst_eqb,subst_fstT,subst_sndT,PTm.subst_mul,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  exact natural_congr (congrMul (Common.congrEqb (fst_pair one C) (.eqRefl i)) (snd_pair one C))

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
  let F := characterColumn q p i
  have qpos := Common.pos_of_one_le (le_trans Common.one_le_two hq)
  have ri := rem_of_lt qpos hi
  have ro := rem_of_lt qpos hq
  have hE := unit_positive (Γ := Γ) u
  have read := row_at (Γ := Γ) q p i
  have exact_dist (z : PTm n) : Γ ⊢[PRAAx] distanceBounded z z one E :=
    distance_radius_mono_same hE (zero_le one) (distance_refl_zero z E hE)
  refine .orE (eq_or_ne one i) ?_ ?_
  · let Δ := (one ≐ i)::Γ
    have h : Δ ⊢[PRAAx] one ≐ i := Prf.hyp0
    have atOne := character_column_at_identity q p i qpos.wk (ri.wk.eqTrans (h.eqSymm.eqTrans ro.wk.eqSymm))
    have natural : Δ ⊢[PRAAx] natScale C qone ≐ naturalPoint C :=
      (natScale_as_product C qone).eqTrans
        ((qmul_one_right _ (ofGaussian_canonical _ _ (le_refl one))).eqTrans (PrincipalMeanFreeTable.natural_radius C))
    have rhs : Δ ⊢[PRAAx] v ≐ naturalPoint C := (selector_at C i).eqTrans (natural_congr
      ((congrMul (eqb_of_eq h) (.eqRefl C)).eqTrans (one_mul C)))
    exact distance_congr ((read.wk.eqTrans atOne).eqTrans natural).eqSymm rhs.eqSymm
      (.eqRefl _) (.eqRefl _) (exact_dist (naturalPoint C)).wk
  · let Δ := neg (one ≐ i)::Γ
    have h : Δ ⊢[PRAAx] neg (one ≐ i) := Prf.hyp0
    have rhs : Δ ⊢[PRAAx] v ≐ qzero := (selector_at C i).eqTrans ((natural_congr
      ((congrMul (eqb_of_ne h) (.eqRefl C)).eqTrans (zero_mul C))).eqTrans natural_zero)
    have hne : Δ ⊢[PRAAx] neg (rem i q ≐ rem one q) := .impI
      (.impE h.wk (ro.wk.wk.eqSymm.eqTrans (Prf.hyp0.eqSymm.eqTrans ri.wk.wk)))
    refine .orE (eq_or_ne (gcd i q) one) ?_ ?_
    · have small := nonidentity_column_dyadic q p i u hq.wk.wk Prf.hyp0 hne.wk hp.wk.wk
      exact distance_congr read.wk.wk.eqSymm rhs.wk.eqSymm (.eqRefl _) (.eqRefl _)
        (distance_to_zero F one u (qadd_canonical _ _) small)
    · have z := character_column_at_nonunit (Γ := neg (gcd i q ≐ one)::Δ) q p i qpos.wk.wk Prf.hyp0
      exact distance_congr (read.wk.wk.eqTrans z).eqSymm rhs.wk.eqSymm (.eqRefl _) (.eqRefl _) (exact_dist qzero).wk.wk

/-- Summing the residue rows reads the size of the actual augmented
character table up to q dyadic units. -/
theorem residue_total (q p u : PTm n) (hq : Γ ⊢[PRAAx] le two q)
    (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor (columnPrecision q u)) p) :
    Γ ⊢[PRAAx] distanceBounded (rowFirst characterMatrix q (succ (count q)) (pairT q p))
      (naturalPoint (succ (count q))) q (unit u) := by
  let C := succ (count q)
  let f := rowSumBody characterMatrix
  let x := pairT C (pairT q p)
  let y := pairT one C
  have rows : Γ ⊢[PRAAx] termsDistance f unitSelector q x y one (unit u) := by
    refine .allI (.impI ?_)
    let sh (z : PTm n) := Syn.shift z
    let i : PTm (n+1) := var 0
    let Δ := lt i (sh q)::Γ.map Fm.shift
    have hq' : Δ ⊢[PRAAx] le two (sh q) := by
      simpa only [Δ,sh,Syn.shift,two,one,PTm.subst_succ,PTm.subst_zero] using (Order.shift_le hq).wk
    have hp' : Δ ⊢[PRAAx] le (phasePrecisionFloor (columnPrecision (sh q) (sh u))) (sh p) := by
      simpa only [Δ,sh,Syn.shift,subst_phasePrecisionFloor,RetainedCharacterColumnCancellation.subst_columnPrecision]
        using (Order.shift_le hp).wk
    have point := row_against_selector (sh q) (sh p) i (sh u) hq' Prf.hyp0 hp'
    have read := row_sum_at (Γ := Δ) characterMatrix i (succ (count (sh q))) (pairT (sh q) (sh p))
    simpa only [f,x,y,C,i,Δ,sh,Syn.shift,subst_pairT,subst_count,subst_unit,one,PTm.subst_succ,PTm.subst_zero]
      using distance_congr read.eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _) point
  exact distance_congr (.eqRefl _) (selector_sum q C hq) (Common.mul_one_right q) (.eqRefl _)
    (GaussianRationalRiemannRefinement.sum_distance f unitSelector q x y one (unit u) (unit_positive u) rows)

/-- Summing the character columns reads the totient up to one dyadic
unit per retained nonprincipal column. -/
theorem character_total (q p u : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hp : Γ ⊢[PRAAx] le (cycleSamplePrecision q u) p) :
    Γ ⊢[PRAAx] distanceBounded (columnFirst characterMatrix q (succ (count q)) (pairT q p))
      (naturalPoint (phi q)) (count q) (unit u) := by
  let f := columnSumBody characterMatrix
  let X := pairT q p
  let x := pairT q X
  let Z := column characterMatrix (count q) q X
  let T := naturalPoint (phi q)
  let U := unit u
  have hU := unit_positive (Γ := Γ) u
  have rows : Γ ⊢[PRAAx] termsDistance f (qzero : PTm 2) (count q) x zero one U := by
    refine .allI (.impI ?_)
    let sh (z : PTm n) := Syn.shift z
    let j : PTm (n+1) := var 0
    let Δ := lt j (sh (count q))::Γ.map Fm.shift
    have hi : Δ ⊢[PRAAx] lt j (sh (count q)) := Prf.hyp0
    have binding : sh (count q) = count (sh q) := by simp only [sh,Syn.shift,subst_count]
    have hj : Δ ⊢[PRAAx] lt j (count (sh q)) := binding ▸ hi
    have hp' : Δ ⊢[PRAAx] le (cycleSamplePrecision (sh q) (sh u)) (sh p) := by
      simpa only [Δ,sh,Syn.shift,RetainedCharacterDyadicCycle.subst_cycleSamplePrecision] using (Order.shift_le hp).wk
    have hq' : Δ ⊢[PRAAx] le one (sh q) := (Order.shift_one_le hq).wk
    have cyc := cycle_dyadic (sh q) j (sh p) (sh u) (Common.pos_of_one_le hq') hj hp'
    have read := (column_sum_at (Γ := Δ) characterMatrix j (sh q) (pairT (sh q) (sh p))).eqTrans
      (retained_column_cycle (sh q) (sh p) j hq' hj)
    have canonical : Δ ⊢[PRAAx] GaussianRationalHorner.canonical
        (cycleSum (sndT (entry (block (sh q)) j)) (sh q) (fstT (entry (block (sh q)) j)) (sh p)) := sum_canonical _ _ _
    have near := distance_congr read.eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _) (distance_to_zero _ one (sh u) canonical cyc)
    simpa only [f,X,x,U,j,Δ,sh,Syn.shift,inst2,subst_qzero,subst_pairT,subst_unit,PTm.subst_succ,PTm.subst_zero,one]
      using near
  have pre := distance_congr (.eqRefl _) (zero_body_sum (count q) zero) (.eqRefl _) (.eqRefl _)
    (GaussianRationalRiemannRefinement.sum_distance f (qzero : PTm 2) (count q) x zero one U hU rows)
  have joined := GaussianNameArithmetic.sum_distance _ _ _ _ _ _ _ hU pre (distance_refl_zero Z U hU)
  have last : Γ ⊢[PRAAx] qadd qzero Z ≐ T :=
    (qzero_add Z (sum_canonical _ _ _)).eqTrans (principal_column_totient q p)
  exact distance_congr (column_first_succ characterMatrix q (count q) X).eqSymm last
    ((add_zero _).eqTrans (Common.mul_one_right _)) (.eqRefl _) joined

private theorem half_distinct {a b : PTm n} (hlt : Γ ⊢[PRAAx] lt a b)
    (h : Γ ⊢[PRAAx] distanceBounded (naturalPoint a) (naturalPoint b) one two) : Γ ⊢[PRAAx] Fm.bot := by
  let m := monus b a
  have positive : Γ ⊢[PRAAx] le one m := Common.one_le_monus_of_lt a b hlt
  have mCan : Γ ⊢[PRAAx] GaussianRationalHorner.canonical (naturalPoint m) := ofGaussian_canonical _ _ (le_refl one)
  have sumEq : Γ ⊢[PRAAx] qadd (naturalPoint a) (naturalPoint m) ≐ naturalPoint b :=
    (natural_add a m).eqTrans (natural_congr (eq_add_of_le (le_of_lt hlt)).eqSymm)
  have subEq : Γ ⊢[PRAAx] qsub (naturalPoint b) (naturalPoint a) ≐ naturalPoint m :=
    (qsub_congr sumEq.eqSymm (.eqRefl _)).eqTrans (qadd_sub_cancel _ _ mCan)
  have near := bound_congr subEq (.eqRefl _) (.eqRefl _)
    (distance_symmetric _ _ _ _ Common.one_le_two h)
  have cleared := bounded_to_cleared (naturalPoint m) (radiusNumerator m) one one two (le_refl one) Common.one_le_two
    (radius_represents m one (le_refl one)) near
  have strong : Γ ⊢[PRAAx] le ((two*two)*(m*m)) one :=
    le_congr (congrMul (.eqRefl _) (radius_numerator_norm m)) (by ipra_ring) cleared
  have four : Γ ⊢[PRAAx] le (two*two) ((two*two)*(m*m)) :=
    le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_left (two*two) (Common.mul_le_mul positive positive))
  have htwo : Γ ⊢[PRAAx] le two (two*two) := le_of_eq_add (d := two) (by ipra_ring)
  exact le_lt_absurd _ (le_trans htwo (le_trans four strong)) (le_refl two)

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
  have vertical := character_total q p u (le_trans Common.one_le_two hq) (le_add_left K P)
  have eq := GaussianRationalFubini.fubini (Γ := Γ) characterMatrix q C (pairT q p)
  have total : Γ ⊢[PRAAx] distanceBounded (naturalPoint C) (naturalPoint (phi q)) S (unit u) :=
    distance_triangle_same _ M _ _ _ _ (unit_positive u)
      (distance_symmetric _ _ _ _ (unit_positive u) horizontal)
      (distance_congr eq.eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _) vertical)
  have pay : Γ ⊢[PRAAx] le (S*two) (one*unit u) :=
    le_congr (.eqRefl _) ((pw_succ two B).eqSymm.eqTrans (one_mul _).eqSymm)
      (mul_le_mul_right two (binary_length_correct S).andE₁)
  exact natural_eq_of_half C (phi q)
    (distance_radius_mono _ _ _ _ _ _ (unit_positive u) Common.one_le_two pay total)

/-- The number of actual retained exponent codes plus the appended
principal code is exactly the iPRA totient at every positive modulus. -/
theorem augmented_count_eq_totient (q : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] succ (count q) ≐ phi q := by
  refine .orE (lt_or_le q two) ?_ (count_at_least_two q Prf.hyp0)
  let Δ := lt q two::Γ
  have small : Δ ⊢[PRAAx] lt q two := Prf.hyp0
  have q1 : Δ ⊢[PRAAx] q ≐ one := le_antisymm (Order.le_of_lt_succ small) hq.wk
  have count0 : Δ ⊢[PRAAx] count q ≐ zero := by
    refine .orE (zero_or_succ (count q)) Prf.hyp0 ?_
    have positive : (count q ≐ succ (pred (count q)))::Δ ⊢[PRAAx] le one (count q) := Common.one_le_of_pos Prf.hyp0
    have twoQ := modulus_at_least_two q zero (Common.pos_of_one_le hq.wk.wk) positive
    exact .botE _ (le_lt_absurd _ twoQ small.wk)
  have tot : Δ ⊢[PRAAx] phi q ≐ phi one := by
    ipra_congr (phi (var 0) : PTm 1) with [q1] using [subst_ap2]
  exact (congrSucc count0).eqTrans (phi_one.eqSymm.eqTrans tot.eqSymm)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCharacterCardinality
