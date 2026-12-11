import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryFactorialPrimeSupport
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryEulerRealRetiming
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryEulerPrimeProjection
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.RetainedInvolutionWeightedSum
import IPRADerivations.Analysis.Names.Differences.GaussianNamedDifference
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Tables.RetainedCharacterColumnReindex

/-! The original retained and principal factorial corrections both
linearize to a prime sum at one common pair of observation clocks. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryEulerPrimeCutoff

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.EulerProduct (eB)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (isP isP_01 prime_of_isP)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_one sel_zero)
open LeanProofs.IPRA.Foundations.BoundedFormulas (at1 at1_subst)
open LeanProofs.IPRA.Foundations.BoundedSyntax (pack projections projections_pack subst_pack)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open Products (fact)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalHorner (qzero qadd qmul)
open GaussianRationalMetric (qsub qnegative qnegative_canonical distanceBounded)
open GaussianRationalReciprocal (qone)
open GaussianRationalSyntheticDivision (qsub_congr qadd_congr qmul_congr qmul_zero_right)
open GaussianReciprocalHorner (qadd_commutative qadd_zero_right)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono_same)
open GaussianRationalPowerDifference (distance_refl_zero)
open GaussianRationalFiniteSum (sum)
open GaussianRationalRiemannRefinement (termsDistance sum_distance)
open CountedDiskMercatorLogCell (realTwice real_twice_distance)
open CountedDiskNormLogLinearFold (linearBody linear_at)
open ComplexQuarticVariation (weight)
open RetainedCharacterColumnReindex (augmentedSample augmented_sample_retained augmented_sample_principal)
open GeneratedExponentTables (count subst_count)
open GaussianEulerCorrection (correctionRows factor_at factor_inactive factor_active)
open OrdinaryEulerFactorMargins (factorLinearSum)
open OrdinaryFactorialPrimeSupport (prefix_mask linear_prefix)
open CharacterRootPhaseCutoffs (phasePrecisionFloor productBudget)
open OrdinaryEulerRealRetiming (retained_retiming principal_retiming)
open OrdinaryEulerPrimeProjection
  (negativeRealTwice project_congr project_zero projectBody project_at sum_project
    primeWeightBody primeWeightData subst_primeWeightData prime_weight_at)
open RetainedInvolutionWeightedSum (eulerBody euler_body_at parameters subst_parameters)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def value (q o c L a b i : PTm n) : PTm n :=
  qmul (augmentedSample q c i o) (weight L a b i)

private def row (q o c L a b i : PTm n) : PTm n :=
  sel (isP i) (realTwice (qnegative (value q o c L a b i))) qzero

ipra_subst value [RetainedCharacterColumnReindex.subst_augmentedSample, ComplexQuarticVariation.subst_weight]
ipra_subst row [sel, FactorVector.subst_isP, CountedDiskMercatorLogCell.subst_realTwice,
  GaussianRationalMetric.subst_qnegative, GaussianRationalHorner.subst_qzero]

private def field (j : Fin 6) (x : PTm n) : PTm n := at1 (projections 6 j) x

private def data (q o c L a b : PTm n) : PTm n := pack ![q,o,c,L,a,b]

ipra_subst data [subst_pack]

private def body : PTm 2 :=
  let x := var 1
  row (field 0 x) (field 1 x) (field 2 x) (field 3 x) (field 4 x) (field 5 x) (var 0)

private theorem row_at (q o c L a b i : PTm n) :
    Γ ⊢[PRAAx] inst2 body i (data q o c L a b) ≐ row q o c L a b i := by
  let vs : Fin 6 → PTm n := ![q,o,c,L,a,b]
  simp only [body, inst2, subst_row, field, at1_subst, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  change Γ ⊢[PRAAx] row (field 0 (pack vs)) (field 1 (pack vs)) (field 2 (pack vs))
    (field 3 (pack vs)) (field 4 (pack vs)) (field 5 (pack vs)) i ≐ _
  have e0 : Γ ⊢[PRAAx] field 0 (pack vs) ≐ q := projections_pack vs 0
  have e1 : Γ ⊢[PRAAx] field 1 (pack vs) ≐ o := projections_pack vs 1
  have e2 : Γ ⊢[PRAAx] field 2 (pack vs) ≐ c := projections_pack vs 2
  have e3 : Γ ⊢[PRAAx] field 3 (pack vs) ≐ L := projections_pack vs 3
  have e4 : Γ ⊢[PRAAx] field 4 (pack vs) ≐ a := projections_pack vs 4
  have e5 : Γ ⊢[PRAAx] field 5 (pack vs) ≐ b := projections_pack vs 5
  ipra_congr (row (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) : PTm 7)
    with [e0, e1, e2, e3, e4, e5, Prf.eqRefl i] using [subst_row]

def primeLinearSum (q o c L a b M : PTm n) : PTm n := sum body (succ M) (data q o c L a b)

ipra_subst primeLinearSum [subst_data, GaussianRationalFiniteSum.subst_sum]

private theorem real_congr {w z : PTm n} (h : Γ ⊢[PRAAx] w ≐ z) :
    Γ ⊢[PRAAx] realTwice w ≐ realTwice z :=
  qmul_congr (.eqRefl _) (RationalGaussianRealPart.embed_congr (congrFst h))

private theorem unit_sub_difference (w : PTm n) :
    Γ ⊢[PRAAx] qsub (qsub qone w) qone ≐ qnegative w := by
  change Γ ⊢[PRAAx] qadd (qadd qone (qnegative w)) (qnegative qone) ≐ qnegative w
  exact (qadd_congr (qadd_commutative _ _) (.eqRefl _)).eqTrans
    ((GaussianRationalSumAlgebra.qadd_associative _ _ _).eqTrans
      ((qadd_congr (.eqRefl _) (GaussianCoefficientNormOrder.qsub_self qone)).eqTrans
        (qadd_zero_right _ (qnegative_canonical w))))

private theorem compare_row (q o c L a b Q Z i C u : PTm n)
    (mask : Γ ⊢[PRAAx] inst2 eB i Q ≐ isP i)
    (live : Γ ⊢[PRAAx] isP i ≐ one ⟶
      distanceBounded (realTwice (qsub (qsub qone (entry Z i)) qone))
        (realTwice (qnegative (value q o c L a b i))) C (unit u)) :
    Γ ⊢[PRAAx] distanceBounded (inst2 (linearBody correctionRows) i (pairT Q Z))
      (inst2 body i (data q o c L a b)) C (unit u) := by
  ipra_rcases (isP_01 i) as off | on with [mask, live]
  · have first := (factor_at Q Z i).eqTrans (factor_inactive Q i (entry Z i) (mask.eqTrans off))
    have diff := (qsub_congr first (.eqRefl _)).eqTrans (GaussianCoefficientNormOrder.qsub_self qone)
    have firstRow := (linear_at correctionRows i (pairT Q Z)).eqTrans ((real_congr diff).eqTrans
      ((qmul_congr (.eqRefl _) GaussianEulerVerticalProjection.projection_zero).eqTrans (qmul_zero_right _)))
    have lastRow := (row_at q o c L a b i).eqTrans (sel_zero off)
    exact distance_congr firstRow.eqSymm lastRow.eqSymm (.eqRefl _) (.eqRefl _)
      (distance_radius_mono_same (unit_positive u) (zero_le C) (distance_refl_zero qzero (unit u) (unit_positive u)))
  · have first := (factor_at Q Z i).eqTrans (factor_active Q i (entry Z i) (mask.eqTrans on))
    have firstRow := (linear_at correctionRows i (pairT Q Z)).eqTrans (real_congr (qsub_congr first (.eqRefl _)))
    have lastRow := (row_at q o c L a b i).eqTrans (sel_one on)
    exact distance_congr firstRow.eqSymm lastRow.eqSymm (.eqRefl _) (.eqRefl _) (live.impE on)

private theorem local_compare (z w v C u : PTm n)
    (read : Γ ⊢[PRAAx] qsub qone z ≐ qsub qone w)
    (near : Γ ⊢[PRAAx] distanceBounded w v C (unit u)) :
    Γ ⊢[PRAAx] distanceBounded (realTwice (qsub (qsub qone z) qone))
      (realTwice (qnegative v)) (two*C) (unit u) := by
  have e := (qsub_congr read (.eqRefl qone)).eqTrans (unit_sub_difference w)
  exact distance_congr (real_congr e).eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (real_twice_distance _ _ _ _ (unit_positive u)
      (GaussianNamedDifference.negative_distance _ _ _ _ (unit_positive u) near))

private def cost : PTm n := two*(productBudget+two)

ipra_subst cost [productBudget, pw, subst_ap2]

/-- Retiming the retained correction, trimming its exact factorial
support, and summing the row errors gives the common prime sum. -/
theorem retained_prime_sum (s q M o c L a b den u : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hqm : Γ ⊢[PRAAx] le q M)
    (ho : Γ ⊢[PRAAx] lt o (count q)) (hb : Γ ⊢[PRAAx] le one b)
    (ha : Γ ⊢[PRAAx] le b a) (hden : Γ ⊢[PRAAx] le one den)
    (hu : Γ ⊢[PRAAx] le (num 14) u) (hs : Γ ⊢[PRAAx] le u s)
    (hc : Γ ⊢[PRAAx] le (phasePrecisionFloor u) c) (hL : Γ ⊢[PRAAx] le u L) :
    let Q := q*fact M
    let Z := ChangedLevelNamedFactorTable.table s q (fact M) o a b zero zero den
    Γ ⊢[PRAAx] distanceBounded (factorLinearSum Q Z) (primeLinearSum q o c L a b M)
      (succ M*cost) (unit u) := by
  intro Q Z
  have trimmed := linear_prefix q M Z hq hqm
  refine distance_congr trimmed.eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (sum_distance (linearBody correctionRows) body (succ M) (pairT Q Z) (data q o c L a b) cost (unit u)
      (unit_positive u) ?_)
  unfold termsDistance
  ipra_enter [hi] with [hq, hqm, ho, hb, ha, hden, hu, hs, hc, hL] using
    [Q, Z, Products.fact, ChangedLevelNamedFactorTable.subst_table, subst_pairT, subst_data, subst_cost, subst_count,
      CharacterRootPhaseCutoffs.subst_phasePrecisionFloor]
  let sh (t : PTm n) := Syn.shift t
  let i : PTm (n+1) := var 0
  let Q' := sh q*fact (sh M)
  let Z' := ChangedLevelNamedFactorTable.table (sh s) (sh q) (fact (sh M)) (sh o) (sh a) (sh b)
    zero zero (sh den)
  let t := GaussianFastValueCut.exponent ChangedLevelEulerFactorName.cost (sh s)
  let K := RawCharacterRealWeightAgreement.rawClock t (sh b)
  let w := ChangedLevelPrimeFactor.primeSample (sh q) (sh o) (phasePrecisionFloor t) K t i (sh a) (sh b)
    zero zero (sh den)
  have hCut := Order.le_of_lt_succ hi
  have hQ := Order.lt_succ_of_le (le_trans hCut
    (OrdinaryFactorialPrimeSupport.cutoff_le (sh q) (sh M) hq (le_trans hq hqm)))
  apply compare_row (sh q) (sh o) (sh c) (sh L) (sh a) (sh b) Q' Z' i cost (sh u)
    (prefix_mask (sh q) (sh M) i hCut)
  ipra_enter [primeBit] with [hq, ho, hb, ha, hden, hu, hs, hc, hL, hQ]
  have hNat := le_trans Common.one_le_two (prime_of_isP primeBit).andE₁
  have ht := le_trans hs (le_add_right (sh s) (GaussianFastValueCut.normalizer ChangedLevelEulerFactorName.cost))
  let Δ := (isP i ≐ one) :: lt i (succ (sh M)) :: Γ.map Fm.shift
  have hScale : Δ ⊢[PRAAx] le t (t*sh b) := le_congr (Common.mul_one_right t) (.eqRefl _) (mul_le_mul_left t hb)
  have hK : Δ ⊢[PRAAx] le (sh u) K :=
    le_trans ht (le_trans hScale (le_trans (le_succ_self _) (le_add_right _ _)))
  have read := (ChangedLevelNamedFactorTable.table_factor_at (sh s) (sh q) (fact (sh M)) (sh o)
    (sh a) (sh b) zero zero (sh den) i hQ).eqTrans
    (ChangedLevelEulerFactorName.name_at_literal_factor (sh s) (sh q) (sh o) i (sh a) (sh b) zero zero (sh den))
  have changePhase := retained_retiming (sh q) (sh o) (phasePrecisionFloor t) (sh c) K (sh L) t
    (sh a) (sh b) (sh den) i (sh u) hq ho hNat hb ha hden hu (add_le_add_right (num 526) ht) hc hK hL
  have right : Δ ⊢[PRAAx] qmul (ChangedLevelCharacterSamples.sample (sh q) (sh o) (sh c) i)
      (weight (sh L) (sh a) (sh b) i) ≐ value (sh q) (sh o) (sh c) (sh L) (sh a) (sh b) i :=
    qmul_congr (augmented_sample_retained (sh q) (sh c) i (sh o) ho).eqSymm (.eqRefl _)
  exact local_compare (entry Z' i) w (value (sh q) (sh o) (sh c) (sh L) (sh a) (sh b) i) _ _ read
    (distance_congr (.eqRefl _) right (.eqRefl _) (.eqRefl _) changePhase)

/-- The actual principal correction uses the same common row at the
augmented principal ordinal. Only its weight needs retiming. -/
theorem principal_prime_sum (q M K p c L a b den u : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hqm : Γ ⊢[PRAAx] le q M)
    (hb : Γ ⊢[PRAAx] le one b) (hden : Γ ⊢[PRAAx] le one den)
    (hK : Γ ⊢[PRAAx] le u K) (hL : Γ ⊢[PRAAx] le u L) :
    let Q := q*fact M
    let Z := PrincipalPrimeFactorTable.table q (fact M) K p a b zero zero den
    Γ ⊢[PRAAx] distanceBounded (factorLinearSum Q Z) (primeLinearSum q (count q) c L a b M)
      (succ M*two) (unit u) := by
  intro Q Z
  have trimmed := linear_prefix q M Z hq hqm
  refine distance_congr trimmed.eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (sum_distance (linearBody correctionRows) body (succ M) (pairT Q Z) (data q (count q) c L a b)
      two (unit u) (unit_positive u) ?_)
  unfold termsDistance
  ipra_enter [hi] with [hq, hqm, hb, hden, hK, hL] using
    [Q, Z, Products.fact, PrincipalPrimeFactorTable.subst_table, subst_pairT, subst_data, subst_count]
  let sh (t : PTm n) := Syn.shift t
  let i : PTm (n+1) := var 0
  let Q' := sh q*fact (sh M)
  let Z' := PrincipalPrimeFactorTable.table (sh q) (fact (sh M)) (sh K) (sh p) (sh a) (sh b) zero zero (sh den)
  let w := PrincipalRightUnitArithmetic.unitDirichletRow (sh q) (sh K) (sh p) i (sh a) (sh b) zero zero (sh den)
  have hCut := Order.le_of_lt_succ hi
  have hQ := le_trans hCut (OrdinaryFactorialPrimeSupport.cutoff_le (sh q) (sh M) hq (le_trans hq hqm))
  apply compare_row (sh q) (count (sh q)) (sh c) (sh L) (sh a) (sh b) Q' Z' i two (sh u)
    (prefix_mask (sh q) (sh M) i hCut)
  ipra_enter [primeBit] with [hb, hden, hK, hL, hQ]
  have read := qsub_congr (.eqRefl qone) (PrincipalPrimeFactorTable.at_prime (sh q) (fact (sh M))
    (sh K) (sh p) (sh a) (sh b) zero zero (sh den) i hQ)
  have changeWeight := principal_retiming (sh q) (sh K) (sh L) (sh p) (sh a) (sh b) (sh den) i (sh u)
    hb hden hK hL
  let Δ := (isP i ≐ one) :: lt i (succ (sh M)) :: Γ.map Fm.shift
  have right : Δ ⊢[PRAAx] qmul (PrincipalTaylorCommonHead.unitSample (sh q) i) (weight (sh L) (sh a) (sh b) i) ≐
      value (sh q) (count (sh q)) (sh c) (sh L) (sh a) (sh b) i :=
    qmul_congr (augmented_sample_principal (sh q) (sh c) i).eqSymm (.eqRefl _)
  exact distance_congr (.eqRefl _) (.eqRefl _) (Common.mul_one_right two) (.eqRefl _)
    (local_compare (entry Z' i) w (value (sh q) (count (sh q)) (sh c) (sh L) (sh a) (sh b) i) one _
      read (distance_congr (.eqRefl _) right (.eqRefl _) (.eqRefl _) changeWeight))

/-- The linearized factorial correction is minus twice the real part of the
same weighted character cutoff used in finite character orthogonality. -/
theorem prime_sum_project (q o c L a b M residue : PTm n) :
    Γ ⊢[PRAAx] primeLinearSum q o c L a b M ≐ negativeRealTwice
      (sum (eulerBody primeWeightBody) M (pairT o (parameters q residue c (primeWeightData L a b)))) := by
  let x := data q o c L a b
  let y := pairT o (parameters q residue c (primeWeightData L a b))
  have first : Γ ⊢[PRAAx] inst2 body zero x ≐ qzero :=
    (row_at q o c L a b zero).eqTrans (sel_zero LeanProofs.IPRA.AnalyticNumberTheory.EulerProduct.isP_zero)
  have remove := (GaussianRationalFiniteSum.sum_shift_first body M x).eqTrans
    ((qadd_congr first (.eqRefl _)).eqTrans
      (GaussianRationalSyntheticDivision.qzero_add _ (GaussianRationalFiniteSum.sum_canonical _ _ _)))
  refine remove.eqTrans ((GaussianRationalFiniteSum.sum_congr_bounded (shiftBody body)
    (projectBody (eulerBody primeWeightBody)) M x y ?_).eqTrans (sum_project _ _ _))
  unfold GaussianRationalFiniteSum.termsEqual
  ipra_enter [_hi] using [x, y, subst_data, subst_pairT, subst_parameters, subst_primeWeightData]
  let i : PTm (n+1) := var 0
  let sh (v : PTm n) := Syn.shift v
  let o' := sh o
  let q' := sh q
  let c' := sh c
  let L' := sh L
  let a' := sh a
  let b' := sh b
  let residue' := sh residue
  let w := primeWeightData L' a' b'
  let y' := pairT o' (parameters q' residue' c' w)
  rw [inst2_shiftBody]
  refine (row_at q' o' c' L' a' b' (succ i)).eqTrans
    ((?_ : _ ⊢[PRAAx] row q' o' c' L' a' b' (succ i) ≐
      negativeRealTwice (inst2 (eulerBody primeWeightBody) i y')).eqTrans (project_at _ _ _).eqSymm)
  have read := euler_body_at (Γ := lt i (sh M) :: Γ.map Fm.shift) primeWeightBody q' residue' c' w i o'
  have weightRead := prime_weight_at (Γ := lt i (sh M) :: Γ.map Fm.shift) L' a' b' i
  ipra_rcases (isP_01 (succ i)) as off | on with [read, weightRead]
  · have inner := read.eqTrans ((qmul_congr (.eqRefl _)
      (weightRead.eqTrans (sel_zero off))).eqTrans (qmul_zero_right _))
    exact (sel_zero off).eqTrans ((project_congr inner).eqTrans project_zero).eqSymm
  · have inner := read.eqTrans (qmul_congr (.eqRefl _) (weightRead.eqTrans (sel_one on)))
    exact (sel_one on).eqTrans (project_congr inner).eqSymm

#print axioms prime_sum_project
#print axioms retained_prime_sum
#print axioms principal_prime_sum

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryEulerPrimeCutoff
