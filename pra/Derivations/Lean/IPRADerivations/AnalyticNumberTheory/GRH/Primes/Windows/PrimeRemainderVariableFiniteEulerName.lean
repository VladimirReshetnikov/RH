import IPRADerivations.AnalyticNumberTheory.GRH.Euler.PrimePowers.RetainedEulerFixedGapQuotientBudget
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderVariableFiniteEuler
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderEulerMeanRows
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderFiniteEulerRetainedName
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderTwistValidity
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderCenterName
import IPRADerivations.Core.BinderTactics

/-! The normalized finite Euler mean tends to the original named
strict-right mean at the same variable rational point. The actual
character moduli, summation cutoff, and final principal row are retained. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderVariableFiniteEulerName

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Mobius (prime_two)
open LeanProofs.IPRA.AnalyticNumberTheory.PhiLower (le_mul_mono)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit)
open GaussianExponentialReference (unit_monotone)
open GaussianNameArithmetic (sum_distance)
open GaussianNamedDifference (difference_distance)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono_same)
open GaussianRationalFubini (column columnFirst columnSumBody column_first_succ column_sum_at)
open GaussianRationalHorner (positive_product qadd qmul)
open GaussianRationalMetric (distanceBounded qsub)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalSyntheticDivision (qsub_congr)
open GaussianRationalRiemannRefinement (termsDistance)
open GeneratedExponentTables (count subst_count)
open PrimeRemainderCenterName (source)
open PrimeRemainderDirectTwistedFubini (matrix parameters subst_parameters)
open PrimeRemainderEulerMeanRows (finalTwist retainedRows strictRightEulerMean)
open PrimeRemainderFiniteEulerRetainedName (rowErrorAtGap subst_rowErrorAtGap retained_head_against_quotient_at_gap)
open PrimeRemainderRealMeanRows (retained rowBody row_at base_retained subst_table)
open PrimeRemainderSignedLocalMean (meanFactor mean_factor_bound)
open PrimeRemainderTwistOrdinal (table)
open PrimeRemainderTwistValidity (twist_table_live)
open PrimeRemainderVariableFiniteEuler
  (observedMean observed_mean_character_first weightBody weightData subst_weightData retained_column_readback principal_column_readback)
open PrincipalRightVaryingMomentName (nameF input momentClock momentCutoff subst_momentClock subst_momentCutoff prefix_against_name_at_smaller_gap)
open RawCharacterDyadicRate (gap subst_gap)
open RawCharacterFractionalLogTail (strideBudget)
open RetainedMobiusRightStripLower (denominatorLinear)
open RetainedVaryingEulerCutoffClock (cutoffClock clock_accepts_floor subst_cutoffClock)
open RetainedEulerFixedGapQuotientBudget (costCap subst_costCap cost_le_cap)
open RetainedVaryingEulerLogRecurrence (factorError subst_factorError namedClock namedCutoff subst_namedClock subst_namedCutoff)
open RetainedVaryingEulerProduct (eulerHead)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def realRootClock (X floor p b m : PTm n) : PTm n :=
  cutoffClock X (floor+p) p (b+m) b zero zero b

ipra_subst realRootClock [subst_cutoffClock,PTm.subst_add,PTm.subst_zero]

/-- These floors can be paid using any later common cutoff and observation clocks. -/
def floorsAtGap (b m g X floor p s t : PTm n) : Fm PTm n :=
  le (namedCutoff s g zero) X ⋏ le (namedClock s X b zero) p ⋏ le (two*denominatorLinear b) (unit s) ⋏
  le (momentCutoff s g zero) X ⋏ le (momentClock s g zero) p ⋏
  le (momentClock s g zero) (realRootClock X floor p b m) ⋏ le s t

ipra_subst floorsAtGap [subst_le,subst_namedCutoff,subst_namedClock,subst_unit,subst_momentClock,subst_momentCutoff,
  subst_realRootClock,denominatorLinear,GaussianDyadicPrefixBounds.subst_capLinear,PTm.subst_succ,PTm.subst_zero,PTm.subst_num,two,one]

/-- At every numerator over b, the same root-clock floor suffices for the principal comparison. -/
theorem floors_at_later_clocks_at_gap (b m g X floor p s t : PTm n)
    (hR : Γ ⊢[PRAAx] le (namedCutoff s g zero) X)
    (hC : Γ ⊢[PRAAx] le (namedClock s X b zero) p)
    (hU : Γ ⊢[PRAAx] le (two*denominatorLinear b) (unit s))
    (hP : Γ ⊢[PRAAx] le (momentCutoff s g zero) X)
    (hp : Γ ⊢[PRAAx] le (momentClock s g zero) p)
    (hFloor : Γ ⊢[PRAAx] le (momentClock s g zero) floor)
    (hst : Γ ⊢[PRAAx] le s t) : Γ ⊢[PRAAx] floorsAtGap b m g X floor p s t := by
  have hK := le_trans (le_trans hFloor (le_add_right floor p))
    (clock_accepts_floor X (floor+p) p (b+m) b zero zero b)
  exact .andI hR (.andI hC (.andI hU (.andI hP (.andI hp (.andI hK hst)))))

def floors (b m X floor p s t : PTm n) : Fm PTm n := floorsAtGap b m b X floor p s t

ipra_subst floors [subst_floorsAtGap]

/-- At every numerator over b, the principal floor follows from its root clock. -/
theorem floors_at_later_clocks (b m X floor p s t : PTm n)
    (hR : Γ ⊢[PRAAx] le (namedCutoff s b zero) X)
    (hC : Γ ⊢[PRAAx] le (namedClock s X b zero) p)
    (hU : Γ ⊢[PRAAx] le (two*denominatorLinear b) (unit s))
    (hP : Γ ⊢[PRAAx] le (momentCutoff s b zero) X)
    (hp : Γ ⊢[PRAAx] le (momentClock s b zero) p)
    (hFloor : Γ ⊢[PRAAx] le (momentClock s b zero) floor)
    (hst : Γ ⊢[PRAAx] le s t) : Γ ⊢[PRAAx] floors b m X floor p s t :=
  floors_at_later_clocks_at_gap b m b X floor p s t hR hC hU hP hp hFloor hst

private def twist (q d j : PTm n) : PTm n := entry (table q d) j

ipra_subst twist [subst_table,subst_entry]

private def retainedCost (q d j b m g : PTm n) : PTm n :=
  rowErrorAtGap q j (b+m) b g+rowErrorAtGap (q*d) (twist q d j) (b+m) b g

ipra_subst retainedCost [subst_rowErrorAtGap,subst_twist,PTm.subst_add,PTm.subst_mul]

/-- The common error budget includes the final principal column and its retained twist. -/
def columnBudgetAtGap (q d b m g A : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift (count q)) ⟶ le (retainedCost (Syn.shift q) (Syn.shift d) (var 0)
    (Syn.shift b) (Syn.shift m) (Syn.shift g)) (Syn.shift A)) ⋏
  le (one+rowErrorAtGap (q*d) (twist q d (count q)) (b+m) b g) A

def columnBudget (q d b m A : PTm n) : Fm PTm n := columnBudgetAtGap q d b m b A

private theorem denominator_gap (b m : PTm n) (hbm : Γ ⊢[PRAAx] lt b (b+m)) :
    Γ ⊢[PRAAx] gap b (b+m) b :=
  .andI (le_trans (le_succ_self b) hbm)
    (le_congr (mul_comm b (succ b)) (.eqRefl _) (mul_le_mul_left b hbm))

private theorem retained_source (q j b m : PTm n) (hq : Γ ⊢[PRAAx] le one q) (hj : Γ ⊢[PRAAx] lt j (count q))
    (hb : Γ ⊢[PRAAx] le one b) (hbm : Γ ⊢[PRAAx] lt b (b+m)) :
    Γ ⊢[PRAAx] RawCharacterFractionalLogName.source q j (b+m) b b :=
  .andI hq (.andI hj (.andI hb (.andI hbm hb)))

private theorem twist_head (q d j b m g X floor p s t : PTm n)
    (hs : Γ ⊢[PRAAx] source q d) (hj : Γ ⊢[PRAAx] lt j (succ (count q)))
    (hb : Γ ⊢[PRAAx] le one b) (hbm : Γ ⊢[PRAAx] lt b (b+m))
    (hg : Γ ⊢[PRAAx] le one g) (hgb : Γ ⊢[PRAAx] le g b) (hgap : Γ ⊢[PRAAx] gap g (b+m) b)
    (hf : Γ ⊢[PRAAx] floorsAtGap b m g X floor p s t) :
    Γ ⊢[PRAAx] distanceBounded (eulerHead (q*d) (twist q d j) (p+num 552) p (realRootClock X floor p b m) p
      (b+m) b zero zero b X) (retained s (q*d) (twist q d j) b m)
      (rowErrorAtGap (q*d) (twist q d j) (b+m) b g) (unit s) := by
  have hqd : Γ ⊢[PRAAx] le one (q*d) := positive_product _ _ hs.andE₁ (le_trans Common.one_le_two (prime_two hs.andE₂.andE₁))
  have ho := (twist_table_live q d j hs.andE₁ hs.andE₂.andE₁ hs.andE₂.andE₂.andE₁ hs.andE₂.andE₂.andE₂ hj).andE₁
  exact retained_head_against_quotient_at_gap s (q*d) (twist q d j) (b+m) b g floor X p
    (retained_source _ _ _ _ hqd ho hb hbm) hg hgb hgap hf.andE₁ hf.andE₂.andE₁ hf.andE₂.andE₂.andE₁

private theorem retained_column_against_name (q d j b m g X floor p s t : PTm n)
    (hs : Γ ⊢[PRAAx] source q d) (hj : Γ ⊢[PRAAx] lt j (count q))
    (hb : Γ ⊢[PRAAx] le one b) (hbm : Γ ⊢[PRAAx] lt b (b+m))
    (hg : Γ ⊢[PRAAx] le one g) (hgb : Γ ⊢[PRAAx] le g b) (hgap : Γ ⊢[PRAAx] gap g (b+m) b)
    (hf : Γ ⊢[PRAAx] floorsAtGap b m g X floor p s t) :
    let K := realRootClock X floor p b m
    Γ ⊢[PRAAx] distanceBounded
      (column (matrix weightBody) j X (parameters q d (p+num 552) (weightData p K (b+m) b)))
      (qsub (retained s q j b m) (retained s (q*d) (twist q d j) b m)) (retainedCost q d j b m g) (unit s) := by
  intro K
  have read := retained_column_readback q d (p+num 552) p K p (b+m) b X j hj hb
  have left := retained_head_against_quotient_at_gap s q j (b+m) b g floor X p (retained_source _ _ _ _ hs.andE₁ hj hb hbm)
    hg hgb hgap hf.andE₁ hf.andE₂.andE₁ hf.andE₂.andE₂.andE₁
  have right := twist_head q d j b m g X floor p s t hs (lt_of_lt_of_le hj (le_succ_self _)) hb hbm hg hgb hgap hf
  exact distance_congr read.eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (difference_distance _ _ _ _ _ _ _ (unit_positive s) left right)

private theorem principal_column_against_name (q d b m g X floor p s t : PTm n)
    (hs : Γ ⊢[PRAAx] source q d) (hb : Γ ⊢[PRAAx] le one b) (hbm : Γ ⊢[PRAAx] lt b (b+m))
    (hg : Γ ⊢[PRAAx] le one g) (hgb : Γ ⊢[PRAAx] le g b) (hgap : Γ ⊢[PRAAx] gap g (b+m) b)
    (hf : Γ ⊢[PRAAx] floorsAtGap b m g X floor p s t) :
    let K := realRootClock X floor p b m
    let E := ap2 nameF t (input q (b+m) b zero zero b zero)
    Γ ⊢[PRAAx] distanceBounded
      (column (matrix weightBody) (count q) X (parameters q d (p+num 552) (weightData p K (b+m) b)))
      (qsub E (retained s (q*d) (twist q d (count q)) b m))
      (one+rowErrorAtGap (q*d) (twist q d (count q)) (b+m) b g) (unit s) := by
  intro K E
  have read := principal_column_readback q d (p+num 552) p K p (b+m) b X hb
  have hMain := hf.andE₂.andE₂.andE₂
  have hGap : Γ ⊢[PRAAx] le (succ g*b) ((b+m)*g) := le_congr (.eqRefl _) (mul_comm g (b+m)) hgap.andE₂
  have left := prefix_against_name_at_smaller_gap s t q p K p (b+m) b g zero zero b X zero hb hg hgb hGap hb
    hMain.andE₂.andE₂.andE₂ hMain.andE₁ hMain.andE₂.andE₁ hMain.andE₂.andE₂.andE₁ hMain.andE₂.andE₁
  have right := twist_head q d (count q) b m g X floor p s t hs (le_refl _) hb hbm hg hgb hgap hf
  exact distance_congr read.eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (difference_distance _ _ _ _ _ _ _ (unit_positive s) left right)

/-- The finite switched projection approximates the named Euler mean at the same rational rate. -/
theorem observed_against_named_mean_at_gap (q d b m g X floor p s t A : PTm n)
    (hs : Γ ⊢[PRAAx] source q d) (hb : Γ ⊢[PRAAx] le one b) (hbm : Γ ⊢[PRAAx] lt b (b+m))
    (hg : Γ ⊢[PRAAx] le one g) (hgb : Γ ⊢[PRAAx] le g b) (hgap : Γ ⊢[PRAAx] gap g (b+m) b)
    (hf : Γ ⊢[PRAAx] floorsAtGap b m g X floor p s t) (hA : Γ ⊢[PRAAx] columnBudgetAtGap q d b m g A) :
    let K := realRootClock X floor p b m
    let E := ap2 nameF t (input q (b+m) b zero zero b zero)
    Γ ⊢[PRAAx] distanceBounded (observedMean q d (p+num 552) p K b m X) (strictRightEulerMean s q d b m E)
      (succ (count q)*A) (unit s) := by
  intro K E
  let N := count q
  let c := p+num 552
  let f := matrix weightBody
  let x := parameters q d c (weightData p K (b+m) b)
  let y := PrimeRemainderRealMeanRows.parameters s zero q d zero b m
  let U := unit s
  let Z := qadd (retainedRows s q d b m) (qsub E (finalTwist s q d b m))
  have hU := unit_positive (Γ := Γ) s
  have first : Γ ⊢[PRAAx] termsDistance (columnSumBody f) rowBody N (pairT X x) y A U := by
    refine .allI (.impI ?_)
    let sh (z : PTm n) := Syn.shift z
    let i : PTm (n+1) := var 0
    let Δ := lt i (sh N)::Γ.map Fm.shift
    have hs' : Δ ⊢[PRAAx] source (sh q) (sh d) := .andI (Order.shift_one_le hs.andE₁).wk
      (.andI (AnalyticNumberTheory.Fermat.prime_shift hs.andE₂.andE₁).wk
        (.andI (qc_shift_odd hs.andE₂.andE₂.andE₁).wk (Gcd.shift_coprime hs.andE₂.andE₂.andE₂).wk))
    have hf' : Δ ⊢[PRAAx] floorsAtGap (sh b) (sh m) (sh g) (sh X) (sh floor) (sh p) (sh s) (sh t) := by
      simpa only [sh,Syn.shift,Fm.shift,subst_floorsAtGap] using hf.shift.wk
    have hGap : Δ ⊢[PRAAx] lt (sh b) (sh b+sh m) := by
      simpa only [sh,Syn.shift,PTm.subst_add] using (Order.shift_lt hbm).wk
    have hFixedGap : Δ ⊢[PRAAx] gap (sh g) (sh b+sh m) (sh b) := by
      simpa only [sh,Syn.shift,Fm.shift,subst_gap,PTm.subst_add] using hgap.shift.wk
    have rawIndex : Δ ⊢[PRAAx] lt i (sh N) := Prf.hyp0
    have hi : Δ ⊢[PRAAx] lt i (count (sh q)) := by
      simpa only [sh,N,Syn.shift,subst_count] using rawIndex
    have budget : Δ ⊢[PRAAx] le (retainedCost (sh q) (sh d) i (sh b) (sh m) (sh g)) (sh A) := by
      simpa only [Δ,i,sh,Syn.shift,subst_le,subst_retainedCost,Syn.subst_var,Syn.subst_inst_shift]
        using Prf.impE hA.andE₁.allOpen.wk rawIndex
    let K' := realRootClock (sh X) (sh floor) (sh p) (sh b) (sh m)
    let x' := parameters (sh q) (sh d) (sh p+num 552) (weightData (sh p) K' (sh b+sh m) (sh b))
    have near := retained_column_against_name (sh q) (sh d) i (sh b) (sh m) (sh g) (sh X)
      (sh floor) (sh p) (sh s) (sh t) hs' hi (Order.shift_one_le hb).wk hGap
      (Order.shift_one_le hg).wk (Order.shift_le hgb).wk hFixedGap hf'
    have read := (row_at (Γ := Δ) (sh s) zero (sh q) (sh d) zero (sh b) (sh m) i).eqTrans
      (qsub_congr (base_retained (sh s) zero (sh q) i zero (sh b) (sh m) hi) (.eqRefl _))
    have point := distance_congr (column_sum_at (Γ := Δ) f i (sh X) x').eqSymm read.eqSymm (.eqRefl _) (.eqRefl _)
      (distance_radius_mono_same (unit_positive (sh s)) budget near)
    simpa only [i,sh,Δ,Syn.shift,c,x,x',y,U,K,K',subst_pairT,subst_parameters,subst_weightData,subst_realRootClock,
      PrimeRemainderRealMeanRows.subst_parameters,subst_unit,PTm.subst_num,PTm.subst_add,PTm.subst_zero,one] using point
  have main : Γ ⊢[PRAAx] distanceBounded (columnFirst f X N x) (retainedRows s q d b m) (N*A) U :=
    GaussianRationalRiemannRefinement.sum_distance _ _ N _ _ A U hU first
  have last : Γ ⊢[PRAAx] distanceBounded (column f N X x) (qsub E (finalTwist s q d b m)) A U :=
    distance_radius_mono_same hU hA.andE₂ (principal_column_against_name q d b m g X floor p s t hs hb hbm hg hgb hgap hf)
  have join : Γ ⊢[PRAAx] distanceBounded (qadd (columnFirst f X N x) (column f N X x)) Z (N*A+A) U :=
    sum_distance _ _ _ _ _ _ _ hU main last
  have unnormalized : Γ ⊢[PRAAx] distanceBounded (columnFirst f X (succ N) x) Z (succ N*A) U :=
    distance_congr (column_first_succ f X N x).eqSymm (.eqRefl _) (succ_mul N A).eqSymm (.eqRefl _) join
  have normalized := distance_mul_left_one hU (mean_factor_bound q hs.andE₁) unnormalized
  exact distance_congr (observed_mean_character_first q d c p K b m X).eqSymm
    (qmul_commutative (meanFactor q) Z) (one_mul _) (.eqRefl U) normalized

/-- The finite switched projection approximates the named Euler mean at the same rational rate. -/
theorem observed_against_named_mean (q d b m X floor p s t A : PTm n)
    (hs : Γ ⊢[PRAAx] source q d) (hb : Γ ⊢[PRAAx] le one b) (hbm : Γ ⊢[PRAAx] lt b (b+m))
    (hf : Γ ⊢[PRAAx] floors b m X floor p s t) (hA : Γ ⊢[PRAAx] columnBudget q d b m A) :
    let K := realRootClock X floor p b m
    let E := ap2 nameF t (input q (b+m) b zero zero b zero)
    Γ ⊢[PRAAx] distanceBounded (observedMean q d (p+num 552) p K b m X) (strictRightEulerMean s q d b m E)
      (succ (count q)*A) (unit s) :=
  observed_against_named_mean_at_gap q d b m b X floor p s t A hs hb hbm hb
    (le_refl _) (denominator_gap b m hbm) hf hA

private def costSchema : PTm 6 :=
  retainedCost (var 1) (var 2) (var 0) (var 3) (var 4) (var 5)

private def costBody : PTm 2 :=
  Syn.subst (Matrix.vecCons (var 0) (pairVectorField 4 (var 1))) costSchema

private def costData (q d b m g : PTm n) : PTm n := pairVector 4 ![q,d,b,m,g]

private theorem cost_at (q d j b m g : PTm n) :
    Γ ⊢[PRAAx] inst2 costBody j (costData q d b m g) ≐ retainedCost q d j b m g := by
  have read := subst_pairVector_eq (Γ := Γ) costSchema j ![q,d,b,m,g]
  change Γ ⊢[PRAAx] inst2 costBody j (costData q d b m g) ≐ Syn.subst ![j,q,d,b,m,g] costSchema at read
  simpa [costSchema,subst_retainedCost] using read

/-- A computed budget for the exact augmented character list at the same rate. -/
def totalCostAtGap (q d b m g : PTm n) : PTm n :=
  ap2 (sumF costBody) (count q) (costData q d b m g)+
    (one+rowErrorAtGap (q*d) (twist q d (count q)) (b+m) b g)

ipra_subst totalCostAtGap [subst_ap2,costData,pairVector,subst_pairT,subst_count,subst_rowErrorAtGap,subst_twist,
  one,PTm.subst_succ,PTm.subst_zero,PTm.subst_add,PTm.subst_mul]

def totalCost (q d b m : PTm n) : PTm n := totalCostAtGap q d b m b

ipra_subst totalCost [subst_totalCostAtGap]

theorem computed_column_budget_at_gap (q d b m g : PTm n) :
    Γ ⊢[PRAAx] columnBudgetAtGap q d b m g (totalCostAtGap q d b m g) := by
  refine .andI ?_ (le_add_left _ _)
  ipra_enter [hi] using [subst_totalCostAtGap,subst_count]
  let sh (x : PTm n) := Syn.shift x
  let j : PTm (n+1) := var 0
  have term := sum_term_le costBody (x := costData (sh q) (sh d) (sh b) (sh m) (sh g)) hi
  exact le_trans (le_congr (cost_at (sh q) (sh d) j (sh b) (sh m) (sh g)) (.eqRefl _) term) (le_add_right _ _)

theorem computed_column_budget (q d b m : PTm n) :
    Γ ⊢[PRAAx] columnBudget q d b m (totalCost q d b m) :=
  computed_column_budget_at_gap q d b m b


private def uniformRowCost (b g : PTm n) : PTm n :=
  (two*denominatorLinear b)*(succ zero*factorError g zero+two)+costCap b g

ipra_subst uniformRowCost [RetainedMobiusRightStripLower.denominatorLinear,GaussianDyadicPrefixBounds.subst_capLinear,
  subst_factorError,subst_costCap,PTm.subst_num,PTm.subst_succ,PTm.subst_zero,one,two]

/-- A single quadratic budget pays the difference in every character column,
including the final column with a principal first term. -/
def uniformColumnCost (b g : PTm n) : PTm n :=
  one+two*uniformRowCost b g

ipra_subst uniformColumnCost [subst_uniformRowCost,one,two]

private theorem row_cost_le_uniform (q j b m g : PTm n)
    (hs : Γ ⊢[PRAAx] RawCharacterFractionalLogName.source q j (b+m) b b)
    (hg : Γ ⊢[PRAAx] le one g) (hgap : Γ ⊢[PRAAx] gap g (b+m) b) :
    Γ ⊢[PRAAx] le (rowErrorAtGap q j (b+m) b g) (uniformRowCost b g) :=
  add_le_add_left _ (cost_le_cap q j (b+m) b g zero zero b hs hg hgap)

private theorem twist_cost_le_uniform (q d j b m g : PTm n)
    (hs : Γ ⊢[PRAAx] source q d) (hj : Γ ⊢[PRAAx] lt j (succ (count q)))
    (hb : Γ ⊢[PRAAx] le one b) (hbm : Γ ⊢[PRAAx] lt b (b+m))
    (hg : Γ ⊢[PRAAx] le one g) (hgap : Γ ⊢[PRAAx] gap g (b+m) b) :
    Γ ⊢[PRAAx] le (rowErrorAtGap (q*d) (twist q d j) (b+m) b g) (uniformRowCost b g) := by
  have hqd := positive_product _ _ hs.andE₁ (le_trans Common.one_le_two (prime_two hs.andE₂.andE₁))
  have ho := (twist_table_live q d j hs.andE₁ hs.andE₂.andE₁ hs.andE₂.andE₂.andE₁ hs.andE₂.andE₂.andE₂ hj).andE₁
  exact row_cost_le_uniform (q*d) (twist q d j) b m g (retained_source _ _ _ _ hqd ho hb hbm) hg hgap

private theorem retained_cost_le_uniform (q d j b m g : PTm n)
    (hs : Γ ⊢[PRAAx] source q d) (hj : Γ ⊢[PRAAx] lt j (count q))
    (hb : Γ ⊢[PRAAx] le one b) (hbm : Γ ⊢[PRAAx] lt b (b+m))
    (hg : Γ ⊢[PRAAx] le one g) (hgap : Γ ⊢[PRAAx] gap g (b+m) b) :
    Γ ⊢[PRAAx] le (retainedCost q d j b m g) (uniformColumnCost b g) := by
  let U := uniformRowCost b g
  have plain := row_cost_le_uniform q j b m g (retained_source _ _ _ _ hs.andE₁ hj hb hbm) hg hgap
  have twisted := twist_cost_le_uniform q d j b m g hs (lt_of_lt_of_le hj (le_succ_self _)) hb hbm hg hgap
  exact le_trans (add_le_add₂ plain twisted)
    (le_congr (.eqRefl _) (show Γ ⊢[PRAAx] one+(U+U) ≐ uniformColumnCost b g from by
      change Γ ⊢[PRAAx] one+(U+U) ≐ one+two*U
      ipra_ring) (le_add_left (U+U) one))

/-- The augmented character list is uniformly paid over every numerator
at the same positive gap. -/
theorem uniform_column_budget_at_gap (q d b m g : PTm n)
    (hs : Γ ⊢[PRAAx] source q d)
    (hb : Γ ⊢[PRAAx] le one b) (hbm : Γ ⊢[PRAAx] lt b (b+m))
    (hg : Γ ⊢[PRAAx] le one g) (hgap : Γ ⊢[PRAAx] gap g (b+m) b) :
    Γ ⊢[PRAAx] columnBudgetAtGap q d b m g (uniformColumnCost b g) := by
  let U := uniformRowCost b g
  have last := twist_cost_le_uniform q d (count q) b m g hs (le_refl _) hb hbm hg hgap
  have lastPaid := le_trans (add_le_add_left one last)
    (add_le_add_left one (le_congr (one_mul U) (.eqRefl _) (mul_le_mul_right U Common.one_le_two)))
  refine .andI ?_ lastPaid
  ipra_enter [hj] using [subst_uniformColumnCost, subst_count]
  let sh (x : PTm n) := Syn.shift x
  let j : PTm (n+1) := var 0
  let Δ := lt j (count (sh q)) :: Γ.map Fm.shift
  have hs' : Δ ⊢[PRAAx] source (sh q) (sh d) := .andI (Order.shift_one_le hs.andE₁).wk
    (.andI (AnalyticNumberTheory.Fermat.prime_shift hs.andE₂.andE₁).wk
      (.andI (qc_shift_odd hs.andE₂.andE₂.andE₁).wk (Gcd.shift_coprime hs.andE₂.andE₂.andE₂).wk))
  have hbm' : Δ ⊢[PRAAx] lt (sh b) (sh b+sh m) := by
    simpa only [sh,Syn.shift,PTm.subst_add] using (Order.shift_lt hbm).wk
  have hgap' : Δ ⊢[PRAAx] gap (sh g) (sh b+sh m) (sh b) := by
    simpa only [sh,Syn.shift,Fm.shift,subst_gap,PTm.subst_add] using hgap.shift.wk
  exact retained_cost_le_uniform (sh q) (sh d) j (sh b) (sh m) (sh g) hs' hj
    (Order.shift_one_le hb).wk hbm' (Order.shift_one_le hg).wk hgap'

open GaussianRationalDistanceOrder (distance_radius_mono)
open GaussianRootAdequacySchedule (binary_power_budget)
open GaussianRootSchedule (binaryLength binary_length_correct binary_length_minimal subst_binaryLength)

def meanPrecisionAtGap (r q d b m g : PTm n) : PTm n :=
  r+binaryLength (succ (count q)*totalCostAtGap q d b m g)

ipra_subst meanPrecisionAtGap [subst_binaryLength,subst_count,subst_totalCostAtGap,PTm.subst_succ,PTm.subst_mul,PTm.subst_add]

def meanPrecision (r q d b m : PTm n) : PTm n := meanPrecisionAtGap r q d b m b

ipra_subst meanPrecision [subst_meanPrecisionAtGap]

private theorem observed_against_named_mean_paid_by (q d b m g X floor p r s t A : PTm n)
    (hs : Γ ⊢[PRAAx] source q d) (hb : Γ ⊢[PRAAx] le one b) (hbm : Γ ⊢[PRAAx] lt b (b+m))
    (hg : Γ ⊢[PRAAx] le one g) (hgb : Γ ⊢[PRAAx] le g b) (hgap : Γ ⊢[PRAAx] gap g (b+m) b)
    (hBudget : Γ ⊢[PRAAx] columnBudgetAtGap q d b m g A)
    (hStage : Γ ⊢[PRAAx] le (r+binaryLength (succ (count q)*A)) s)
    (hf : Γ ⊢[PRAAx] floorsAtGap b m g X floor p s t) :
    let K := realRootClock X floor p b m
    let E := ap2 nameF t (input q (b+m) b zero zero b zero)
    Γ ⊢[PRAAx] distanceBounded (observedMean q d (p+num 552) p K b m X)
      (strictRightEulerMean s q d b m E) one (unit r) := by
  intro K E
  let C := succ (count q)
  have near := observed_against_named_mean_at_gap q d b m g X floor p s t A hs hb hbm hg hgb hgap hf hBudget
  have pay : Γ ⊢[PRAAx] le ((C*A)*unit r) (one*unit s) :=
    le_congr (.eqRefl _) (one_mul _).eqSymm
      (le_trans (binary_power_budget (C*A) r) (unit_monotone hStage))
  exact distance_radius_mono _ _ _ _ _ _ (unit_positive s) (unit_positive r) pay near

/-- The literal prefix at the shorter fixed-gap cutoff approximates
the unchanged normalized mean at the actual variable point. -/
theorem observed_against_named_mean_paid_at_gap (q d b m g X floor p r s t : PTm n)
    (hs : Γ ⊢[PRAAx] source q d) (hb : Γ ⊢[PRAAx] le one b) (hbm : Γ ⊢[PRAAx] lt b (b+m))
    (hg : Γ ⊢[PRAAx] le one g) (hgb : Γ ⊢[PRAAx] le g b) (hgap : Γ ⊢[PRAAx] gap g (b+m) b)
    (hStage : Γ ⊢[PRAAx] le (meanPrecisionAtGap r q d b m g) s)
    (hf : Γ ⊢[PRAAx] floorsAtGap b m g X floor p s t) :
    let K := realRootClock X floor p b m
    let E := ap2 nameF t (input q (b+m) b zero zero b zero)
    Γ ⊢[PRAAx] distanceBounded (observedMean q d (p+num 552) p K b m X)
      (strictRightEulerMean s q d b m E) one (unit r) :=
  observed_against_named_mean_paid_by q d b m g X floor p r s t (totalCostAtGap q d b m g)
    hs hb hbm hg hgb hgap (computed_column_budget_at_gap q d b m g) hStage hf

/-- A common precision for every strict-right numerator over the same denominator. -/
def uniformPrecisionAtGap (r q b g : PTm n) : PTm n :=
  r+binaryLength (succ (count q)*uniformColumnCost b g)

ipra_subst uniformPrecisionAtGap
  [subst_binaryLength,subst_count,subst_uniformColumnCost,PTm.subst_succ,PTm.subst_mul,PTm.subst_add]

/-- This coefficient depends only on the fixed lower gap. -/
def columnQuadraticCoefficient (g : PTm n) : PTm n :=
  num 54*(two*strideBudget one g)+two*(succ zero*factorError g zero+two)+num 27

/-- A single coefficient times the square of the linear raw margin
majorizes the cost for the augmented list. -/
theorem uniformColumnCost_le_square (b g : PTm n) :
    let B := two*denominatorLinear b
    Γ ⊢[PRAAx] le (uniformColumnCost b g) (columnQuadraticCoefficient g*(B*B)) := by
  intro B
  let L := two*strideBudget one g
  let F := succ zero*factorError g zero+two
  let P := num 48*L
  let W := two*F+num 16
  let C := num 6*L+num 11
  have hB := positive_product (Γ := Γ) two (denominatorLinear b) Common.one_le_two
    (RetainedFractionalNameInverse.denominator_positive b)
  have hSquare : Γ ⊢[PRAAx] le B (B*B) :=
    le_congr (one_mul B) (.eqRefl _) (mul_le_mul_right B hB)
  have hOne : Γ ⊢[PRAAx] le one (B*B) := le_trans hB hSquare
  have read : Γ ⊢[PRAAx] uniformColumnCost b g ≐ P*(B*B)+W*B+C := by
    unfold uniformColumnCost uniformRowCost costCap
    dsimp only [P,W,C,B,F,L]
    ipra_ring
  have lower := add_le_add₂
    (add_le_add₂ (le_refl (P*(B*B))) (mul_le_mul_left W hSquare))
    (le_congr (Common.mul_one_right C) (.eqRefl _) (mul_le_mul_left C hOne))
  apply le_congr read.eqSymm _ lower
  unfold columnQuadraticCoefficient
  dsimp only [P,W,C,F,L]
  ipra_ring

/-- The common observation clock grows at most logarithmically in the
linear raw margin for the physical denominator. -/
theorem uniformPrecisionAtGap_le_dyadic (r q b g : PTm n) :
    let B := two*denominatorLinear b
    let p := binaryLength (succ (count q)*columnQuadraticCoefficient g)
    let k := binaryLength B
    Γ ⊢[PRAAx] le (uniformPrecisionAtGap r q b g) (r+(p+(k+k))) := by
  intro B p k
  let D := succ (count q)
  let A := D*uniformColumnCost b g
  have hC := (binary_length_correct (Γ := Γ) (D*columnQuadraticCoefficient g)).andE₁
  have hB := (binary_length_correct (Γ := Γ) B).andE₁
  have read : Γ ⊢[PRAAx] unit (p+(k+k)) ≐ unit p*(unit k*unit k) :=
    (pw_add two p (k+k)).eqTrans (congrMul (.eqRefl _) (pw_add two k k))
  have hAssoc : Γ ⊢[PRAAx] (D*columnQuadraticCoefficient g)*(B*B) ≐
      D*(columnQuadraticCoefficient g*(B*B)) := by ipra_ring
  have hPay : Γ ⊢[PRAAx] le A (unit (p+(k+k))) :=
    le_trans (mul_le_mul_left D (uniformColumnCost_le_square b g))
      (le_congr hAssoc read.eqSymm (le_mul_mono hC (le_mul_mono hB hB)))
  have hLen : Γ ⊢[PRAAx] le (binaryLength A) (p+(k+k)) := by
    refine .orE (lt_or_le (p+(k+k)) (binaryLength A)) ?_ .hyp0
    exact .botE _ ((binary_length_minimal A (p+(k+k)) .hyp0).impE hPay.wk)
  exact add_le_add_left r hLen

/-- The uniform column cost includes the original raw quotient margin. -/
theorem raw_margin_le_uniform_column_cost (b g : PTm n) :
    Γ ⊢[PRAAx] le (two*denominatorLinear b) (uniformColumnCost b g) := by
  let B := two*denominatorLinear b
  let F := succ zero*factorError g zero+two
  have hF : Γ ⊢[PRAAx] le one F := le_trans Common.one_le_two (le_add_left _ _)
  have row : Γ ⊢[PRAAx] le B (uniformRowCost b g) :=
    le_trans (le_congr (Common.mul_one_right B) (.eqRefl _) (mul_le_mul_left B hF))
      (le_add_right _ _)
  have col : Γ ⊢[PRAAx] le (uniformRowCost b g) (uniformColumnCost b g) :=
    le_trans (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right _ Common.one_le_two)) (le_add_left _ _)
  exact le_trans row col

/-- The same uniform precision pays the original quotient's raw margin. -/
theorem uniform_quotient_paid (r q b g s : PTm n)
    (hs : Γ ⊢[PRAAx] le (uniformPrecisionAtGap r q b g) s) :
    Γ ⊢[PRAAx] le (two*denominatorLinear b) (unit s) := by
  let D := succ (count q)
  let A := uniformColumnCost b g
  have arity : Γ ⊢[PRAAx] le A (D*A) :=
    le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right A (Common.one_le_succ (count q)))
  have hUnit : Γ ⊢[PRAAx] le (D*A) (unit s) :=
    le_trans (binary_length_correct _).andE₁ (unit_monotone (le_trans (le_add_left _ _) hs))
  exact le_trans (raw_margin_le_uniform_column_cost b g) (le_trans arity hUnit)

/-- The actual finite prefix reaches the original named mean at a precision
depending on the denominator and gap alone. -/
theorem observed_against_named_mean_uniform_paid_at_gap (q d b m g X floor p r s t : PTm n)
    (hs : Γ ⊢[PRAAx] source q d) (hb : Γ ⊢[PRAAx] le one b) (hbm : Γ ⊢[PRAAx] lt b (b+m))
    (hg : Γ ⊢[PRAAx] le one g) (hgb : Γ ⊢[PRAAx] le g b) (hgap : Γ ⊢[PRAAx] gap g (b+m) b)
    (hStage : Γ ⊢[PRAAx] le (uniformPrecisionAtGap r q b g) s)
    (hf : Γ ⊢[PRAAx] floorsAtGap b m g X floor p s t) :
    let K := realRootClock X floor p b m
    let E := ap2 nameF t (input q (b+m) b zero zero b zero)
    Γ ⊢[PRAAx] distanceBounded (observedMean q d (p+num 552) p K b m X)
      (strictRightEulerMean s q d b m E) one (unit r) :=
  observed_against_named_mean_paid_by q d b m g X floor p r s t (uniformColumnCost b g)
    hs hb hbm hg hgb hgap (uniform_column_budget_at_gap q d b m g hs hb hbm hg hgap) hStage hf

theorem observed_against_named_mean_paid (q d b m X floor p r s t : PTm n)
    (hs : Γ ⊢[PRAAx] source q d) (hb : Γ ⊢[PRAAx] le one b) (hbm : Γ ⊢[PRAAx] lt b (b+m))
    (hStage : Γ ⊢[PRAAx] le (meanPrecision r q d b m) s)
    (hf : Γ ⊢[PRAAx] floors b m X floor p s t) :
    let K := realRootClock X floor p b m
    let E := ap2 nameF t (input q (b+m) b zero zero b zero)
    Γ ⊢[PRAAx] distanceBounded (observedMean q d (p+num 552) p K b m X)
      (strictRightEulerMean s q d b m E) one (unit r) :=
  observed_against_named_mean_paid_at_gap q d b m b X floor p r s t hs hb hbm hb
    (le_refl _) (denominator_gap b m hbm) hStage hf

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderVariableFiniteEulerName
