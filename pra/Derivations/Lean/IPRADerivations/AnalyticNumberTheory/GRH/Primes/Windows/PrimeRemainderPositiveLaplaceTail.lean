import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderPositiveLaplaceCauchyPayment
import IPRADerivations.Analysis.FiniteOperations.FiniteSums.GaussianPositiveRadiusFiniteSum
import IPRADerivations.Analysis.Polynomials.Translation.GaussianInverseBinomialRows

/-! The omitted exponential terms are controlled by one dyadic radius
times the actual positive mass of the shorter integration window. -/

set_option autoImplicit false
set_option maxHeartbeats 720000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderPositiveLaplaceTail

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianDominantPairAlgebra (radiusPoint radiusNumerator radius_numerator_norm subst_radiusPoint)
open GaussianInverseBinomialRows (pairAddBody pair_add_at pair_sum_add)
open GaussianPositiveExponentialOrder (radius_real_representation)
open GaussianPositiveExponentialTermBound (actual_positive_fraction)
open GaussianPositiveRadiusFiniteSum (boundBy rowBounds row_at subst_rowBounds)
open GaussianPositiveRealArithmetic (positive natural_representation)
open GaussianRationalCoefficientScaling (qmul_add)
open GaussianRationalExponentialTail
  (cutoff dyadic_tail_bound precisionDenominator precision_positive prefix_split scalarPrefix
    subst_cutoff subst_precisionDenominator subst_tail tail)
open GaussianRationalFiniteSum
  (multiplyBody multiply_body_at sum sum_canonical sum_multiply termsEqual)
open GaussianRationalHorner (qadd qmul canonical represents represents_congr subst_qmul)
open GaussianRationalMetric (bounded bounded_of_cleared qsub subst_bounded)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalSyntheticDivision (qadd_sub_cancel qmul_congr qsub_congr)
open PrimeRemainderPositiveLaplaceMoments (shiftedBody shiftedPrefix shifted_entry)
open RationalGaussianEmbedding (axis_roundtrip embed_from_representation)
open RationalSupMetric (denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- A nonnegative canonical real Gaussian sample is its own positive
radius for the weighted finite-sum bound. -/
theorem positive_self_radius (z : PTm n) (hz : Γ ⊢[PRAAx] positive z) (hc : Γ ⊢[PRAAx] canonical z) :
    Γ ⊢[PRAAx] boundBy z z := by
  let E := denominatorOf (fstT z)
  let A := GaussianPositiveRealArithmetic.numerator (fstT z)
  have hE : Γ ⊢[PRAAx] le one E := RationalArgmin.denominator_positive _
  have real := natural_representation (fstT z) hz.andE₂
  have read := (GaussianTranslatedNonconstant.recode_eq z hc).eqSymm.eqTrans (axis_roundtrip z hz.andE₁)
  have rep : Γ ⊢[PRAAx] represents z (radiusNumerator A) E :=
    represents_congr read.eqSymm (GaussianRootAlgebra.equal_refl _) (.eqRefl _)
      (embed_from_representation _ _ _ real)
  refine .andI hz (bounded_of_cleared z (radiusNumerator A) E A E hE hE rep ?_)
  exact le_congr (congrMul (.eqRefl _) (radius_numerator_norm A).eqSymm) (by ipra_ring) (le_refl _)

def tailData (J k x : PTm n) : PTm n := pairT (pairT J k) x
ipra_subst tailData

def tailBody (weight argument : PTm 2) : PTm 2 :=
  let i := var 0
  let z := var 1
  let J := fstT (fstT z)
  let k := sndT (fstT z)
  let x := sndT z
  qmul (inst2 weight i x) (tail (inst2 argument i x) J k)

def shiftedTail (weight argument : PTm 2) (M J k x : PTm n) : PTm n :=
  sum (tailBody weight argument) M (tailData J k x)

private theorem tail_entry (weight argument : PTm 2) (i J k x : PTm n) :
    Γ ⊢[PRAAx] inst2 (tailBody weight argument) i (tailData J k x) ≐
      qmul (inst2 weight i x) (tail (inst2 argument i x) J k) := by
  let y := tailData J k x
  change Γ ⊢[PRAAx] Syn.subst ![i,y] (tailBody weight argument) ≐ _
  simp only [tailBody,subst_qmul,subst_inst2,subst_tail,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  have readX : Γ ⊢[PRAAx] sndT y ≐ x := snd_pair _ _
  have readJ : Γ ⊢[PRAAx] fstT (fstT y) ≐ J := (congrFst (fst_pair _ _)).eqTrans (fst_pair _ _)
  have readk : Γ ⊢[PRAAx] sndT (fstT y) ≐ k := (congrSnd (fst_pair _ _)).eqTrans (snd_pair _ _)
  ipra_congr (qmul (inst2 weight (var 0) (var 1)) (tail (inst2 argument (var 0) (var 1)) (var 2) (var 3)) : PTm 4)
    with [.eqRefl i,readX,readJ,readk] using [subst_qmul,subst_inst2,subst_tail]

/-- The two actual exponential quadratures differ by the same positive
weighted finite exponential suffix in each integration row. -/
theorem literal_tail_difference (weight argument : PTm 2) (M J k x : PTm n) :
    Γ ⊢[PRAAx] qsub (shiftedPrefix weight argument M (J+k) x) (shiftedPrefix weight argument M J x) ≐
      shiftedTail weight argument M J k x := by
  let f := shiftedBody weight argument
  let g := tailBody weight argument
  let y := pairT J x
  let z := tailData J k x
  have split : Γ ⊢[PRAAx] shiftedPrefix weight argument M (J+k) x ≐
      qadd (shiftedPrefix weight argument M J x) (shiftedTail weight argument M J k x) := by
    refine (show Γ ⊢[PRAAx] sum f M (pairT (J+k) x) ≐ sum (pairAddBody f g) M (pairT y z) from ?_).eqTrans
      (pair_sum_add f g M y z)
    apply GaussianRationalFiniteSum.sum_congr_bounded
    ipra_enter [i] using [termsEqual,subst_pairT,subst_inst2,subst_tailData,y,z,PTm.subst_add]
    let Δ := lt (var 0) (Syn.shift M) :: Γ.map Fm.shift
    let w := inst2 weight (var 0) (Syn.shift x)
    let u := inst2 argument (var 0) (Syn.shift x)
    have pre := shifted_entry (Γ := Δ) weight argument (var 0) (Syn.shift J) (Syn.shift x)
    have suf := tail_entry (Γ := Δ) weight argument (var 0) (Syn.shift J) (Syn.shift k) (Syn.shift x)
    have long := shifted_entry (Γ := Δ) weight argument (var 0) (Syn.shift J+Syn.shift k) (Syn.shift x)
    have distribute := (qmul_congr (.eqRefl w) (prefix_split (Γ := Δ) u (Syn.shift J) (Syn.shift k))).eqTrans
      (qmul_add w _ _)
    have right := (pair_add_at (Γ := Δ) f g (var 0) (pairT (Syn.shift J) (Syn.shift x))
      (tailData (Syn.shift J) (Syn.shift k) (Syn.shift x))).eqTrans
      (GaussianRationalSyntheticDivision.qadd_congr pre suf)
    simpa only [Δ,f,Syn.shift] using long.eqTrans (distribute.eqTrans right.eqSymm)
  exact (qsub_congr split (.eqRefl _)).eqTrans (qadd_sub_cancel _ _ (sum_canonical g M z))

def argumentBounds (argument : PTm 2) (M x U : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift M) ⟶ bounded (inst2 argument (var 0) (Syn.shift x)) (Syn.shift U) one)
ipra_subst argumentBounds [Syn.subst_shift,Syn.shift_subst,subst_bounded,subst_inst2]

private theorem argument_at (argument : PTm 2) (M x U i : PTm n)
    (h : Γ ⊢[PRAAx] argumentBounds argument M x U) (hi : Γ ⊢[PRAAx] lt i M) :
    Γ ⊢[PRAAx] bounded (inst2 argument i x) U one := by
  apply Prf.impE _ hi
  simpa only [argumentBounds,Fm.subst_imp,subst_lt,subst_bounded,subst_inst2,
    Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift,one,PTm.subst_succ,PTm.subst_zero] using h.allE i

/-- The scalar exponential truncation needs its own clock. The later
disk approximation can require any larger precision independently. -/
theorem shifted_tail_mass_bound (weight argument : PTm 2) (M x U p k : PTm n)
    (hw : Γ ⊢[PRAAx] rowBounds weight weight M x x)
    (ha : Γ ⊢[PRAAx] argumentBounds argument M x U) :
    let J := cutoff U p
    let δ := radiusPoint one (precisionDenominator p)
    Γ ⊢[PRAAx] boundBy (qsub (shiftedPrefix weight argument M (J+k) x) (shiftedPrefix weight argument M J x))
      (qmul δ (sum weight M x)) := by
  intro J δ
  let f := tailBody weight argument
  let g := multiplyBody weight
  let y := tailData J k x
  let z := pairT δ x
  have small : Γ ⊢[PRAAx] rowBounds f g M y z := by
    unfold rowBounds
    ipra_enter [i] with [hw,ha] using [subst_rowBounds,subst_argumentBounds,subst_tailData,subst_pairT,subst_inst2,
      subst_radiusPoint,subst_precisionDenominator,subst_cutoff,y,z,J,δ]
    let Δ := lt (var 0) (Syn.shift M) :: Γ.map Fm.shift
    let w := inst2 weight (var 0) (Syn.shift x)
    let u := inst2 argument (var 0) (Syn.shift x)
    let D := precisionDenominator (Syn.shift p)
    let e := radiusPoint one D
    let t := tail u (cutoff (Syn.shift U) (Syn.shift p)) (Syn.shift k)
    have H := precision_positive (Γ := Δ) (Syn.shift p)
    have paid : Δ ⊢[PRAAx] boundBy t e :=
      GaussianPositiveRadiusFiniteSum.from_representation _ _ one D H
        (actual_positive_fraction one D H) (radius_real_representation one D H)
        (dyadic_tail_bound u (Syn.shift U) (Syn.shift p) (Syn.shift k)
          (argument_at argument (Syn.shift M) (Syn.shift x) (Syn.shift U) (var 0) ha i))
    have pair := GaussianPositiveRadiusFiniteSum.multiply_bound w t w e
      (row_at weight weight (Syn.shift M) (Syn.shift x) (Syn.shift x) (var 0) hw i) paid
    have read := multiply_body_at (Γ := Δ) weight e (var 0) (Syn.shift x)
    exact GaussianPositiveRadiusFiniteSum.bound_congr
      (tail_entry weight argument (var 0) (cutoff (Syn.shift U) (Syn.shift p)) (Syn.shift k) (Syn.shift x)).eqSymm
      ((qmul_commutative w e).eqTrans read.eqSymm) pair
  have bound := GaussianPositiveRadiusFiniteSum.sum_bound f g M y z small
  exact GaussianPositiveRadiusFiniteSum.bound_congr
    (literal_tail_difference weight argument M J k x).eqSymm (sum_multiply weight δ M x) bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderPositiveLaplaceTail
