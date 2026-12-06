import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderPositiveLaplaceFiniteStep

/-! Positivity of the actual finite Laplace moments bounds the same
Taylor polynomial at every complex point of the normalized disk. -/

set_option autoImplicit false
set_option maxHeartbeats 1050000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderPositiveLaplaceDisk

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (bounded_radius_mono)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianPositiveExponentialProduct (positive_coefficient)
open GaussianPositiveRadiusFiniteSum (boundBy bound_congr rowBounds sum_bound enlarge_radius)
open GaussianPositiveRealArithmetic (positive positive_congr positive_multiply positive_sum positive_term positiveTerms)
open GaussianRationalFiniteSum (sum sum_canonical)
open GaussianRationalFubini (column columnBody columnSumBody column_entry column_sum_at)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (power subst_power)
open PrimeRemainderPositiveLaplaceMoments (matrix entry subst_entry shiftedPrefix shifted_prefix_as_moments)
open PrimeRemainderPositiveLaplaceTail (positive_self_radius)
open RationalArgmin (rationalLE)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem matrix_entry (weight argument : PTm 2) (i j x : PTm n) :
    inst3 (matrix weight argument) i j x = entry weight argument i j x := by
  simp only [matrix,inst3,subst_entry,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.head_cons,Matrix.tail_cons]

theorem positive_moment (weight argument : PTm 2) (j N x : PTm n)
    (hw : Γ ⊢[PRAAx] positiveTerms weight N x) (ha : Γ ⊢[PRAAx] positiveTerms argument N x) :
    Γ ⊢[PRAAx] positive (column (matrix weight argument) j N x) := by
  unfold column
  apply positive_sum
  unfold positiveTerms
  ipra_enter [i] with [hw,ha] using [GaussianPositiveRealArithmetic.subst_positiveTerms,subst_pairT,Syn.subst_inst_shift]
  let Δ := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift
  have e := column_entry (Γ := Δ) (matrix weight argument) (var 0) (Syn.shift j) (Syn.shift x)
  rw [GaussianRationalFubini.column_body_at] at e
  simp only [matrix_entry] at e ⊢
  exact positive_congr e.eqSymm
    (positive_multiply _ _ (positive_term weight _ _ _ hw i)
      (positive_coefficient _ _ (positive_term argument _ _ _ ha i)))

def diskData (z N x : PTm n) : PTm n := pairT z (pairT N x)

def diskBody (weight argument : PTm 2) : PTm 2 :=
  let z := var 1
  qmul (power (fstT z) (var 0)) (column (matrix weight argument) (var 0) (fstT (sndT z)) (sndT (sndT z)))

def diskPrefix (weight argument : PTm 2) (N J x z : PTm n) : PTm n :=
  sum (diskBody weight argument) J (diskData z N x)

ipra_subst diskData
ipra_subst diskPrefix

theorem disk_body_at (weight argument : PTm 2) (j N x z : PTm n) :
    Γ ⊢[PRAAx] inst2 (diskBody weight argument) j (diskData z N x) ≐
      qmul (power z j) (column (matrix weight argument) j N x) := by
  have e := snd_pair (Γ := Γ) z (pairT N x)
  simp only [diskBody,inst2,subst_qmul,subst_power,GaussianRationalFubini.subst_column,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  exact GaussianRationalSyntheticDivision.qmul_congr
    (congrAp2 GaussianRationalReciprocal.powerF (.eqRefl _) (fst_pair _ _))
    (GaussianRationalFiniteSum.sum_index_congr _ ((congrFst e).eqTrans (fst_pair _ _))
      (congrPairT (.eqRefl _) ((congrSnd e).eqTrans (snd_pair _ _))))

private theorem unit_power (z j : PTm n) (hz : Γ ⊢[PRAAx] bounded z one one) :
    Γ ⊢[PRAAx] bounded (power z j) one one :=
  GaussianRationalReciprocal.bound_congr (.eqRefl _) (LeanProofs.IPRA.AnalyticNumberTheory.Order.pw_one_base j)
    (.eqRefl _) (GaussianRationalPowerDifference.bounded_power_integer z one j hz)

private theorem times_unit (z c : PTm n) (hz : Γ ⊢[PRAAx] bounded z one one) (hc : Γ ⊢[PRAAx] boundBy c c) :
    Γ ⊢[PRAAx] boundBy (qmul z c) c := by
  let A := GaussianPositiveRealArithmetic.numerator (fstT c)
  let D := RationalSupMetric.denominatorOf (fstT c)
  have hD := RationalArgmin.denominator_positive (Γ := Γ) (fstT c)
  exact .andI hc.andE₁ (GaussianRationalReciprocal.bound_congr (.eqRefl _) (one_mul A) (one_mul D)
    (GaussianRationalReciprocal.bounded_product z c one one A D (le_refl one) hD hz hc.andE₂))

/-- An arbitrary point of the unit disk is evaluated using the exact
finite moment columns. The positive shifted quadrature bounds its norm. -/
theorem disk_prefix_dominated (weight argument : PTm 2) (N J x z : PTm n)
    (hw : Γ ⊢[PRAAx] positiveTerms weight N x) (ha : Γ ⊢[PRAAx] positiveTerms argument N x)
    (hz : Γ ⊢[PRAAx] bounded z one one) :
    Γ ⊢[PRAAx] boundBy (diskPrefix weight argument N J x z) (shiftedPrefix weight argument N J x) := by
  let m := matrix weight argument
  let f := diskBody weight argument
  let g := columnSumBody m
  have rows : Γ ⊢[PRAAx] rowBounds f g J (diskData z N x) (pairT N x) := by
    unfold rowBounds
    ipra_enter [j] with [hw,ha,hz] using [GaussianPositiveRealArithmetic.subst_positiveTerms,
      GaussianRationalMetric.subst_bounded,subst_diskData,subst_pairT]
    let Δ := lt (var 0) (Syn.shift J) :: Γ.map Fm.shift
    let col := column m (var 0) (Syn.shift N) (Syn.shift x)
    have cp := positive_moment weight argument (var 0) (Syn.shift N) (Syn.shift x) hw ha
    have cc : Δ ⊢[PRAAx] GaussianRationalHorner.canonical col := sum_canonical _ _ _
    have core := times_unit (power (Syn.shift z) (var 0)) col (unit_power (Syn.shift z) (var 0) hz) (positive_self_radius col cp cc)
    exact bound_congr (disk_body_at weight argument (var 0) (Syn.shift N) (Syn.shift x) (Syn.shift z)).eqSymm
      (column_sum_at m (var 0) (Syn.shift N) (Syn.shift x)).eqSymm core
  exact bound_congr (.eqRefl _) (shifted_prefix_as_moments weight argument N J x).eqSymm
    (sum_bound f g J (diskData z N x) (pairT N x) rows)

/-- Transport the positive real bound to the entire finite complex disk. -/
theorem disk_prefix_cap (weight argument : PTm 2) (N J x z B : PTm n)
    (hw : Γ ⊢[PRAAx] positiveTerms weight N x) (ha : Γ ⊢[PRAAx] positiveTerms argument N x)
    (hz : Γ ⊢[PRAAx] bounded z one one)
    (h : Γ ⊢[PRAAx] rationalLE (fstT (shiftedPrefix weight argument N J x)) (fstT (radiusPoint B one))) :
    Γ ⊢[PRAAx] bounded (diskPrefix weight argument N J x z) B one := by
  let u := diskPrefix weight argument N J x z
  let r := shiftedPrefix weight argument N J x
  let s := fstT (radiusPoint B one)
  have hp := (GaussianDominantPairAlgebra.radius_represents (Γ := Γ) B one (le_refl one)).andE₁
  have rate := enlarge_radius u r s B one zero one (disk_prefix_dominated weight argument N J x z hw ha hz)
    (le_refl one) (le_refl one)
    (GaussianRationalHorner.scalar_congr (.eqRefl _) (by
      apply ZT.derive
      simp only [GaussianDominantPairAlgebra.radiusNumerator,ComplexLogarithmRemainder.eval_re_code,ZT.toZ_ofNat])
      (.eqRefl _) hp)
    (RationalValueBounds.upper_of_order _ _ _ _ h)
  exact GaussianRationalReciprocal.bound_congr (.eqRefl _) (by ipra_ring) (one_mul _) rate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderPositiveLaplaceDisk
