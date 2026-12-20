import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.GaussianCommonDenominatorSum
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.GaussianNaturalFraction
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianRationalDistributivity
import IPRADerivations.Core.BinderTactics

/-! Finite Gaussian power series with natural coefficients and their common-denominator formula. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.Analysis.GaussianNaturalPowerSeries

open_ipra
open GaussianDominantPairAlgebra (radiusPoint radius_congr radius_power subst_radiusPoint)
open GaussianCommonDenominatorSum (radiusBody radiusData radius_body_at radius_sum subst_radiusData)
open GaussianNaturalFraction (radius_scale_left radius_add_same radius_rescale)
open GaussianRationalFiniteSum (sum termsEqual)
open GaussianRationalHorner (qadd qmul subst_qmul)
open GaussianRationalMetric (qsub)
open GaussianRationalReciprocal (power subst_power)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr qsub_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def powerRow (f : PTm 2) : PTm 2 :=
  qmul (radiusPoint (inst2 f (var 0) (fstT (var 1))) one) (power (sndT (var 1)) (var 0))

def powerSeries (f : PTm 2) (N x b : PTm n) : PTm n := sum (powerRow f) N (pairT x b)

/-- Read the coefficient and the power at one input pair. -/
theorem power_series_row (f : PTm 2) (i x b : PTm n) :
    Γ ⊢[PRAAx] inst2 (powerRow f) i (pairT x b) ≐
      qmul (radiusPoint (inst2 f i x) one) (power b i) := by
  change Γ ⊢[PRAAx] Syn.subst ![i,pairT x b] (powerRow f) ≐ _
  simp only [powerRow,subst_qmul,subst_radiusPoint,subst_power,subst_inst2,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,one,PTm.subst_succ,PTm.subst_zero]
  ipra_congr
    (qmul (radiusPoint (inst2 f (var 0) (var 1)) one) (power (var 2) (var 0)) : PTm 3)
    with [.eqRefl i,fst_pair x b,snd_pair x b]

def geometricNumeratorData (N x U V : PTm n) : PTm n :=
  pairT x (pairT N (pairT U V))

ipra_subst geometricNumeratorData

def geometricNumeratorBody (f : PTm 2) : PTm 2 :=
  let p := var 1
  let i := var 0
  let x := fstT p
  let data := sndT p
  let N := fstT data
  let U := fstT (sndT data)
  let V := sndT (sndT data)
  inst2 f i x*pw U i*pw V (monus N i)

/-- The unweighted coefficients share the exact natural geometric
numerators U^i V^(N−i) at a rational base U/V. -/
def geometricNumerator (f : PTm 2) (N x U V : PTm n) : PTm n :=
  ap2 (sumF (geometricNumeratorBody f)) N (geometricNumeratorData N x U V)

theorem geometric_numerator_row (f : PTm 2) (i N x U V : PTm n) :
    Γ ⊢[PRAAx] inst2 (geometricNumeratorBody f) i (geometricNumeratorData N x U V) ≐
      inst2 f i x*pw U i*pw V (monus N i) := by
  let p := geometricNumeratorData N x U V
  have tail : Γ ⊢[PRAAx] sndT p ≐ pairT N (pairT U V) := snd_pair _ _
  have head : Γ ⊢[PRAAx] fstT p ≐ x := fst_pair _ _
  have uv := tail.sndE
  change Γ ⊢[PRAAx] Syn.subst ![i,p] (geometricNumeratorBody f) ≐ _
  simp only [geometricNumeratorBody,subst_inst2,PTm.subst_mul,PTm.subst_monus,pw,subst_ap2,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  exact congrMul (congrMul (congrInst2 f (.eqRefl i) head)
    (congrAp2 powF (.eqRefl i) uv.fstE)) (congrAp2 powF (congrMonus tail.fstE (.eqRefl i)) uv.sndE)

private theorem rational_power_row (f : PTm 2) (i N x U V : PTm n)
    (hV : Γ ⊢[PRAAx] le one V) (hi : Γ ⊢[PRAAx] le i N) :
    Γ ⊢[PRAAx] inst2 (powerRow f) i (pairT x (radiusPoint U V)) ≐
      radiusPoint (inst2 (geometricNumeratorBody f) i (geometricNumeratorData N x U V)) (pw V N) := by
  let a := inst2 f i x; let W := pw V (monus N i); have hp := pw_one_le hV i
  have split : Γ ⊢[PRAAx] pw V N ≐ pw V i*W :=
    (congrAp2 powF (eq_add_of_le hi) (.eqRefl _)).eqTrans (pw_add V i (monus N i))
  have product := radius_scale_left a (pw U i) (pw V i) hp
  exact ((power_series_row f i x (radiusPoint U V)).eqTrans (qmul_congr (.eqRefl _) (radius_power U V i hV))).eqTrans
    (product.eqTrans ((radius_rescale (a*pw U i) (pw V i) W hp (pw_one_le hV (monus N i))).eqSymm.eqTrans
      (radius_congr (geometric_numerator_row f i N x U V).eqSymm split.eqSymm)))

/-- An arbitrary rational base with positive denominator has an exact
denominator-cleared readback without altering the original coefficients or cutoff. -/
theorem power_series_at_ratio (f : PTm 2) (N x U V : PTm n) (hV : Γ ⊢[PRAAx] le one V) :
    Γ ⊢[PRAAx] powerSeries f N x (radiusPoint U V) ≐
      radiusPoint (geometricNumerator f N x U V) (pw V N) := by
  let F := powerRow f; let G := geometricNumeratorBody f; let D := pw V N
  let p := pairT x (radiusPoint U V); let q := geometricNumeratorData N x U V
  refine (GaussianRationalFiniteSum.sum_congr_bounded F (radiusBody G) N p (radiusData one D q)
    (.allI (.impI ?_))).eqTrans ((radius_sum G one D q N (pw_one_le hV N)).eqTrans (radius_congr (one_mul _) (.eqRefl _)))
  let s (t : PTm n) := Syn.shift t; let i : PTm (n+1) := var 0
  let D' := pw (s V) (s N); let q' := geometricNumeratorData (s N) (s x) (s U) (s V)
  let Δ := lt i (s N) :: Γ.map Fm.shift
  have dst : Δ ⊢[PRAAx] inst2 (radiusBody G) i (radiusData one D' q') ≐ radiusPoint (inst2 G i q') D' :=
    (radius_body_at G one D' q' i).eqTrans (radius_congr (one_mul _) (.eqRefl _))
  simpa only [Δ,s,i,D',q',F,G,D,p,q,Syn.shift,subst_geometricNumeratorData,subst_radiusPoint,
    subst_radiusData,subst_pairT,pw,subst_ap2,one,PTm.subst_succ,PTm.subst_zero] using
    (rational_power_row (Γ := Δ) f i (s N) (s x) (s U) (s V) (Order.shift_one_le hV).wk (le_of_lt Prf.hyp0)).eqTrans
      dst.eqSymm

/-- At every rational node the two signed series use the same
cleared denominator, hence the same cutoffs can be
used on both integer columns. -/
theorem signed_series_at_ratio (fpos fneg : PTm 2) (N x U V : PTm n) (hV : Γ ⊢[PRAAx] le one V) :
    Γ ⊢[PRAAx] qsub (powerSeries fpos N x (radiusPoint U V)) (powerSeries fneg N x (radiusPoint U V)) ≐
      qsub (radiusPoint (geometricNumerator fpos N x U V) (pw V N))
        (radiusPoint (geometricNumerator fneg N x U V) (pw V N)) :=
  qsub_congr (power_series_at_ratio fpos N x U V hV) (power_series_at_ratio fneg N x U V hV)

/-- Equal natural coefficients on the original finite horizon give
exactly the same numerical power series at the supplied base. -/
theorem power_series_coefficients_congr (f g : PTm 2) (N x b : PTm n)
    (rows : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      inst2 f (var 0) (Syn.shift x) ≐ inst2 g (var 0) (Syn.shift x))) :
    Γ ⊢[PRAAx] powerSeries f N x b ≐ powerSeries g N x b := by
  unfold powerSeries; apply GaussianRationalFiniteSum.sum_congr_bounded; unfold termsEqual
  ipra_enter [index] using [subst_pairT]
  let s (t : PTm n) := Syn.shift t; let i : PTm (n+1) := var 0
  exact (power_series_row f i (s x) (s b)).eqTrans
    ((qmul_congr (radius_congr (rows.allOpen.wk.impE index) (.eqRefl _)) (.eqRefl _)).eqTrans
      (power_series_row g i (s x) (s b)).eqSymm)

/-- Add natural coefficients before the power series or add the two
numerical series at a common base. -/
theorem power_series_add (f g : PTm 2) (N x b : PTm n) :
    Γ ⊢[PRAAx] powerSeries (f+g) N x b ≐ qadd (powerSeries f N x b) (powerSeries g N x b) := by
  let F := powerRow f; let G := powerRow g; let y := pairT x b
  refine (GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_).eqTrans (GaussianRationalFiniteSum.sum_add F G N y)
  unfold termsEqual; ipra_enter [index] using [y,subst_pairT]
  let s (t : PTm n) := Syn.shift t; let i : PTm (n+1) := var 0
  let u := radiusPoint (inst2 f i (s x)) one; let v := radiusPoint (inst2 g i (s x)) one; let d := power (s b) i
  let Δ := lt i (s N) :: Γ.map Fm.shift
  have src : Δ ⊢[PRAAx] inst2 (powerRow (f+g)) i (pairT (s x) (s b)) ≐
      qmul (radiusPoint (inst2 f i (s x)+inst2 g i (s x)) one) d := by
    simpa only [inst2,PTm.subst_add] using power_series_row (Γ := Δ) (f+g) i (s x) (s b)
  exact src.eqTrans ((qmul_congr (radius_add_same _ _ one (le_refl one)).eqSymm (.eqRefl d)).eqTrans
    ((GaussianRationalDistributivity.qadd_mul u v d).eqTrans
      (qadd_congr (power_series_row f i (s x) (s b)).eqSymm (power_series_row g i (s x) (s b)).eqSymm)))

end LeanProofs.IPRA.Analysis.GaussianNaturalPowerSeries
