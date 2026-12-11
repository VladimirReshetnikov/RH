import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Certificates.CountedDiskSquaredNormLogProduct
import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Mercator.CountedDiskMercatorFactorLog
import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.Estimates.GaussianRationalFiniteLowerProduct
import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.SpecializeTactic

/-! The original squared-norm logarithm of a finite product of
nonvanishing Gaussian rationals, with a paid finite sum of factor logs. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskProductLogFold

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qadd qmul)
open GaussianRationalSyntheticDivision (qone qadd_congr)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalLowerBounds (lower lower_congr lower_from_representation product_lower)
open GaussianRationalDistanceOrder (distance_congr distance_triangle_same)
open GaussianRationalFiniteProduct (qprod product_zero product_succ)
open GaussianRationalFiniteLowerProduct (factorsLower subst_factorsLower)
open GaussianRationalFiniteSum (sum)
open GaussianCoefficientNameBounds (unit unit_positive)
open CountedDiskMercatorRadialTelescope (logSample subst_logSample)
open CountedDiskMercatorFactorLog (center_sample_error)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def logBody (f : PTm 2) : PTm 2 :=
  logSample (fstT (var 1)) (inst2 f (var 0) (sndT (var 1)))

def logSum (f : PTm 2) (N p x : PTm n) : PTm n :=
  sum (logBody f) N (pairT p x)

ipra_subst logSum

theorem log_at (f : PTm 2) (i p x : PTm n) :
    Γ ⊢[PRAAx] inst2 (logBody f) i (pairT p x) ≐ logSample p (inst2 f i x) := by
  change Γ ⊢[PRAAx] Syn.subst ![i, pairT p x] (logBody f) ≐ logSample p (inst2 f i x)
  simp only [logBody, subst_logSample, subst_inst2, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_congr (logSample (var 0) (inst2 f (var 1) (var 2)) : PTm 3)
    with [fst_pair p x, Prf.eqRefl i, snd_pair p x] using [subst_inst2]

private theorem one_lower : Γ ⊢[PRAAx] lower (qone : PTm n) one one :=
  lower_from_representation qone ComplexLogarithmRemainder.oneCode one one one (le_refl _) (le_refl _)
    (GaussianRationalHorner.ofGaussian_represents _ _ (le_refl _))
    (le_congr (by ipra_ring)
      ((congrMul (one_mul one) ComplexLogarithmRemainder.normSq_one).eqTrans (one_mul _)).eqSymm (le_refl one))

private def prefixLaw (f : PTm 2) (N D p x i : PTm n) : Fm PTm n := le i N ⟶
  lower (qprod f i x) one (pw D i) ⋏
    distanceBounded (logSample p (qprod f i x)) (logSum f i p x) (num 25+num 5*i) (unit p)

ipra_subst prefixLaw

private theorem prefix_zero (f : PTm 2) (N D p x : PTm n) :
    Γ ⊢[PRAAx] prefixLaw f N D p x zero := by
  refine .impI ?_
  have e := (product_zero (Γ := le zero N :: Γ) f x).eqSymm
  have read : le zero N :: Γ ⊢[PRAAx] logSample p qone ≐ logSample p (qprod f zero x) := by
    ipra_congr (logSample (var 0) (var 1) : PTm 2) with [Prf.eqRefl p, e]
  exact .andI (lower_congr e (.eqRefl _) (pw_zero _).eqSymm one_lower)
    (distance_congr read (GaussianRationalFiniteSum.sum_zero (logBody f) (pairT p x)).eqSymm (by ipra_ring) (.eqRefl _)
      (center_sample_error p))

private theorem prefix_succ (f : PTm 2) (N D p x i : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (h : Γ ⊢[PRAAx] factorsLower f N x D)
    (ih : Γ ⊢[PRAAx] prefixLaw f N D p x i) : Γ ⊢[PRAAx] prefixLaw f N D p x (succ i) := by
  unfold prefixLaw at ih ⊢
  ipra_enter [hi] with [hD, h, ih]
  let Δ := le (succ i) N :: Γ
  let a := qprod f i x
  let b := inst2 f i x
  let A := pw D i
  let L := logSample p a
  let T := logSample p b
  have before := ih.impE (le_of_lt hi)
  ipra_specialize h at i as bLower with [hi] using [factorsLower, subst_inst2]
  have apos := pw_one_le hD i
  have e := product_succ (Γ := Δ) f i x
  have lowerNext := lower_congr e.eqSymm (one_mul one) (pw_succ D i).eqSymm
    (product_lower a b one A one D apos hD before.andE₁ bLower)
  have left : Δ ⊢[PRAAx] logSample p (qmul a b) ≐ logSample p (qprod f (succ i) x) := by
    ipra_congr (logSample (var 0) (var 1) : PTm 2) with [Prf.eqRefl p, e.eqSymm]
  have localBound : Δ ⊢[PRAAx]
      distanceBounded (logSample p (qprod f (succ i) x)) (qadd L T) (num 5) (unit p) :=
    distance_congr left (.eqRefl _) (.eqRefl _) (.eqRefl _)
      (CountedDiskSquaredNormLogProduct.log_product_sample p a b A D apos hD before.andE₁ bLower)
  have old := GaussianNameArithmetic.sum_distance L (logSum f i p x) T T
    (num 25+num 5*i) zero (unit p) (unit_positive _) before.andE₂
    (GaussianRationalPowerDifference.distance_refl_zero T (unit p) (unit_positive _))
  have read := ((GaussianRationalFiniteSum.sum_succ (Γ := Δ) (logBody f) i (pairT p x)).eqTrans
      (qadd_congr (.eqRefl _) (log_at f i p x))).eqSymm
  exact .andI lowerNext (distance_congr (.eqRefl _) read (by ipra_ring) (.eqRefl _)
    (distance_triangle_same _ _ _ _ _ _ (unit_positive _) localBound old))

/-- The logarithm and factor observations use the same clock. The
accumulated error is linear in the number of product entries. -/
theorem fold_log (f : PTm 2) (N D p x : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] factorsLower f N x D) :
    Γ ⊢[PRAAx] lower (qprod f N x) one (pw D N) ⋏
      distanceBounded (logSample p (qprod f N x)) (logSum f N p x) (num 25+num 5*N) (unit p) := by
  have hs : Γ.map Fm.shift ⊢[PRAAx] factorsLower f (Syn.shift N) (Syn.shift x) (Syn.shift D) := by
    simpa only [Fm.shift, Syn.shift, subst_factorsLower] using h.shift
  have all : Γ ⊢[PRAAx] .all (prefixLaw f (Syn.shift N) (Syn.shift D) (Syn.shift p) (Syn.shift x) (var 0)) := by
    ipra_qfind (⟨le_QF _ _, le_QF _ _, le_QF _ _⟩) [subst_prefixLaw]
    · exact prefix_zero f N D p x
    · exact prefix_succ f _ _ _ _ _ (Order.shift_one_le hD).wk hs.wk Prf.hyp0
  have done : Γ ⊢[PRAAx] prefixLaw f N D p x N := by
    simpa only [subst_prefixLaw, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using all.allE N
  exact done.impE (le_refl _)

#print axioms fold_log

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskProductLogFold
