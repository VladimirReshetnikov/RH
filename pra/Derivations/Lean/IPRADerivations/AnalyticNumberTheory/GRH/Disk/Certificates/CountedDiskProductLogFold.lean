import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Certificates.CountedDiskSquaredNormLogProduct
import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Mercator.CountedDiskMercatorFactorLog
import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.Estimates.GaussianRationalFiniteLowerProduct
import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.SpecializeTactic
import IPRADerivations.Core.EvalTactics
import IPRADerivations.Core.RewriteTactics
import IPRADerivations.Analysis.RationalArithmetic.Distances.MetricTactics

/-! The original squared-norm logarithm of a finite product of
nonvanishing Gaussian rationals, with a paid finite sum of factor logs. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskProductLogFold

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qadd qmul)
open GaussianRationalSyntheticDivision (qone)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalLowerBounds (lower lower_from_representation product_lower)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalFiniteProduct (qprod product_zero product_succ)
open GaussianRationalFiniteLowerProduct (factorsLower subst_factorsLower)
open GaussianRationalFiniteSum (sum)
open GaussianCoefficientNameBounds (unit unit_positive)
open CountedDiskMercatorRadialTelescope (logSample)
open CountedDiskMercatorFactorLog (center_sample_error)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def logBody (f : PTm 2) : PTm 2 :=
  logSample (fstT (var 1)) (inst2 f (var 0) (sndT (var 1)))

def logSum (f : PTm 2) (N p x : PTm n) : PTm n :=
  sum (logBody f) N (pairT p x)

ipra_subst logSum

theorem log_at (f : PTm 2) (i p x : PTm n) :
    Γ ⊢[PRAAx] inst2 (logBody f) i (pairT p x) ≐ logSample p (inst2 f i x) := by
  ipra_eval [logBody]
  ipra_congr! with [congrInst2 f (.eqRefl i) (snd_pair p x)]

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
  refine .andI (by ipra_transport one_lower with [e, (pw_zero D).eqSymm]) ?_
  ipra_transport (center_sample_error (Γ := le zero N :: Γ) p) with
    [(by ipra_congr! with [e] : _ ⊢[PRAAx] logSample p qone ≐ logSample p (qprod f zero x)),
     (GaussianRationalFiniteSum.sum_zero (logBody f) (pairT p x)).eqSymm]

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
  have lowerNext : Δ ⊢[PRAAx] lower (qprod f (succ i) x) one (pw D (succ i)) := by
    ipra_transport (product_lower a b one A one D apos hD before.andE₁ bLower) with [e.eqSymm, (pw_succ D i).eqSymm]
  have left : Δ ⊢[PRAAx] logSample p (qmul a b) ≐ logSample p (qprod f (succ i) x) := by
    ipra_congr! with [e.eqSymm]
  have localBound := distance_congr left (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (CountedDiskSquaredNormLogProduct.log_product_sample p a b A D apos hD before.andE₁ bLower)
  have old := GaussianNameArithmetic.sum_distance L (logSum f i p x) T T
    (num 25+num 5*i) zero (unit p) (unit_positive _) before.andE₂
    (MetricTactics.distance_refl (unit_positive (Γ := Δ) p))
  have read : Δ ⊢[PRAAx] qadd (logSum f i p x) T ≐ logSum f (succ i) p x := by
    unfold logSum
    ipra_rw [GaussianRationalFiniteSum.sum_succ (logBody f) i (pairT p x), log_at f i p x]
  refine .andI lowerNext ?_
  ipra_metric_chain [localBound, old] with [unit_positive (Γ := Δ) p, read]

/-- The logarithm and factor observations use the same clock. The
accumulated error is linear in the number of product entries. -/
theorem fold_log (f : PTm 2) (N D p x : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] factorsLower f N x D) :
    Γ ⊢[PRAAx] lower (qprod f N x) one (pw D N) ⋏
      distanceBounded (logSample p (qprod f N x)) (logSum f N p x) (num 25+num 5*N) (unit p) := by
  suffices h0 : Γ ⊢[PRAAx] prefixLaw f N D p x N from h0.impE (le_refl _)
  ipra_qfind_at N with (prefixLaw f (Syn.shift N) (Syn.shift D) (Syn.shift p) (Syn.shift x) (var 0))
    (by exact ⟨le_QF _ _, le_QF _ _, le_QF _ _⟩) [subst_prefixLaw]
  · exact prefix_zero f N D p x
  · exact prefix_succ f _ _ _ _ _ (Order.shift_one_le hD).wk
      (by simpa only [Fm.shift, Syn.shift, subst_factorsLower] using h.shift.wk) Prf.hyp0

#print axioms fold_log

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskProductLogFold
