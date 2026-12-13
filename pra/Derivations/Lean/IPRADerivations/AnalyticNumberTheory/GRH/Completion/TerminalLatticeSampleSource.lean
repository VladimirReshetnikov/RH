import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleAccuracy
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGeneratorProjection
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeChartMixedDivision

/-! After division by the common scale, every reconstructed
target is exactly the unscaled Horner evaluation. Consequently the
size bound used in the determinant estimates need not pay for
the potentially large common denominator. -/

set_option autoImplicit false
set_option maxHeartbeats 390000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (length entry_congr)
open RationalGaussianEmbedding (embed embed_congr)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open GaussianRationalHorner (qmul)
open TerminalLatticeCyclic (moments scale packet subst_moments subst_scale subst_packet)
open TerminalTraceRecovery (vector subst_vector signed)
open TerminalLatticeSource (integers subst_integers radius radius_one observed observed_data
  observed_tracks traceCost subst_traceCost subst_observed)
open TerminalLatticeCyclic (normalized labelled_recovery)
open TerminalTraceGenerator (labels relation element)
open TerminalTraceClock (comparison)
open TerminalLatticeCyclic (scale_positive)
open TerminalGeneratorReadback (value)
open TerminalGeneratorMixed (image factor subst_factor targets)
open TerminalGeneratorProjection (source)
open TerminalGeneratorHankel (images)
open GaussianRationalVariableHornerBudget (size_prefix denominator_positive)
open GaussianCoefficientNameBounds (bounded_radius_mono_den bounded_radius_mono_one)
open RationalPolynomialGaussianEmbedding (coefficients coefficients_length subst_coefficients)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalHorner (horner_canonical)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def height (F H m : PTm n) :=
  GaussianRationalVariableHornerBudget.size (coefficients H m) (radius F m) m
ipra_subst height

theorem unscaled (B H m D i : PTm n) (hd : Γ ⊢[PRAAx] le one D)
    (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] entry (targets (input B H m D) m) i ≐ value H m (entry B i) := by
  have f : Γ ⊢[PRAAx] factor (fstT (input B H m D)) ≐ factor D := by
    unfold input
    ipra_rw [fst_pair D (TerminalLatticeMixed.coordinates (multiplier D) (TerminalCrossScalar.rows H m) m B)]
  refine (image _ _ _ hi).eqTrans ((qmul_congr f (coordinate _ _ _ _ _ hi)).eqTrans ?_)
  exact (TerminalLatticeMixed.cancel D _ hd (horner_canonical _ _ _)).eqTrans (original_value _ _ _)

theorem height_at (F H m u i : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (rank : Γ ⊢[PRAAx] TerminalEulerRank.test F m)
    (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] bounded (entry (targets (samples F H m u) m) i) (height F H m) one := by
  have x := (observed_data F m u hm rank).andE₂.andE₁
  ipra_specialize x at i as z with [hi] using [images]
  have a := unscaled (observed F m u) H m (scale F H m) i (scale_positive F H m) hi
  have b := size_prefix (coefficients H m) (radius F m) (entry (observed F m u) i)
    (length (coefficients H m)) z (le_refl _)
  refine bound_congr a.eqSymm ?_ (.eqRefl _)
    (bounded_radius_mono_den (le_refl one) (denominator_positive (coefficients H m)) b)
  unfold height
  ipra_rw [coefficients_length H m]

theorem source_data (F H m D u C : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (int : Γ ⊢[PRAAx] integers F m) (rank : Γ ⊢[PRAAx] TerminalEulerRank.test F m)
    (hd : Γ ⊢[PRAAx] le one D) (hu : Γ ⊢[PRAAx] le (stage F H m D) u)
    (hc : Γ ⊢[PRAAx] le (height F H m) C) :
    Γ ⊢[PRAAx] source (observed F m u) m D C (samples F H m u) := by
  refine .andI (le_congr (.eqRefl _) (fst_pair _ _).eqSymm (scale_positive _ _ _))
    (.andI ?_ (mixed_data _ _ _ _ _ hm int rank hd hu))
  unfold images
  ipra_enter [hi] with [hm,rank,hc] using [subst_height,subst_samples,TerminalEulerRank.subst_test]
  exact bounded_radius_mono_one hc (height_at _ _ _ _ _ hm rank hi)

#print axioms unscaled
#print axioms height_at
#print axioms source_data

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
