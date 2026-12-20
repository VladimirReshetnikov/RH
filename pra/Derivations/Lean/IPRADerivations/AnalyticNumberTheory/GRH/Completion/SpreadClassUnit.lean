import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Cancellation.GaussianParallelPhases
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadGramNormalization

/-! Rational kernel on one residue field. The amplitude is 1/(J-1),
so the phase takes value 1 at zero and -1/(J-1) elsewhere. Complex
conjugation fixes both values. -/

set_option autoImplicit false
set_option maxHeartbeats 430000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadClassMass

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qmul qzero)
open GaussianRationalMetric (qsub)
open GaussianRationalNaturalScale (naturalPoint natScale_as_product)
open GaussianRationalSyntheticDivision (qsub_congr qmul_congr)
open GaussianRationalMonicReconstruction (spike_hit spike_miss)
open GaussianRationalConjugation (point point_zero point_mul point_sub point_congr)
open SpreadGramError (unitFraction subst_unitFraction real_fraction real_natural)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def unitPhase (J u v : PTm n) := phase J u (unitFraction (pred J)) v

ipra_subst unitPhase

theorem pred_pos {J : PTm n} (hj : Γ ⊢[PRAAx] le two J) :
    Γ ⊢[PRAAx] le one (pred J) := by
  have e := Common.pos_of_two_le hj
  ipra_le! with [hj,e]

theorem unit_clear (t : PTm n) (ht : Γ ⊢[PRAAx] le one t) :
    Γ ⊢[PRAAx] qmul (naturalPoint (t*t)) (qmul (unitFraction t) (unitFraction t)) ≐ naturalPoint one := by
  unfold naturalPoint unitFraction
  ipra_gauss_eq with [ht]

theorem unit_hit (J u v : PTm n) (hj : Γ ⊢[PRAAx] le two J) (h : Γ ⊢[PRAAx] v ≐ u) :
    Γ ⊢[PRAAx] unitPhase J u v ≐ naturalPoint one := by
  refine (qsub_congr ((spike_hit _ _ _ h).eqTrans (natScale_as_product _ _)) (.eqRefl _)).eqTrans ?_
  have hp := pred_pos hj
  have e := Common.pos_of_two_le hj
  unfold naturalPoint unitFraction
  ipra_gauss_eq with [hp,e]

theorem unit_miss (J u v : PTm n) (h : Γ ⊢[PRAAx] neg (v ≐ u)) :
    Γ ⊢[PRAAx] unitPhase J u v ≐ qsub qzero (unitFraction (pred J)) :=
  qsub_congr (spike_miss _ _ _ h) (.eqRefl _)

theorem unit_real (J u v : PTm n) (hj : Γ ⊢[PRAAx] le two J) :
    Γ ⊢[PRAAx] point (unitPhase J u v) ≐ unitPhase J u v := by
  ipra_cases (eq_or_ne v u) as [hit,miss] with [hj]
  · have e := unit_hit J u v hj hit
    exact (point_congr e).eqTrans ((real_natural _).eqTrans e.eqSymm)
  · have e := unit_miss J u v miss
    exact (point_congr e).eqTrans ((point_sub _ _).eqTrans
      ((qsub_congr point_zero (real_fraction _ (pred_pos hj))).eqTrans e.eqSymm))

#print axioms unit_clear
#print axioms unit_real

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadClassMass
