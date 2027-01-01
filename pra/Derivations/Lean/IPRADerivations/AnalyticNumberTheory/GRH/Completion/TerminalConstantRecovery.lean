import IPRADerivations.Analysis.LinearAlgebra.Matrices.IntegerHankelConstantRecovery
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalConstantSource
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSourceAgreement

/-! # Exact recovery of a constant packet on a root grid

The numerator bound used for mixed traces fixes the entire right hand
side of the Hankel system. Use the companion traces to compute the
coefficient code without choosing a grid. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 38000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGeneratorProjection

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs subst_zabs)
open GaussianRationalMetric (distanceBounded subst_distanceBounded)
open GaussianRationalMomentSamples (total subst_total)
open IntegerHankel (trace subst_trace at_target)
open IntegerHankelGenerator (element pure powers traces subst_pure subst_powers subst_traces constant_trace)
open IntegerHankelRecovery (constantCode polynomial scaled scaled_integer scaled_at same_constant subst_recover)
open RationalGaussianEmbedding (embed subst_embed)
open RationalSupMetric (numeratorOf denominatorOf subst_numeratorOf subst_denominatorOf)
open TerminalGeneratorHankel (close subst_close)
open TerminalLatticeCyclic (moments exact_moments same_readings)
open TerminalLatticeSource (integers observed observed_model)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A q m E D : PTm n}

private theorem pure_bound (h : Γ ⊢[PRAAx] close A m E) {i : PTm n} (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] distanceBounded (total (pure A m) m i) (embed (trace (powers A m) i)) one E := by
  have hi' := lt_of_lt_of_le hi (le_add_right m m)
  ipra_elim h at i with [hi'] using
    [close,subst_distanceBounded,subst_total,subst_pure,subst_embed,subst_trace,subst_powers]

theorem constant_recovery (he : Γ ⊢[PRAAx] le one E) (hd : Γ ⊢[PRAAx] lt two D)
    (cost : Γ ⊢[PRAAx] le (zabs (numeratorOf q)*D) E) (h : Γ ⊢[PRAAx] close A m E) :
    Γ ⊢[PRAAx] element A m (constantTarget m q) ≐ constantCode (powers A m) m q := by
  unfold element polynomial constantCode
  ipra_rw [constant_denominator m q] using [subst_recover,IntegerHankel.subst_target]
  have eq : Γ ⊢[PRAAx] IntegerHankel.target (traces A (constantTarget m q) m) (denominatorOf q) m ≐
      scaled (powers A m) m q := by
    ipra_table_ext [hi,hj] with [he,hd,cost,h] using
      [subst_zabs,subst_numeratorOf,subst_close,subst_traces,subst_constantTarget,subst_denominatorOf,subst_powers]
    have exactTrace := (constant_trace (constant_weights _ _) hi he hd cost (pure_bound h hi)).andE₁
    exact (at_target _ _ _ _ _ hi hj).eqTrans ((scaled_integer exactTrace).eqTrans
      (scaled_at _ _ _ _ _ hi hj).eqSymm)
  ipra_rw [eq] using [subst_recover]

theorem observed_constant (F u : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (int : Γ ⊢[PRAAx] integers F m) (rank : Γ ⊢[PRAAx] TerminalEulerRank.test F m)
    (he : Γ ⊢[PRAAx] le one E) (hd : Γ ⊢[PRAAx] lt two D)
    (cost : Γ ⊢[PRAAx] le (zabs (numeratorOf q)*D) E) (h : Γ ⊢[PRAAx] close (observed F m u) m E) :
    Γ ⊢[PRAAx] element (observed F m u) m (constantTarget m q) ≐ constantCode (moments F m) m q :=
  (constant_recovery he hd cost h).eqTrans (same_constant q
    (same_readings _ _ _ _ _ (observed_model F m u hm int rank).andE₂ (exact_moments F m int)))

#print axioms pure_bound
#print axioms constant_recovery
#print axioms observed_constant

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGeneratorProjection
