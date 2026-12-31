import IPRADerivations.Analysis.LinearAlgebra.Matrices.IntegerHankelConstantTrace
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalConstantTarget

/-! # The source test for a rational constant

For the constant q, its numerator multiplies every sample of the pure
power sum. The generator precision therefore pays for the mixed
trace once it covers the absolute numerator times the target precision. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGeneratorProjection

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs subst_zabs)
open GaussianRationalMetric (bounded subst_bounded)
open GaussianRationalReciprocal (bound_congr)
open IntegerHankelGenerator (constantWeights constant_trace)
open RationalArgmin (denominator_positive)
open RationalGaussianEmbedding (embed subst_embed)
open RationalIntegerNormalization (normalize subst_normalize)
open RationalSupMetric (numeratorOf subst_numeratorOf)
open TerminalGeneratorHankel (images close)
open TerminalGeneratorMixed (mixed subst_targets)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A q m E D H : PTm n}

theorem constant_weights (m q : PTm n) :
    Γ ⊢[PRAAx] constantWeights (constantTarget m q) m
      (embed (normalize (numeratorOf q) one)) := by
  unfold constantWeights
  ipra_enter [hj] using [subst_constantTarget,subst_embed,subst_normalize,subst_numeratorOf]
  exact constant_observation _ _ _ hj

theorem constant_mixed (he : Γ ⊢[PRAAx] le one E) (hd : Γ ⊢[PRAAx] lt two D)
    (cost : Γ ⊢[PRAAx] le (zabs (numeratorOf q)*D) E) (h : Γ ⊢[PRAAx] close A m E) :
    Γ ⊢[PRAAx] mixed A (constantTarget m q) m D := by
  unfold mixed
  ipra_enter [hi] with [he,hd,cost] using [subst_constantTarget,subst_zabs,subst_numeratorOf]
  have e := h.allOpen.wk.impE (lt_of_lt_of_le hi (le_add_right _ _))
  exact (constant_trace (constant_weights _ _) hi he hd cost e).andE₂

theorem constant_source (he : Γ ⊢[PRAAx] le one E) (hd : Γ ⊢[PRAAx] lt two D)
    (cost : Γ ⊢[PRAAx] le (zabs (numeratorOf q)*D) E) (h : Γ ⊢[PRAAx] close A m E)
    (cap : Γ ⊢[PRAAx] bounded (embed q) H one) :
    Γ ⊢[PRAAx] source A m D H (constantTarget m q) := by
  refine .andI (le_congr (.eqRefl _) (constant_denominator m q).eqSymm (denominator_positive q))
    (.andI ?_ (constant_mixed he hd cost h))
  unfold images
  ipra_enter [hi] with [cap] using [subst_targets,subst_constantTarget,subst_bounded,subst_embed]
  exact bound_congr (constant_target_at _ _ _ hi).eqSymm (.eqRefl _) (.eqRefl _) cap

#print axioms constant_weights
#print axioms constant_mixed
#print axioms constant_source

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGeneratorProjection
