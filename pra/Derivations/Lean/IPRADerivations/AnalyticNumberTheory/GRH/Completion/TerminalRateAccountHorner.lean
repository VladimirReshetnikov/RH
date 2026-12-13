import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSamplePool
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGeneratorMultiplier

/-! Retain the denominator of the Horner bound on every labelled conjugate, including at wrapped library indices. -/

set_option autoImplicit false
set_option maxHeartbeats 840000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateAccount

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalVariableHornerBudget (size_prefix denominator denominator_positive subst_denominator)
open RationalPolynomialGaussianEmbedding (coefficients coefficients_length subst_coefficients)
open TerminalGeneratorHankel (images)
open TerminalGeneratorMixed (targets)
open TerminalGeneratorMultiplier (caps subst_caps)
open TerminalLatticeSource (radius observed observed_data)
open TerminalLatticeCyclic (scale scale_positive)
open TerminalLatticeSample (height subst_height samples subst_samples unscaled pool pool_at get)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def divisor (H m : PTm n) := denominator (coefficients H m)
ipra_subst divisor

theorem fraction_at (F H m u i : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (rank : Γ ⊢[PRAAx] TerminalEulerRank.test F m)
    (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] bounded (entry (targets (samples F H m u) m) i) (height F H m) (divisor H m) := by
  have x := (observed_data F m u hm rank).andE₂.andE₁
  ipra_specialize x at i as z with [hi] using [images]
  have a := unscaled (observed F m u) H m (scale F H m) i (scale_positive F H m) hi
  have b := size_prefix (coefficients H m) (radius F m) (entry (observed F m u) i)
    (length (coefficients H m)) z (le_refl _)
  refine bound_congr a.eqSymm ?_ (.eqRefl _) b
  unfold height
  ipra_rw [coefficients_length H m]

theorem sample_caps (F H m u : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (rank : Γ ⊢[PRAAx] TerminalEulerRank.test F m) :
    Γ ⊢[PRAAx] caps (samples F H m u) m (height F H m) (divisor H m) := by
  unfold caps
  ipra_enter [hi] with [hm,rank] using [subst_height,subst_divisor,subst_samples,TerminalEulerRank.subst_test]
  exact fraction_at _ _ _ _ _ hm rank hi

def address (L i : PTm n) := entry L (rem i (succ (length L)))

theorem library_caps (F m L u i : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (rank : Γ ⊢[PRAAx] TerminalEulerRank.test F m) :
    let H := address L i
    Γ ⊢[PRAAx] caps (get (pool F m L u) i) m (height F H m) (divisor H m) := by
  intro H
  ipra_rw [pool_at F m L u i]
  exact sample_caps F H m u hm rank

#print axioms fraction_at
#print axioms sample_caps
#print axioms library_caps

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateAccount
