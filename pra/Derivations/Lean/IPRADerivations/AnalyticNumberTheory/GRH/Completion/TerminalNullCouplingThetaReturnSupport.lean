import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaFullRows
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaCurveProgram
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaPairResolution
import IPRADerivations.Algebra.FiniteSeries.AdditiveSupport

/-! # Support of the observed sum of lifted corrections

A zero of the coefficient program at orders zero and one removes
the two low blocks before applying any linear observation. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open Coefficients
open LeanProofs.IPRA.Algebra
open Primes (prime)
open HeckeColengthResidueSums (scalarVector subst_scalarVector)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem correction_chain (u f : PTm 2) (q D R S F P T v x : PTm n)
    (low : Γ ⊢[PRAAx] correctionOrder u q D v)
    (hom : Γ ⊢[PRAAx] coeffHom f q D R S q F P T x) :
    Γ ⊢[PRAAx] correctionOrder (coeffChain u f) q F (pairT v x) := by
  unfold correctionOrder
  ipra_enter [hi] with [hom,low] using [subst_coeffHom,subst_inst2,subst_coeffZero,subst_correctionOrder]
  ipra_specialize low at (var 0) as hz with [hi] using [correctionOrder,subst_inst2,subst_coeffZero]
  refine (coeff_chain_at u f _ _ _).eqTrans ?_
  exact (congrInst2 f hz (.eqRefl _)).eqTrans hom.andE₁

def observedSum (g u : PTm 2) (q F P T d L M H W y v : PTm n) :=
  let N := wordLength d L
  jetMap g N y (weightedSum (liftedBody u) q F N H W (liftedData q F P T d L M v))
ipra_subst observedSum [subst_jetMap,subst_weightedSum,subst_liftedData,subst_wordLength]

theorem return_support (g u : PTm 2) (q F D P T d L M H W y v : PTm n)
    (hq : Γ ⊢[PRAAx] le one q)
    (lin : Γ ⊢[PRAAx] additiveReduction g q F q D y)
    (low : Γ ⊢[PRAAx] correctionOrder u q F v) :
    let N := wordLength d L
    let A := observedSum g u q F P T d L M H W y v
    Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) q D N A ⋏
      jetVanish q D N A (FiniteSeries.wordBlock d L * two) ⋏
      (jetAdd q D N (jetZero q D N) A ≐ A) := by
  dsimp only [observedSum]
  refine .andI (additive_map_support _ _ _ _ _ _ _ _ _ _ lin ?_)
    (.andI (additive_map_vanish _ _ _ _ _ _ _ _ _ lin ?_)
      (additive_map_normalized _ _ _ _ _ _ _ _ lin (weighted_sum_normalized _ _ _ _ _ _ _ hq)))
  · refine weighted_sum_support _ _ _ _ _ _ _ _ _ ?_
    ipra_enter [hi] with [low] using [subst_wordLength,subst_liftedData,subst_correctionOrder]
    ipra_rw [lifted_body_at] using [subst_jetSupport]
    exact (matrix_correction_order _ _ _ _ _ _ _ _ _ _ low).andE₁
  · refine weighted_sum_vanish _ _ _ _ _ _ _ _ ?_
    ipra_enter [hi] with [low] using [subst_wordLength,subst_liftedData,subst_correctionOrder,
      FiniteSeries.subst_wordBlock]
    ipra_rw [lifted_body_at] using [subst_jetVanish]
    exact (matrix_correction_order _ _ _ _ _ _ _ _ _ _ low).andE₂

#print axioms correction_chain
#print axioms return_support

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
