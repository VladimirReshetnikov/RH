import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaQuadraticSlope
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaClearedCurve
import IPRADerivations.Algebra.FiniteSeries.LogPower

/-! # The Euler multiplier of the split curve

With Z homogeneous of degree one the two factors contribute
−p Z V(Z) and 2p h Z². Both are computed from the cleared input. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra
open Primes (prime)
open Fermat (subst_prime)
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded sequence_eq_of_entries)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def splitSlope (p k F R S d L a h Z : PTm n) :=
  let q := pw p k
  let N := wordLength d L
  jetAdd q F N (taylorSlope p k F R S d L a (coeffZero q F) Z)
    (jetScale q F N (p * two) (quadraticTerm q F R S N h Z))
ipra_subst splitSlope [pw,subst_wordLength,subst_jetAdd,subst_taylorSlope,subst_coeffZero,
  subst_jetScale,subst_quadraticTerm]

theorem split_slope_support (p k F R S d L a h Z : PTm n)
    (supp : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) (pw p k) F (wordLength d L) Z) :
    Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) (pw p k) F (wordLength d L)
      (splitSlope p k F R S d L a h Z) :=
  jet_support_add _ _ _ _ _ _ _ (taylor_slope_support _ _ _ _ _ _ _ _ _ _ supp)
    (jet_support_scale _ _ _ _ _ _ _ (quadratic_support _ _ _ _ _ _ _ _ supp))

theorem split_slope_unit (p k F R S d L a h Z : PTm n)
    (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F)) :
    let q := pw p k
    let N := wordLength d L
    let U := splitSlope p k F R S d L a h Z
    Γ ⊢[PRAAx] jetMul q F R S N U (jetUnit q F R S N) ≐ U := by
  have pos := le_trans Common.one_le_two hq
  exact jet_add_unit _ _ _ _ _ _ _ pos (jet_product_unit_right _ _ _ _ _ _ _ hq hF hR)
    (jet_scale_unit _ _ _ _ _ _ _ pos (jet_action_unit_right _ _ _ _ _ _ _ hq hF hR))

theorem log_euler_split (p k F R S d L a h Z : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (supp : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) (pw p k) F (wordLength d L) Z)
    (linear : Γ ⊢[PRAAx] wordLinear (pw p k) F d L Z)
    (hom : Γ ⊢[PRAAx] wordHomogeneous (pw p k) F d L one Z)
    (low : Γ ⊢[PRAAx] jetVanish (pw p k) F (wordLength d L) Z (FiniteSeries.wordBlock d L)) :
    Γ ⊢[PRAAx] logEuler (pw p k) F R S d L (splitCurve p k F R S d L a h Z)
      (splitSlope p k F R S d L a h Z) := by
  let q := pw p k
  let N := wordLength d L
  have quad := quadratic_support q F R S d L h Z supp
  have ord := jet_vanish_act q F R S N h _ _ (jet_vanish_power q F R S N Z _ two low)
  have exp := log_euler_cleared_exp p k F R S (coeffUnit q F R S) d L _ hp hq hF hR quad ord
  refine log_euler_mul _ _ _ _ _ _ _ _ _ _ hq hF hR ?_
    (cleared_exp_support _ _ _ _ _ _ _ _ _ _ quad)
    (log_euler_theta_taylor _ _ _ _ _ _ _ _ _ _ hp hq hF hR (scalar_zero_vec _ _ _) supp linear low) ?_
  · exact taylor_at_support _ _ _ _ _ _ _ _ _ _ _ (word_mask_zero _ _) (word_support_closed _ _) supp
  exact exp.eqTrans (jet_mul_congr _ _ _ _ _ (.eqRefl _)
    (quadratic_derivative _ _ _ _ _ _ _ _ _ hp hq hF hR supp linear hom))

#print axioms split_slope_support
#print axioms split_slope_unit
#print axioms log_euler_split

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
