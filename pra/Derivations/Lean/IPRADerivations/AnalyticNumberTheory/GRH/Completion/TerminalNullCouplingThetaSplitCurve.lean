import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaCurveSubstitution
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaClearedInverse

/-! # Separate the possibly nonintegral quadratic coefficient

Use the curve recurrence with b = 0. For an argument Z the extra
factor is the cleared exponential of h Z²/p, with the unit as base.
The intended parameter is h = −p b/2. Its source and the identification
of this product with the original theta factor are separate obligations. -/

set_option autoImplicit false
set_option maxHeartbeats 1950000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra
open Primes (prime)
open Fermat (subst_prime)
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Algebra.DividedPowers

variable {n : ℕ} {Γ : List (Fm PTm n)}

def quadraticTerm (q F R S N h Z : PTm n) :=
  jetAct q F R S N h (jetPower q F R S N Z two)
ipra_subst quadraticTerm [subst_jetAct,subst_jetPower]

def splitCurve (p k F R S d L a h Z : PTm n) :=
  let q := pw p k
  let N := wordLength d L
  let T := thetaTaylor p k F R S d L a (coeffZero q F) Z
  let Q := quadraticTerm q F R S N h Z
  jetMul q F R S N T (clearedExp p k F R S (coeffUnit q F R S) d L Q (quo d two))
ipra_subst splitCurve [subst_jetMul,subst_thetaTaylor,subst_quadraticTerm,subst_clearedExp,
  subst_wordLength,subst_coeffZero,subst_coeffUnit,pw,quo]

theorem quadratic_support (q F R S d L h Z : PTm n)
    (supp : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) q F (wordLength d L) Z) :
    let N := wordLength d L
    Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) q F N (quadraticTerm q F R S N h Z) :=
  jet_support_act _ _ _ _ _ _ _ _ _
    (jet_support_power _ _ _ _ _ _ _ _ _ (word_mask_zero _ _) (word_support_closed _ _) supp)

theorem split_curve_support (p k F R S d L a h Z : PTm n)
    (supp : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) (pw p k) F (wordLength d L) Z) :
    Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) (pw p k) F (wordLength d L)
      (splitCurve p k F R S d L a h Z) := by
  refine jet_support_mul _ _ _ _ _ _ _ _ _ (word_support_closed _ _) ?_ ?_
  · exact taylor_at_support _ _ _ _ _ _ _ _ _ _ _ (word_mask_zero _ _) (word_support_closed _ _) supp
  · exact cleared_exp_support _ _ _ _ _ _ _ _ _ _ (quadratic_support _ _ _ _ _ _ _ _ supp)

theorem split_curve_unit (p k F R S d L a h Z : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (supp : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) (pw p k) F (wordLength d L) Z)
    (low : Γ ⊢[PRAAx] jetVanish (pw p k) F (wordLength d L) Z (FiniteSeries.wordBlock d L)) :
    let q := pw p k
    let N := wordLength d L
    let Y := splitCurve p k F R S d L a h Z
    Γ ⊢[PRAAx] jetMul q F R S N Y (jetUnit q F R S N) ≐ Y := by
  refine (jet_mul_assoc _ _ _ _ _ _ _ _ hq hF hR).eqTrans (jet_mul_congr _ _ _ _ _ (.eqRefl _) ?_)
  exact cleared_exp_unit _ _ _ _ _ _ _ _ _ hp hq hF hR (quadratic_support _ _ _ _ _ _ _ _ supp)
    (jet_vanish_act _ _ _ _ _ _ _ _ (jet_vanish_power _ _ _ _ _ _ _ _ low))

#print axioms quadratic_support
#print axioms split_curve_support
#print axioms split_curve_unit

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
