import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaTranslatedThetaQuotient
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaGaussianRows
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaQuadraticPower
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaEvaluateQuadratic
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaUnivariateCurve
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaClearedCurve
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaKernelScalar
import IPRADerivations.Algebra.DividedPowers.OrdinaryFactor

/-! # The polynomial factor of the rescaled curve series

The stored curve omits the quadratic term. Its quotient has
a Gaussian correction of parameter e. Choose −e = 2u and
p u + z² h = j h. The two exponentials then combine into the
j-th power of the original quadratic exponential. -/

set_option autoImplicit false
set_option maxHeartbeats 2350000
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
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded sequence_eq_of_entries)
open DividedPowers.TableRing DividedPowers.OrdinaryRing

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem quadratic_balance (p k F R S d h z j e u : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (norm : Γ ⊢[PRAAx] coeffScale (pw p k) F one h ≐ h)
    (he : let q := pw p k
      Γ ⊢[PRAAx] coeffScale q F (pred q) e ≐ coeffScale q F two u)
    (balance : let q := pw p k
      Γ ⊢[PRAAx] coeffAdd q F (coeffScale q F p u)
        (coeffMul q F R S (coeffPower q F R S z two) h) ≐ coeffScale q F j h) :
    let q := pw p k
    let G := derivativeMap p k F (succ d) (gaussian q F R S (succ d) e)
    let Q := quadraticSeries p k F R S d h
    Γ ⊢[PRAAx] jetMul q F R S (succ d) G (jetRescale q F R S (succ d) z Q) ≐
      jetPower q F R S (succ d) Q j := by
  intro q G Q
  refine (jet_mul_congr _ _ _ _ _ (gaussian_quadratic _ _ _ _ _ _ _ _ hp hq hF hR he)
    (quadratic_rescale _ _ _ _ _ _ _ _ hq hF hR)).eqTrans ?_
  refine (quadratic_add _ _ _ _ _ _ _ _ hp hq hF hR).eqSymm.eqTrans ?_
  dsimp only at balance
  ipra_rw [balance] using [subst_quadraticSeries]
  exact quadratic_power _ _ _ _ _ _ _ _ hp hq hF hR norm

theorem curve_series_factor (p k F R S X d a h z j m P e u : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (hP : Γ ⊢[PRAAx] entry P zero ≐ coeffUnit (pw p k) F R S)
    (norm : Γ ⊢[PRAAx] coeffScale (pw p k) F one h ≐ h)
    (he : let q := pw p k
      Γ ⊢[PRAAx] coeffScale q F (pred q) e ≐ coeffScale q F two u)
    (balance : let q := pw p k
      Γ ⊢[PRAAx] coeffAdd q F (coeffScale q F p u)
        (coeffMul q F R S (coeffPower q F R S z two) h) ≐ coeffScale q F j h)
    (test :
      let q := pw p k
      let c : TableContext Γ := ⟨q, F, R, S, d, hq, hF, hR⟩
      curveThetaTest c a (coeffZero q F) z j m P (ofTable c (jetConst q F d e))) :
    let q := pw p k
    let Y := curveSeries p k F R S X d a h
    let x := jetRescale q F R S (succ d) X (translatedX p k F R S d a)
    Γ ⊢[PRAAx] jetRescale q F R S (succ d) z Y ≐
      jetMul q F R S (succ d) (jetPower q F R S (succ d) Y j)
        (evalJet q F R S (succ (succ m)) (succ d) x P) := by
  intro q Y x
  let c : TableContext Γ := ⟨q, F, R, S, succ d, hq, hF, hR⟩
  let H := clearedCurve p k F R S a (coeffZero q F) d
  let G := derivativeMap p k F (succ d) (gaussian q F R S (succ d) e)
  exact polynomial_factor_exact c z X j (succ (succ m)) (sequence readT (succ d) H)
    (quadraticSeries p k F R S d h) G (translatedX p k F R S d a) P
    (translated_theta_quotient p k F R S d a (coeffZero q F) z j m P e hp hq hF hR hP test)
    (of_jet_congr c (quadratic_balance p k F R S d h z j e u hp hq hF hR norm he balance))

#print axioms quadratic_balance
#print axioms curve_series_factor

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
