import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaCurveSeriesFactor
import IPRADerivations.Algebra.DividedPowers.OrdinaryThetaPair
import IPRADerivations.Algebra.DividedPowers.OrdinaryQuadratic

/-! # Theta addition for the literal curve series

A quadratic exponential satisfies the multiplicative form of
the parallelogram identity. Thus the correction used to handle
the prime denominator preserves the theta addition formula. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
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

theorem quadratic_pair (p k F R S d h r s : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F)) :
    let q := pw p k
    let c : TableContext Γ := ⟨q, F, R, S, succ d, hq, hF, hR⟩
    let plus := coeffAdd q F r s
    let minus := coeffAdd q F r (coeffScale q F (pred q) s)
    let g z := ofJet c (jetRescale q F R S (succ d) z (quadraticSeries p k F R S d h))
    g plus * g minus = g r ^ 2 * g s ^ 2 := by
  intro q c plus minus g
  let L z := coeffMul q F R S (coeffPower q F R S z two) h
  let f t := ofJet c (quadraticSeries p k F R S d t)
  have act (z) : g z = f (L z) :=
    of_jet_congr c (quadratic_rescale p k F R S d z h hq hF hR)
  have add (u v) : f u * f v = f (coeffAdd q F u v) :=
    of_jet_congr c (quadratic_add p k F R S d u v hp hq hF hR).eqSymm
  rw [act, act, act, act, sq, sq, add, add, add, add]
  apply of_jet_congr
  ipra_rw [quadratic_parallelogram q F R S h r s hq hF hR] using [subst_quadraticSeries]

theorem curve_series_addition (p k F R S X d a h r s : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F)) :
    let q := pw p k
    let c : TableContext Γ := ⟨q, F, R, S, succ d, hq, hF, hR⟩
    ThetaPair c (jetRescale q F R S (succ d) X (translatedX p k F R S d a))
      (curveSeries p k F R S X d a h) r s := by
  intro q c
  let T := sequence readT (succ d) (clearedCurve p k F R S a (coeffZero q F) d)
  refine theta_pair_rescale c _ _ r s X ?_
  exact theta_pair_correct c _ T _ r s
    (translated_theta_addition p k F R S d a (coeffZero q F) r s hp hq hF hR)
    (quadratic_pair p k F R S d h r s hp hq hF hR)

#print axioms quadratic_pair
#print axioms curve_series_addition

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
