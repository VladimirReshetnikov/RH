import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPrimeSelector
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullFeeSplit

/-! # Prime selector bounds with the actual gap lists

Only positive exponents enter the gain and its adjustments.
The ramified fee includes a column at exponent zero. The
exclusion of opposite selected sites pays for this column at
the off-place weight. -/

set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 8500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Analysis.GradedExponential (selectorCeiling)
open LeanProofs.IPRA.Foundations.SignedFloor (zceil)
open LeanProofs.IPRA.Algebra.FiniteSeries (positiveGaps fullGaps positive_gaps_bounded)
open TerminalNullChoice (odd_gain_columns unit_gain_columns)
open TerminalNullChoice.Stage (level baseShift columnOffset boxOffset)
open TerminalGainSelectedCount (members)
open PrimeRemainderPlaceWeights (zeroAllowance)
open ExponentialScales (inertDegree ramifiedDegree)
open Primes (prime)
open Totient (phi)

variable {k : ℕ} {Γ : List (Fm PTm k)}

theorem inert_stage_selector (d p q D places x N b m h j g M r degree cost w : PTm k)
    (hp : Γ ⊢[PRAAx] prime p) (nd : Γ ⊢[PRAAx] neg (dvd p D))
    (ne : Γ ⊢[PRAAx] neg (p ≐ d)) (inert : Γ ⊢[PRAAx] inst2 quadM p d ≐ one)
    (hD : Γ ⊢[PRAAx] le one D) (hx : Γ ⊢[PRAAx] le one x) (hN : Γ ⊢[PRAAx] le x N)
    (hb : Γ ⊢[PRAAx] le one b) (div : Γ ⊢[PRAAx] dvd (D*N) b)
    (hm : Γ ⊢[PRAAx] lt one m) (hh : Γ ⊢[PRAAx] le one h)
    (room : Γ ⊢[PRAAx] le (baseShift m h) (succ two*g))
    (far : Γ ⊢[PRAAx] le N (pw p r))
    (mass : Γ ⊢[PRAAx] le (stageDegree D q places x N b m h j g) degree) :
    let I := inertDegree p
    let E := positiveGaps two r
    let K := stageCounts D q places x N b m h j g
    let fees := stageFees p (two*r) M K D (level m h j) E r
    let A := stageAllowance d p q D places x N b m h j g M E r I I (p+one) zero
    Γ ⊢[PRAAx] zle (zceil A (two*fact N*I) - ZT.ofNat (w+cost))
      (selectorCeiling p (two*r) I I (p+one) degree cost w fees) := by
  intro I E K fees A
  exact stage_selector d p (two*r) q D places x N b m h j g M E r I I (p+one) zero degree cost w fees
    hp (ExponentialScales.inert p hp) hD hx hN hb div (gcd_prime hp nd) hm hh room
    (positive_gaps_bounded one r (two*r) (le_add_right _ _)) (inert_rates d p r ne inert)
    (odd_gain_columns d p q D places x N b m r one hp.andE₁ hD hx hN hb div far ne)
    (inert_factor p r (le_trans Common.one_le_two hp.andE₁)) mass (le_add_left _ _)

theorem ramified_stage_selector (d p q D places x N b m h j g M r degree cost w : PTm k)
    (hp : Γ ⊢[PRAAx] prime p) (nd : Γ ⊢[PRAAx] neg (dvd p D))
    (ram : Γ ⊢[PRAAx] p ≐ d) (hq : Γ ⊢[PRAAx] le (num 3) q)
    (hd : Γ ⊢[PRAAx] dvd q D) (rows : Γ ⊢[PRAAx] members q D places)
    (hD : Γ ⊢[PRAAx] le one D) (hx : Γ ⊢[PRAAx] le one x) (hN : Γ ⊢[PRAAx] le x N)
    (hb : Γ ⊢[PRAAx] le one b) (div : Γ ⊢[PRAAx] dvd (D*N) b)
    (hm : Γ ⊢[PRAAx] lt one m) (hh : Γ ⊢[PRAAx] le one h)
    (room : Γ ⊢[PRAAx] le (baseShift m h) (succ two*g))
    (far : Γ ⊢[PRAAx] le N (pw p r))
    (mass : Γ ⊢[PRAAx] le (stageDegree D q places x N b m h j g) degree) :
    let I := monus p one
    let den := ramifiedDegree p
    let E := positiveGaps one r
    let K := stageCounts D q places x N b m h j g
    let fees := stageFees p r M K D (level m h j) (fullGaps r) (succ r)
    let Z := phi D*zeroAllowance x N b m (columnOffset m h j g) (boxOffset m h j g)
    let A := stageAllowance d p q D places x N b m h j g M E r den I two Z
    Γ ⊢[PRAAx] zle (zceil A (two*fact N*den) - ZT.ofNat (w+cost))
      (selectorCeiling p r den I two degree cost w fees) := by
  intro I den E K fees Z A
  have limited : Γ ⊢[PRAAx] boundedEdges E r r :=
    positive_gaps_bounded zero r r (le_congr (one_mul r).eqSymm (add_zero r).eqSymm (le_refl r))
  have paid := full_zero_le p M j b r hm hh room hq hD hd hx hN rows
  refine stage_selector d p r q D places x N b m h j g M E r den I two Z degree cost w fees
    hp (ExponentialScales.ramified p hp) hD hx hN hb div (gcd_prime hp nd) hm hh room
    limited (ramified_rates d p r ram)
    (unit_gain_columns d p q D places x N b m r one hp.andE₁ hD hx hN hb div far)
    (ramified_factor p r (le_trans Common.one_le_two hp.andE₁)) mass ?_
  exact le_congr (full_fees p r M K D (level m h j) r).eqSymm (.eqRefl _)
    (add_le_add_right _ (mul_le_mul_left (pw p r) paid))

#print axioms inert_stage_selector
#print axioms ramified_stage_selector

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
