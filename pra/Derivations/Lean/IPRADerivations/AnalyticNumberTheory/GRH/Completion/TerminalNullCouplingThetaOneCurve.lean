import IPRADerivations.Algebra.FiniteSeries.DoubleAt
import IPRADerivations.Algebra.FiniteSeries.Indeterminate
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaProjectedExponent

/-! The univariate residue equations through degree d.

Y is the given rescaled formal parameter and E the given projected
logarithm in the residue algebra. The conclusion reads E entirely in
terms of the indeterminate and L. No division by the prime is used. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Analysis
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem inert_one_curve (p F R S d Y L E : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw p F))
    (hY : Γ ⊢[PRAAx] jetVanish p F (succ d) Y one)
    (eqn : Γ ⊢[PRAAx] Y ≐ jetAdd p F (succ d) (indeterminateJet p F R S (succ d))
      (jetPower p F R S (succ d) Y (pw p two)))
    (factor : Γ ⊢[PRAAx] E ≐ jetAct p F R S (succ d) L (jetPower p F R S (succ d) Y (succ p))) :
    let N := succ d
    let z := indeterminateJet p F R S N
    Γ ⊢[PRAAx] E ≐ jetAct p F R S N L (gapRows p F R S N z p two (succ d)) := by
  intro N z
  refine inert_exponent _ _ _ _ _ _ _ _ _ _ _ hp hF hR (jet_monomial_vanish _ _ _ _ _) hY
    (univariate_cut d p hp.andE₁) ?_ factor
  exact eqn.eqTrans (jet_add_congr _ _ _
    (indeterminate_power p F R S N one hp.andE₁ hF hR).eqSymm (.eqRefl _))

theorem ramified_one_curve (p F R S d Y L E : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw p F))
    (hY : Γ ⊢[PRAAx] jetVanish p F (succ d) Y one)
    (eqn : Γ ⊢[PRAAx] Y ≐ jetAdd p F (succ d) (indeterminateJet p F R S (succ d))
      (jetPower p F R S (succ d) Y p))
    (odd : Γ ⊢[PRAAx] rem p two ≐ one)
    (factor : Γ ⊢[PRAAx] doubleAt p F (succ d) E
      (jetAct p F R S (succ d) L (jetMul p F R S (succ d) Y Y)) two)
    (norm : Γ ⊢[PRAAx] jetAdd p F (succ d) (jetZero p F (succ d)) E ≐ E) :
    let N := succ d
    let z := indeterminateJet p F R S N
    Γ ⊢[PRAAx] E ≐ jetAct p F R S N L (ramifiedSeries p F R S N z p d) := by
  intro N z
  have pos := le_trans Common.one_le_two hp.andE₁
  have ord := jet_vanish_act p F R S N L _ _ (jet_vanish_mul p F R S N Y Y one one hY hY)
  have twoEq : Γ ⊢[PRAAx] one+one ≐ two := by ipra_ring
  ipra_rw [twoEq] at ord using [subst_jetVanish]
  refine ramified_exponent _ _ _ _ _ _ _ _ _ _ _ hp hF hR (jet_monomial_vanish _ _ _ _ _) hY
    (univariate_cut d p hp.andE₁) ?_ (jet_linear_square_bound _ _ _ _ _ _ pos) odd ?_ norm
  · exact eqn.eqTrans (jet_add_congr _ _ _
      (indeterminate_power p F R S N one hp.andE₁ hF hR).eqSymm (.eqRefl _))
  · have three : Γ ⊢[PRAAx] one+one+one ≐ succ two := by ipra_ring
    ipra_rw [three] using [subst_doubleBelow]
    exact double_at_leading _ _ _ _ _ _ factor ord

#print axioms inert_one_curve
#print axioms ramified_one_curve

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
