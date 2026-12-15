import IPRADerivations.Algebra.FiniteSeries.MapFrobenius
import IPRADerivations.Algebra.FiniteSeries.FrobeniusProducts
import IPRADerivations.Algebra.FiniteSeries.FrobeniusProjection
import IPRADerivations.Algebra.FiniteSeries.OrderPower

/-! # The (p+1)-st power of a series with Frobenius step two

Map the two coefficients separately and read the order and
the expansion into odd gaps. -/

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open Primes (prime)
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def inertSeries (p F R S d C X : PTm n) :=
  let Y := linearFrobeniusSeries p F R S d X two
  jetAct p F R S (succ d) C (jetPower p F R S (succ d) Y (succ p))
omit [Coefficients] in
ipra_subst inertSeries [subst_linearFrobeniusSeries,subst_jetAct,subst_jetPower]

theorem map_inert_series (f : PTm 2) (p D R S F r t x d C X : PTm n)
    (hom : Γ ⊢[PRAAx] coeffHom f p D R S p F r t x) :
    Γ ⊢[PRAAx] jetMap f (succ d) x (inertSeries p D R S d C X) ≐
      inertSeries p F r t d (inst2 f C x) (inst2 f X x) := by
  unfold inertSeries
  refine (jet_map_act f _ _ _ _ _ _ _ _ _ _ _ _ hom).eqTrans ?_
  refine jet_act_congr _ _ _ _ _ (.eqRefl _) ?_
  refine (jet_map_power f _ _ _ _ _ _ _ _ _ _ _ _ hom).eqTrans ?_
  exact jet_power_congr _ _ _ _ _ (map_linear_frobenius f _ _ _ _ _ _ _ _ _ _ _ hom) (.eqRefl _)

variable [ModularCoefficients]

theorem inert_series_vanish (p F R S d C X : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw p F)) :
    Γ ⊢[PRAAx] jetVanish p F (succ d) (inertSeries p F R S d C X) (succ p) := by
  have low := (linear_frobenius_series p F R S d X two hp hF hR Common.one_le_two).andE₁
  have order := jet_vanish_power p F R S (succ d) _ one (succ p) low
  ipra_rw [one_mul] at order using [subst_jetVanish]
  exact jet_vanish_act _ _ _ _ _ _ _ _ order

theorem inert_exponent (p F R S N A Y L E T a : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw p F))
    (hA : Γ ⊢[PRAAx] jetVanish p F N A a) (hY : Γ ⊢[PRAAx] jetVanish p F N Y a)
    (endAt : Γ ⊢[PRAAx] le N (a*pw p T))
    (eqn : Γ ⊢[PRAAx] Y ≐ jetAdd p F N (jetPower p F R S N A one) (jetPower p F R S N Y (pw p two)))
    (factor : Γ ⊢[PRAAx] E ≐ jetAct p F R S N L (jetPower p F R S N Y (succ p))) :
    Γ ⊢[PRAAx] E ≐ jetAct p F R S N L (gapRows p F R S N A p two T) :=
  factor.eqTrans (jet_act_congr _ _ _ _ _ (.eqRefl _)
    (frobenius_odd_gaps _ _ _ _ _ _ _ _ _ hp hF hR hA hY endAt eqn))

#print axioms map_inert_series
#print axioms inert_series_vanish
#print axioms inert_exponent

end LeanProofs.IPRA.Algebra.FiniteSeries
