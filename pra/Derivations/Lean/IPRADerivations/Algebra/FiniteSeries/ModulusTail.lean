import IPRADerivations.Algebra.FiniteSeries.UnitBinomial
import IPRADerivations.Algebra.FiniteSeries.ModularScale
import IPRADerivations.Algebra.FiniteSeries.Tail
import IPRADerivations.Algebra.FiniteSeries.VanishingSums
import IPRADerivations.Algebra.FiniteSeries.ZeroSeries

/-! # The nonconstant terms of a power by the modulus

At the first positive index the binomial coefficient is the modulus
itself. All remaining summands contain at least two copies of the
tail. This works also for a composite modulus. -/

set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def modulusTail (q F R S N A : PTm n) :=
  jetSum (offB unitBinomialBody) q F N q (pairT one (unitBinomialData q F R S N A q))
omit [Coefficients] in
ipra_subst modulusTail [subst_jetSum,subst_unitBinomialData]

theorem jet_modulus_expansion (q F R S N A : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    let U := jetUnit q F R S N
    Γ ⊢[PRAAx] jetPower q F R S N (jetAdd q F N U A) q ≐
      jetAdd q F N U (modulusTail q F R S N A) := by
  refine (jet_unit_binomial _ _ _ _ _ _ _ hq hF hR).eqTrans ?_
  refine Prf.eqTrans ?_ (jet_add_congr _ _ _ (unit_binomial_zero q F R S N A q hq hF hR) (.eqRefl _))
  refine jet_sum_head _ _ _ _ _ _ _ _ (le_trans Common.one_le_two hq) ?_
  ipra_enter [_hi]
  refine Prf.eqTrans ?_ (inst2_offB_pair _ _ _ _).eqSymm
  exact congrInst2 _ (by ipra_ring) (.eqRefl _)

variable [ModularCoefficients]

theorem modulus_tail_vanish (q F R S N A a : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hA : Γ ⊢[PRAAx] jetVanish q F N A a) :
    Γ ⊢[PRAAx] jetVanish q F N (modulusTail q F R S N A) (a*two) := by
  unfold modulusTail
  refine jet_vanish_sum _ _ _ _ _ _ _ ?_
  ipra_enter [_hi] with [hq,hA] using [subst_jetVanish,subst_unitBinomialData]
  ipra_scope i sh Δ shifting [a]
  ipra_rw [inst2_offB_pair] using [subst_jetVanish]
  ipra_cases (zero_or_succ i) as [z,s] with [hq,hA]
  · ipra_rw [z,add_zero,unit_binomial_one _ _ _ _ _ _ _ hq,jet_scale_modulus _ _ _ _ hq]
      using [subst_jetVanish,subst_inst2]
    exact jet_vanish_zero _ _ _ _
  · ipra_rw [unit_binomial_at] using [subst_jetVanish]
    refine jet_vanish_scale _ _ _ _ _ _ ?_
    refine jet_vanish_weaken _ _ _ _ _ _ (jet_vanish_power _ _ _ _ _ _ _ _ hA) ?_
    exact mul_le_mul_left a' (le_congr (succ_eq_add_one one).eqSymm (.eqRefl _)
      (add_le_add₂ (le_refl one) (Common.one_le_of_pos s)))

#print axioms jet_modulus_expansion
#print axioms modulus_tail_vanish

end LeanProofs.IPRA.Algebra.FiniteSeries
