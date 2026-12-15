import IPRADerivations.Algebra.FiniteSeries.OrderPower
import IPRADerivations.Algebra.FiniteSeries.TableSums
import IPRADerivations.Algebra.FiniteSeries.VanishingSums

/-! # An action on a power beyond the truncation is independent of the scalar -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.SequenceComposition (sequence_congr_bounded)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem jet_act_vanishing (q F R S N X A : PTm n)
    (low : Γ ⊢[PRAAx] jetVanish q F N A N) :
    Γ ⊢[PRAAx] jetAct q F R S N X A ≐ jetZero q F N := by
  apply sequence_congr_bounded jetActBody (var 1)
  ipra_enter [hi] with [low] using [subst_jetActData,subst_coeffZero,subst_jetVanish]
  refine (jet_act_body _ _ _ _ _ _ _).eqTrans ?_
  exact (mul_pair_congr _ _ _ _ (.eqRefl _) (jet_vanish_at _ _ _ _ _ _ low hi hi)).eqTrans
    (empty_product _ _ _ _ _)

theorem jet_act_power_truncated (q F R S N X Y A m : PTm n)
    (low : Γ ⊢[PRAAx] jetVanish q F N A one) (cut : Γ ⊢[PRAAx] le N m) :
    let T := jetPower q F R S N A m
    Γ ⊢[PRAAx] jetAct q F R S N X T ≐ jetAct q F R S N Y T := by
  have vanish := jet_vanish_power q F R S N A one m low
  have high := jet_vanish_weaken _ _ _ _ _ _ vanish (le_congr (.eqRefl _) (one_mul m).eqSymm cut)
  exact (jet_act_vanishing _ _ _ _ _ _ _ high).eqTrans (jet_act_vanishing _ _ _ _ _ _ _ high).eqSymm

#print axioms jet_act_vanishing
#print axioms jet_act_power_truncated

end LeanProofs.IPRA.Algebra.FiniteSeries
