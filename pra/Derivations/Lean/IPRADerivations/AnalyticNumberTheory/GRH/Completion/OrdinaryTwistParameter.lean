import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.QuadraticParameter
import IPRADerivations.Core.SubstCommand

/-! # The quadratic coefficient for the selected ordinary twist -/

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryTwistParameter

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)} {d : PTm n}

def coefficient (d : PTm n) := num 4620 * quo d (num 18480) + num 2310

ipra_subst coefficient [quo,subst_ap2,PTm.subst_num]

theorem coefficient_spec (res : Γ ⊢[PRAAx] rem d (num 18480) ≐ num 9239) :
    Γ ⊢[PRAAx] d+one ≐ two*two*coefficient d ⋏ le one (coefficient d) ⋏
      le (coefficient d) d ⋏ lt (num 11) d := by
  have h := QuadraticParameter.progression (u := num 4620) (v := num 2310)
    res (by ipra_ring) (by ipra_ring)
  have low : Γ ⊢[PRAAx] lt (num 11) (num 9239) := by ipra_le 9227
  exact ipra_and [h.andE₁,h.andE₂.andE₁,h.andE₂.andE₂.andE₁,lt_of_lt_of_le low h.andE₂.andE₂.andE₂]

#print axioms coefficient_spec

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryTwistParameter
