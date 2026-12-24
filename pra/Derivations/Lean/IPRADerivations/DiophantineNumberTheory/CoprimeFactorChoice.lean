import IPRADerivations.Core.LogicTactics
import IPRADerivations.DiophantineNumberTheory.CoprimeFactor

/-! # Accepting a proposed coprime factor or returning one

Even when the dividend vanishes, the chosen index is positive and
bounded by the positive input index. In the rejected case no assertion
about divisibility or the quotient of the original dividend is needed. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.DiophantineNumberTheory.CoprimeFactor

open_ipra
variable {n : ℕ} {Γ : List (Fm PTm n)} {r a : PTm n}

def choose (r a : PTm n) := succ (pred r * indicator r a)

ipra_subst choose [subst_indicator]

theorem choose_good (g : Γ ⊢[PRAAx] good r a) :
    Γ ⊢[PRAAx] choose r a ≐ r :=
  (congrSucc ((congrMul (.eqRefl (pred r)) (indicator_of_good g)).eqTrans
    (Common.mul_one_right _))).eqTrans (Common.pos_of_one_le g.andE₁).eqSymm

theorem choose_of_one (a : PTm n) (h : Γ ⊢[PRAAx] r ≐ one) :
    Γ ⊢[PRAAx] choose r a ≐ one := by
  unfold choose
  have e : Γ ⊢[PRAAx] pred r ≐ zero := (congrPred h).eqTrans (pred_succ zero)
  exact congrSucc ((congrMul e (.eqRefl (indicator r a))).eqTrans (by ipra_ring))

theorem choose_cases (r a : PTm n) :
    Γ ⊢[PRAAx] (choose r a ≐ one) ⋎ ((choose r a ≐ r) ⋏ good r a) := by
  ipra_rcases indicator_cases r a as miss | hit
  · exact .orI₁ (congrSucc ((congrMul (.eqRefl (pred r)) miss).eqTrans (by ipra_ring)))
  have g := good_of_indicator hit
  exact .orI₂ (.andI (choose_good g) g)

theorem choose_bounds (a : PTm n) (hr : Γ ⊢[PRAAx] le one r) :
    Γ ⊢[PRAAx] le one (choose r a) ⋏ le (choose r a) r := by
  ipra_rcases choose_cases r a as unit | ok with [hr]
  · exact .andI (le_congr (.eqRefl _) unit.eqSymm (le_refl one))
      (le_congr unit.eqSymm (.eqRefl _) hr)
  exact .andI (le_congr (.eqRefl one) ok.andE₁.eqSymm hr)
    (le_congr ok.andE₁.eqSymm (.eqRefl _) (le_refl r))

#print axioms choose_good
#print axioms choose_of_one
#print axioms choose_cases
#print axioms choose_bounds

end LeanProofs.IPRA.DiophantineNumberTheory.CoprimeFactor
