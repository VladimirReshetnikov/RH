import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiOrigin
import IPRADerivations.Core.OrderTactics

/-! An integral bound for the leading Gaussian time and dyadic lower
times for every later normalizing row. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiOriginSchedule

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit)
open TerminalVacuumJacobiOrigin (odd time timeDenominator)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk _ t)

def ceiling (c d : PTm n) := succ (quo c (timeDenominator d))
def lateIndex (c d k : PTm n) := two*ceiling c d+(num 4*k+two)
def lowerDenominator (c d : PTm n) := pw (num 3) (ceiling c d)

ipra_subst ceiling [quo]
ipra_subst lateIndex
ipra_subst lowerDenominator [pw]

theorem denominator_positive (d : PTm n) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] le one (timeDenominator d) :=
  Common.one_le_mul _ _ (by ipra_le!) hd

/-- The leading squared time is at most the ceiling of c/(4d). -/
theorem head_time (c d : PTm n) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] le (time c zero) (ceiling c d*timeDenominator d) := by
  let D := timeDenominator d
  let h := Common.pos_of_one_le' D (denominator_positive d hd)
  have div := div_mod_at (x := c) h
  have next := add_le_add_left (D*quo c D) (le_of_lt div.andE₂)
  exact le_congr ((div.andE₁.eqSymm).eqTrans (by unfold time odd; ipra_ring))
    (by unfold ceiling; ipra_ring) next

private theorem ceiling_cost (c d : PTm n) (hd : Γ ⊢[PRAAx] le one d)
    (scale : Γ ⊢[PRAAx] le (two*d) c) : Γ ⊢[PRAAx] le (two*d*ceiling c d) c := by
  let D := timeDenominator d
  let j := quo c D
  have div := (div_mod_at (x := c) (Common.pos_of_one_le' D (denominator_positive d hd))).andE₁
  refine .orE (zero_or_succ j) ?_ ?_
  · have h : (j ≐ zero) :: Γ ⊢[PRAAx] two*d*ceiling c d ≐ two*d :=
      (congrMul (.eqRefl _) (congrSucc Prf.hyp0)).eqTrans (Common.mul_one_right _)
    exact le_congr h.eqSymm (.eqRefl _) scale.wk
  · have hj : (j ≐ succ (pred j)) :: Γ ⊢[PRAAx] le one j :=
      Common.one_le_of_pos Prf.hyp0
    have h : (j ≐ succ (pred j)) :: Γ ⊢[PRAAx] le (two*d*ceiling c d) (D*j) := by
      unfold ceiling
      change _ ⊢[PRAAx] le (two*d*succ j) (D*j)
      unfold D timeDenominator
      ipra_le 2*𝔞 d*sl hj
    exact le_trans h (le_of_eq_add div.wk)

/-- Row k+1 is at a time at least `2*T+4*k+2`, where T is the
ceiling used in the lower bound at the leading row. -/
theorem tail_time (c d k : PTm n) (hd : Γ ⊢[PRAAx] le one d) (scale : Γ ⊢[PRAAx] le (two*d) c) :
    Γ ⊢[PRAAx] le (lateIndex c d k*timeDenominator d) (time c (succ k)) := by
  let T := ceiling c d
  have hT : Γ ⊢[PRAAx] le one T := Common.one_le_succ _
  have bound := ceiling_cost c d hd scale
  unfold lateIndex timeDenominator time odd
  change Γ ⊢[PRAAx] le ((two*T+(num 4*k+two))*(num 4*d))
    (c*((two*succ k+one)*(two*succ k+one)))
  ipra_le (2*𝔞 k+3)^2*sl bound+2*𝔞 d*(4*(𝔞 k)^2+12*𝔞 k+5)*sl hT+
    2*𝔞 d*(4*(𝔞 k)^2+4*𝔞 k+1)

#print axioms head_time
#print axioms tail_time

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiOriginSchedule
