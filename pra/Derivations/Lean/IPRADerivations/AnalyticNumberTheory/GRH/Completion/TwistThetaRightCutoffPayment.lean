import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRightCommonBudget

/-! Pay the two original time cutoffs independently of the quadrature mesh. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRightCutoffPayment

open_ipra
open TwistThetaRightCommonBudget (compactError compactDen)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def gridDemand (C P : PTm n) : PTm n := two*C*P

private theorem cut_budget (E T S : PTm n)
    (hE : Γ ⊢[PRAAx] le one E) (head : Γ ⊢[PRAAx] le (num 4*S) E)
    (tail : Γ ⊢[PRAAx] le (num 4*S) T) :
    Γ ⊢[PRAAx] le (two*(S*(E*E+T))) (T*(E*E)) := by
  have square : Γ ⊢[PRAAx] le (num 4*S) (E*E) := le_trans head
    (le_congr (Common.mul_one_right E) (.eqRefl _) (mul_le_mul_left E hE))
  have twice : Γ ⊢[PRAAx] le (two*(two*(S*(E*E+T)))) (two*(T*(E*E))) :=
    le_congr (by ipra_ring) (by ipra_ring)
      (add_le_add₂ (mul_le_mul_right (E*E) tail) (mul_le_mul_left T square))
  exact mul_le_cancel twice

/-- The initial and final time windows use at most half the requested
grid error. The compact stage comparison can use the other half. -/
theorem native_grid_payment (C P E T V R r t p q z : PTm n)
    (hE : Γ ⊢[PRAAx] le one E)
    (head : Γ ⊢[PRAAx] le (num 4*gridDemand C P) E)
    (tail : Γ ⊢[PRAAx] le (num 4*gridDemand C P) T)
    (stage : Γ ⊢[PRAAx] le
      (two*(gridDemand C P*compactError C E T V R r t p q z)) (compactDen V r t p q)) :
    let D := compactDen V r t p q
    let F := T*(E*E)
    let A := (E*E+T)*D+compactError C E T V R r t p q z*F
    Γ ⊢[PRAAx] le ((C*(two*A))*P) (F*D) := by
  intro D F A
  let S := gridDemand C P
  have cut := cut_budget E T S hE head tail
  have twice : Γ ⊢[PRAAx] le (two*((C*(two*A))*P)) (two*(F*D)) := by
    exact le_congr (by dsimp only [A, S, gridDemand]; ipra_ring) (by dsimp only [F, D]; ipra_ring)
      (add_le_add₂ (mul_le_mul_right D cut) (mul_le_mul_right F stage))
  exact mul_le_cancel twice

#print axioms native_grid_payment

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRightCutoffPayment
