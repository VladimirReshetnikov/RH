import IPRADerivations.Combinatorics.WeightedTests.SpreadBesselLift

/-! # Two rational approximations on a bounded range of powers

A multiplicative comparison at the largest exponent also controls
all smaller exponents. Increasing the base by one costs at most a
factor two when the base is at least twice the exponent. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadMassClocks

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

def clocks (P Q U V a : PTm n) :=
  le one P ⋏ le one Q ⋏ le one V ⋏ le Q (num 16*P) ⋏
  le (V*P) (U*Q) ⋏ le (pw (U*Q) a) (num 4*pw (V*P) a)

ipra_subst clocks

theorem increment (r a : PTm n)
    (hr : Γ ⊢[PRAAx] le one r) (cost : Γ ⊢[PRAAx] le (two*a) r) :
    Γ ⊢[PRAAx] le (pw (succ r) a) (pw r a*two) :=
  le_congr (congrAp2 powF (.eqRefl _) (by ipra_ring)) (.eqRefl _)
    (SpreadBesselLift.lifted r one a hr (le_congr (Common.mul_one_right _).eqSymm (.eqRefl _) cost))

theorem restrict (P Q U V a g : PTm n) (h : Γ ⊢[PRAAx] clocks P Q U V a)
    (hg : Γ ⊢[PRAAx] le g a) :
    Γ ⊢[PRAAx] le (pw (U*Q) g) (num 4*pw (V*P) g) := by
  unfold clocks at h
  ipra_rcases h as ⟨hp,_,hv,_,lo,hi⟩
  have e := eq_add_of_le hg
  apply Common.mul_cancel_le (pw_one_le (Common.one_le_mul V P hv hp) (monus a g))
  refine le_trans (mul_le_mul_right _ (pw_le_pw (monus a g) lo)) ?_
  exact le_congr (by ipra_pow_eq with [e]) (by ipra_pow_eq with [e]) hi

#print axioms increment
#print axioms restrict

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadMassClocks
