import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullWordScaleWhole

/-! Compare the whole root exponent after allowing p-powers on both sides, without restricting the edge exponents. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis

variable {n : ℕ} {Γ : List (Fm PTm n)}

def scaleRoom (p W D d m u v : PTm n) :=
  le (W*(p+one)*m + W*D*v) (W*d + W*D*u)
ipra_subst scaleRoom

def surplus (p W D d m u v : PTm n) :=
  monus (W*d + W*D*u) (W*(p+one)*m + W*D*v)
ipra_subst surplus

theorem power_balance (p W D J A m d g r u v : PTm n)
    (hW : Γ ⊢[PRAAx] le one W) (hD : Γ ⊢[PRAAx] le one D)
    (hfee : Γ ⊢[PRAAx] mass p J A m + r ≐ g)
    (budget : Γ ⊢[PRAAx] scaleRoom p W D d m u v) :
    Γ ⊢[PRAAx] quo (W*d+g) (W*D) + u ≐
      powerWhole p W D J A m (surplus p W D d m u v + r) + v := by
  have pos := Common.pos_of_one_le (Common.one_le_mul _ _ hW hD)
  unfold powerWhole exponentialGrade surplus
  unfold mass at hfee
  unfold scaleRoom at budget
  refine (Division.div_mod_add_mul pos).andE₁.eqSymm.eqTrans
    (Prf.eqTrans ?_ (Division.div_mod_add_mul pos).andE₁)
  refine congrAp2 quoF ?_ (.eqRefl _)
  ipra_lc natEq (eq_add_of_le budget) - natEq hfee

#print axioms power_balance

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
