import IPRADerivations.Core.CommonLemmas
import IPRADerivations.Core.OrderCertificates
import IPRADerivations.Core.RewriteTactics

/-! # A bound for prefixes with one distinguished factor -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

namespace LeanProofs.IPRA.Analysis.PlacePrefix

open_ipra
variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {c k m r Q D X A u v E a Y Z : PTm n}

def coefficient (c k : PTm n) := pw (two*c+one) k * c * c

/-- Keep the possibly large value a at index m. Its term first enters
the bound when the prefix includes m. -/
def budget (c Q X m a k : PTm n) := coefficient c k * (Q + X * monus k m * a)

ipra_subst coefficient [pw]
ipra_subst budget

theorem coefficient_succ (c k : PTm n) :
    Γ ⊢[PRAAx] coefficient c (succ k) ≐ (two*c+one) * coefficient c k := by
  unfold coefficient
  exact (congrMul (congrMul (pw_succ _ _) (.eqRefl c)) (.eqRefl c)).eqTrans (by ipra_ring)

theorem coefficient_pos (k : PTm n) (hc : Γ ⊢[PRAAx] le one c) :
    Γ ⊢[PRAAx] le one (coefficient c k) :=
  Common.one_le_mul _ _ (Common.one_le_mul _ _ (pw_one_le (le_add_left one (two*c)) k) hc) hc

theorem budget_zero (c Q X m a : PTm n) :
    Γ ⊢[PRAAx] budget c Q X m a zero ≐ c * c * Q := by
  unfold budget coefficient
  ipra_rw [pw_zero,zero_monus]
  ipra_ring

theorem budget_end (c Q X m a r : PTm n) :
    Γ ⊢[PRAAx] le (budget c Q X m a r) (coefficient c r * (Q + r * X * a)) :=
  mul_le_mul_left _ (add_le_add_left _ (mul_le_mul_right _
    (le_congr (.eqRefl _) (mul_comm _ _) (mul_le_mul_left _ (Common.monus_le_self r m)))))

#print axioms coefficient_succ
#print axioms coefficient_pos
#print axioms budget_zero
#print axioms budget_end

end LeanProofs.IPRA.Analysis.PlacePrefix
