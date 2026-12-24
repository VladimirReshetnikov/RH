import IPRADerivations.Foundations.RationalRootCutoff
import IPRADerivations.Foundations.PowerTactics

/-! # The floor of an integer root

For positive degree k the digits in base 1 + floor(t^(1/k))
give enough k-tuples to index the whole interval [0,t]. The
difference between any two digits stays within the root itself. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.IntegerRoot

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.FinalLevelRationalCutoff
  (roundDown subst_roundDown round_down_bounds)

variable {n : ℕ} {Γ : List (Fm PTm n)} {t k x : PTm n}

def root (t k : PTm n) := roundDown t one k

ipra_subst root [subst_roundDown]

theorem bounds (t : PTm n) (hk : Γ ⊢[PRAAx] le one k) :
    Γ ⊢[PRAAx] le (pw (root t k) k) t ⋏ lt t (pw (succ (root t k)) k) := by
  have h := round_down_bounds t one k (le_refl one) hk
  exact .andI (le_congr (one_mul _) (.eqRefl t) h.andE₁)
    (lt_congr (.eqRefl t) (one_mul _) h.andE₂)

theorem le_of_power (hk : Γ ⊢[PRAAx] le one k) (h : Γ ⊢[PRAAx] le (pw x k) t) :
    Γ ⊢[PRAAx] le x (root t k) :=
  Order.le_of_lt_succ (PowerTactics.pt_lt_of_pw_lt_pw
    (lt_of_le_of_lt h (bounds t hk).andE₂))

theorem positive (ht : Γ ⊢[PRAAx] le one t) (hk : Γ ⊢[PRAAx] le one k) :
    Γ ⊢[PRAAx] le one (root t k) :=
  le_of_power hk (le_congr (pw_base_one k).eqSymm (.eqRefl _) ht)

theorem fits (hk : Γ ⊢[PRAAx] le one k) (hx : Γ ⊢[PRAAx] le x t) :
    Γ ⊢[PRAAx] lt x (pw (succ (root t k)) k) :=
  lt_of_le_of_lt hx (bounds t hk).andE₂

#print axioms bounds
#print axioms le_of_power
#print axioms positive
#print axioms fits

end LeanProofs.IPRA.Foundations.IntegerRoot
