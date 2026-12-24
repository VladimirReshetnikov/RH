import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIndexOrder
import IPRADerivations.Core.OrderCertificates
import IPRADerivations.Foundations.DyadicGain

/-! # Binary size of the order computed from bounded structure constants

For dimension m ≤ x^a and entry bound d ≤ x take C = (m² d)^m.
The number of codes is at most 2^(x^(2a+3)) when x ≥ 2a+1 and
a ≥ 1. This estimate does not require the field laws. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.Analysis.RationalBoundedInputs

open_ipra
open LeanProofs.IPRA.Foundations.DyadicGain (amplitude_absorb)

variable {n : ℕ} {Γ : List (Fm PTm n)} {m a d x : PTm n}

def capacity (m d : PTm n) := pw (m*m*d) m

ipra_subst capacity [pw,subst_ap2]

theorem capacity_two (hm : Γ ⊢[PRAAx] le two m) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] le two (capacity m d) := by
  have h := le_trans Common.one_le_two hm
  have grow := mul_le_mul_left m (Common.one_le_mul m d h hd)
  exact le_trans hm (le_trans (le_congr (Common.mul_one_right m) (mul_assoc _ _ _).eqSymm grow)
    (le_base_pw h))

theorem size_power (m C : PTm n) :
    Γ ⊢[PRAAx] size m C ≐ pw C (one+(m+m)) :=
  (congrMul (pw_one C).eqSymm ((pw_mul_bases C C m).eqTrans (pw_add C m m).eqSymm)).eqTrans
    (pw_add _ _ _).eqSymm

private theorem base_bound (hx : Γ ⊢[PRAAx] le (a+a+one) x)
    (hm : Γ ⊢[PRAAx] le m (pw x a)) (hd : Γ ⊢[PRAAx] le d x) :
    Γ ⊢[PRAAx] le (m*m*d) (pw two (x*x)) := by
  have p := Common.mul_le_mul (Common.mul_le_mul hm hm) hd
  have q := (congrMul (pw_add (Γ := Γ) x a a).eqSymm (pw_one x).eqSymm).eqTrans (pw_add x _ _).eqSymm
  have b := pw_le_pw (a+a+one) (amplitude_absorb (Γ := Γ) x)
  exact le_trans (le_congr (.eqRefl _) q p) (le_trans (le_congr (.eqRefl _) (pw_pow _ _ _) b)
    (pw_le_pw_exp Common.one_le_two (mul_le_mul_left x hx)))

private theorem bit_bound (ha : Γ ⊢[PRAAx] le one a) (hx : Γ ⊢[PRAAx] le (a+a+one) x)
    (hm : Γ ⊢[PRAAx] le m (pw x a)) :
    Γ ⊢[PRAAx] le (x*x*m*(one+(m+m))) (pw x (a+a+num 3)) := by
  have three : Γ ⊢[PRAAx] le (num 3) x := by ipra_le sl hx + 2*sl ha
  have pos := pw_one_le (le_trans (by ipra_le!) three) a
  have upper : Γ ⊢[PRAAx] le (one+(m+m)) (pw x a*x) := by
    ipra_le 𝔞 (pw x a)*sl three + 2*sl hm + sl pos
  have e : Γ ⊢[PRAAx] x*x*pw x a*(pw x a*x) ≐ pw x (a+a+num 3) := by
    refine .eqTrans ?_ (pw_add x _ _).eqSymm
    ipra_rw [pw_add x a a,pw_succ x two,Common.pw_two]
    ipra_ring
  exact le_congr (.eqRefl _) e (Common.mul_le_mul (mul_le_mul_left _ hm) upper)

theorem binary_size (ha : Γ ⊢[PRAAx] le one a) (hx : Γ ⊢[PRAAx] le (a+a+one) x)
    (hm : Γ ⊢[PRAAx] le m (pw x a)) (hd : Γ ⊢[PRAAx] le d x) :
    Γ ⊢[PRAAx] le (size m (capacity m d)) (pw two (pw x (a+a+num 3))) := by
  have b := le_congr (.eqRefl _) (pw_pow _ _ _) (pw_le_pw m (base_bound hx hm hd))
  have c := pw_le_pw (one+(m+m)) b
  exact le_trans (le_congr (size_power m _).eqSymm (pw_pow _ _ _) c)
    (pw_le_pw_exp Common.one_le_two (bit_bound ha hx hm))

#print axioms capacity_two
#print axioms size_power
#print axioms binary_size

end LeanProofs.IPRA.Analysis.RationalBoundedInputs
