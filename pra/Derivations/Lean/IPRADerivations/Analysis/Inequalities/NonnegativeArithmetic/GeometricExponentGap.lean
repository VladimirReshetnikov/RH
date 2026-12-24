import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.BinaryDamping
import IPRADerivations.Core.RewriteTactics

/-! # A small change of exponent in a geometric power

For a = mD the ratio a/(a+1) loses at most 1/D in any m
successive steps. The exponents may be arbitrarily large. -/

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace LeanProofs.IPRA.Analysis.BinaryDamping

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)} {m j k : PTm n}

theorem short_loss (D : PTm n) (hm : Γ ⊢[PRAAx] le one m) (hk : Γ ⊢[PRAAx] le k m) :
    let a := m*D
    Γ ⊢[PRAAx] le (D * pw (succ a) k) (D * pw a k + pw (succ a) k) := by
  intro a
  let u := pw a k
  let v := pw (succ a) k
  have drop : Γ ⊢[PRAAx] le (D * monus v u) v := by
    apply Common.mul_cancel_le hm
    ipra_le [a,u,v] 𝔞 (monus v u) + sl (power_loss (Γ := Γ) a k) + 𝔞 v * sl hk
  have split := eq_add_of_le (pw_le_pw (Γ := Γ) k (le_succ_self a))
  exact le_congr ((congrMul (.eqRefl D) split).eqTrans (mul_add _ _ _)).eqSymm
    (.eqRefl _) (add_le_add_left (D*u) drop)

theorem geometric_gap (D : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (lo : Γ ⊢[PRAAx] le j k) (hi : Γ ⊢[PRAAx] le k (j+m)) :
    let a := m*D
    let B := pw (succ a) j
    let E := pw (succ a) k
    Γ ⊢[PRAAx] le (B * pw a k) (pw a j * E) ⋏
      le (D * (pw a j * E)) (D * (B * pw a k) + B * E) := by
  intro a B E
  let t := monus k j
  have h := short_loss D hm (Order.monus_le_of_le_add hi)
  have left := pw_le_pw (Γ := Γ) j (le_succ_self a)
  have right := pw_le_pw (Γ := Γ) t (le_succ_self a)
  unfold E B
  ipra_rw [eq_add_of_le lo,pw_add a,pw_add (succ a)]
  refine .andI ?_ ?_
  · ipra_le [t] 𝔞 (pw (succ a) j) * 𝔞 (pw a j) * sl right
  · ipra_le [t,a] 𝔞 (pw (succ a) j) * 𝔞 (pw a j) * sl h +
      𝔞 (pw (succ a) j) * 𝔞 (pw (succ a) t) * sl left

#print axioms short_loss
#print axioms geometric_gap

end LeanProofs.IPRA.Analysis.BinaryDamping
