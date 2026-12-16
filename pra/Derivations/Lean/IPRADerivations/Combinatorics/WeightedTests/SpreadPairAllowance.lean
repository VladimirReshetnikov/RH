import IPRADerivations.Combinatorics.WeightedTests.SpreadFourthSum

/-! # One integer allowance for both directions of a pair estimate

Write the moment bound as u / v and the gain as e / R. Include
v P d e in the common multiplier c, leaving the complementary
product O. The allowance O Q R t u then has no rounding loss.
It is large enough for the scaled square comparison and small
enough for the fourth-power count. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 8400

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {t j J A C P Y V d e R G H u v c O Q g : PTm n}

def costFactor (v P d e : PTm n) := v * P * d * e

def allowance (O Q R t u : PTm n) := O * Q * R * t * u

ipra_subst costFactor
ipra_subst allowance

theorem square_allowance (Q t u : PTm n) (mask : Γ ⊢[PRAAx] le g one)
    (clear : Γ ⊢[PRAAx] c ≐ costFactor v P d e * O)
    (gain : Γ ⊢[PRAAx] le (d * e * (d * e)) (R * R * (G * H))) :
    let W := allowance O Q R t u
    let r := g * (c * Q)
    Γ ⊢[PRAAx] le (r * r * (t * u * (t * u))) (v * P * G * (v * P * H) * (W * W)) := by
  intro W r
  unfold W r allowance
  unfold costFactor at clear
  have k := le_congr (.eqRefl _) ((one_mul _).eqTrans (congrMul clear (.eqRefl Q)))
    (mul_le_mul_right (c * Q) mask)
  refine le_trans (mul_le_mul_right _ (Common.mul_le_mul k k)) ?_
  let Z := v * P * O * Q * t * u
  have e := mul_le_mul_left (Z * Z) gain
  unfold Z at e
  exact le_congr (by ipra_ring) (by ipra_ring) e

theorem scale_budget (F : PTm n) {D B : PTm n} (h : Γ ⊢[PRAAx] budget t j A D B e) :
    Γ ⊢[PRAAx] budget t j A (F * D) (F * B) e :=
  le_congr (by ipra_pow_eq) (by ipra_pow_eq) (mul_le_mul_left (pw F (num 4)) h)

theorem allowance_rate (Q : PTm n)
    (labels : Γ ⊢[PRAAx] le (pw J (num 4)) t) (he : Γ ⊢[PRAAx] le one e)
    (ref : Γ ⊢[PRAAx] le Y (d * V))
    (clear : Γ ⊢[PRAAx] c ≐ costFactor v P d e * O)
    (cost : Γ ⊢[PRAAx] budget t j A (R * u) (v * C) e) :
    Γ ⊢[PRAAx] le (scale t j P Y * pw (J * A * allowance O Q R t u) (num 4))
      (pw (c * (Q * C) * V) (num 4)) := by
  let F := P * d * e * O * Q
  have eq : Γ ⊢[PRAAx] F * (v * C) ≐ c * (Q * C) := by
    ipra_rw [clear]
    unfold F costFactor
    ipra_ring
  refine fourth_rate labels he ref (D := F * (R * u)) ?_ ?_
  · refine le_congr (.eqRefl _) ?_ (le_refl _)
    unfold allowance F
    ipra_ring
  ipra_rw [eq.eqSymm] using [subst_budget]
  exact scale_budget F cost

#print axioms square_allowance
#print axioms allowance_rate

end LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers
