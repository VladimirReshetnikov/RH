import IPRADerivations.Combinatorics.WeightedTests.SpreadBesselDegree

/-! # Cancel the shared factorials in the upper moment estimate

The column lower bound uses k − 1 entries, while the level uses
all k. Pay for one missing weight per column and place. -/

set_option autoImplicit false
set_option maxHeartbeats 540000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadLinkRatio (lifts places combined wide)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {X P Q F J b k f ρ Y A t : PTm n}

def reverseVolume (P Q k f ρ X J F b t : PTm n) :=
  le (X * pw P (places ρ f * k) * pw F f) (J * pw Q (places ρ f * k) * pw b t)

ipra_subst reverseVolume

theorem reverse_mass (hk : Γ ⊢[PRAAx] le one k) (hf : Γ ⊢[PRAAx] le one F)
    (ha : Γ ⊢[PRAAx] le A (pw b f))
    (volume : Γ ⊢[PRAAx] reverseVolume P Q k f ρ X J F b t)
    (degree : Γ ⊢[PRAAx] le (J * pw A (lifts ρ * pred k))
      (Y * pw (fact (pred k) * F) f)) :
    Γ ⊢[PRAAx] le (X * pw (combined A P ρ f) k)
      (Y * pw (combined one Q ρ f) k * pw (fact (pred k)) f * pw b (t + lifts ρ * f)) := by
  apply Common.mul_cancel_le (pw_one_le hf f)
  unfold reverseVolume at volume
  unfold combined
  ipra_rw [pw_base_one,one_mul]
  have extra := Common.mul_le_mul (pw_le_pw (lifts ρ) ha) volume
  refine le_trans (le_congr (by ipra_pow_eq with [Common.pos_of_one_le hk]) (.eqRefl _)
    (mul_le_mul_right (pw A (lifts ρ * pred k)) extra)) ?_
  exact le_congr (by ipra_pow_eq) (by ipra_pow_eq)
    (mul_le_mul_right (pw Q (places ρ f * k) * pw b (t + lifts ρ * f)) degree)

theorem reverse_room (hk : Γ ⊢[PRAAx] wide k (lifts ρ))
    (ht : Γ ⊢[PRAAx] le (two*t) (k*f)) :
    Γ ⊢[PRAAx] le (num 4*(t + lifts ρ * f)) (num 3*(k*f)) := by
  have width : Γ ⊢[PRAAx] le (num 4*lifts ρ) k := by
    unfold wide lifts at hk
    unfold lifts
    ipra_le! with [hk]
  ipra_le! with [ht,mul_le_mul_right f width]

#print axioms reverse_mass
#print axioms reverse_room

end LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers
