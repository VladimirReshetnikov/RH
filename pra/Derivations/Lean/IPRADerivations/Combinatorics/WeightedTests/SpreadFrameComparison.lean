import IPRADerivations.Combinatorics.WeightedTests.SpreadFrameBound

/-! # Compare the frame and rank mass estimates

The two estimates use the same factorial product. The extra powers
in the forward comparison cost at most one base factor each. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Frame

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open SpreadLinkRatio (lifts places)
open SpreadLinkReserve (reserve)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {P Q b k f ρ X J F A Z t : PTm n}

theorem compare_volumes (hp : Γ ⊢[PRAAx] le one P) (hq : Γ ⊢[PRAAx] le one Q)
    (cap : Γ ⊢[PRAAx] le P (b*Q)) (hf : Γ ⊢[PRAAx] le one F)
    (forward : Γ ⊢[PRAAx] SpreadLinkRatio.volume P Q k f ρ (X*reserve f (lifts ρ)) J F)
    (rev : Γ ⊢[PRAAx] reverseVolume P Q k f ρ A Z F b t) :
    Γ ⊢[PRAAx] le (J*A) (X*Z*(two*reserve f (lifts ρ)*pw b (t+places ρ f*lifts ρ))) := by
  apply Common.mul_cancel_le (pw_one_le hf f)
  apply Common.mul_cancel_le (pw_one_le hq (places ρ f*(k+lifts ρ)))
  apply Common.mul_cancel_le (pw_one_le hp (places ρ f*k))
  dsimp only [SpreadLinkRatio.volume] at forward
  unfold reverseVolume at rev
  have h := Common.mul_le_mul forward rev
  refine le_trans (le_congr (by ipra_pow_eq) (.eqRefl _) h) ?_
  exact le_congr (by ipra_pow_eq) (by ipra_pow_eq)
    (mul_le_mul_left (two*X*reserve f (lifts ρ)*pw P (places ρ f*k)*pw F f*
      Z*pw Q (places ρ f*k)*pw b t) (pw_le_pw (places ρ f*lifts ρ) cap))

#print axioms compare_volumes

end LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Frame
