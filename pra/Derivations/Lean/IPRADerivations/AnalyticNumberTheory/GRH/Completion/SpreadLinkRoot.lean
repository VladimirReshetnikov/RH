import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadLinkMass
import IPRADerivations.Foundations.RationalRootCutoff

/-! Transfer the powered discriminant estimate at the selected
prime directly to a rational lower cut of the root discriminant.
No perfect-power hypothesis on the discriminant is required. -/

set_option autoImplicit false
set_option maxHeartbeats 480000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadLinkRoot

open_ipra
open FinalLevelRationalCutoff (roundDown round_down_bounds)
open SpreadLinkRatio (lifts places level combined)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def weights (b w u f : PTm n) := pw b u*pw w (monus f u)

def root (D f W : PTm n) := roundDown (D*pw W (two*f)) one (two*f)

def integral (b w u M N m f D P T : PTm n) :=
  let K := two*f*pred m
  le (pw b (two*(m*u))*pw w (two*(m*monus f u))*(pw (M*T) K*pw D (pred m)))
    (pw b (num 15*f)*pw P K*pw N (two*f))

ipra_subst weights
ipra_subst root
ipra_subst integral

theorem root_bound (D f W : PTm n) (hf : Γ ⊢[PRAAx] le one f) :
    Γ ⊢[PRAAx] le (pw (root D f W) (two*f)) (D*pw W (two*f)) :=
  le_congr (one_mul _) (.eqRefl _)
    (round_down_bounds _ _ _ (le_refl one) (Common.one_le_mul _ _ Common.one_le_two hf)).andE₁

theorem at_lifts (b w u M N ρ f D P T W : PTm n)
    (hf : Γ ⊢[PRAAx] le one f)
    (h : Γ ⊢[PRAAx] integral b w u M N (lifts ρ) f D P T) :
    Γ ⊢[PRAAx] level b M N f ρ (combined (weights b w u f) (root D f W*T) ρ f)
      (combined one (W*P) ρ f) := by
  have e : Γ ⊢[PRAAx] pred (lifts ρ) ≐ two*ρ+one := by
    have a : Γ ⊢[PRAAx] lifts ρ ≐ succ (two*ρ+one) := by unfold lifts; ipra_ring
    exact (congrPred a).eqTrans (pred_succ _)
  dsimp only [integral] at h
  ipra_rw [e] at h
  let m := lifts ρ
  let K := two*f*(two*ρ+one)
  have d := pw_le_pw (two*ρ+one) (root_bound D f W hf)
  have v := mul_le_mul_left
    (pw b (two*(m*u))*pw w (two*(m*monus f u))*pw (M*T) K) d
  have q := mul_le_mul_right (pw W K) h
  unfold level combined weights places
  unfold K at v q
  unfold m at v
  refine le_trans (le_congr (by ipra_pow_eq) (.eqRefl _) v) ?_
  exact le_congr (by ipra_pow_eq) (by ipra_pow_eq) q

theorem transfer (b w u M N m ρ f D P T W : PTm n)
    (hf : Γ ⊢[PRAAx] le one f) (shape : Γ ⊢[PRAAx] m ≐ lifts ρ)
    (h : Γ ⊢[PRAAx] integral b w u M N m f D P T) :
    Γ ⊢[PRAAx] level b M N f ρ (combined (weights b w u f) (root D f W*T) ρ f)
      (combined one (W*P) ρ f) := by
  ipra_rw [shape] at h using [subst_integral]
  exact at_lifts _ _ _ _ _ _ _ _ _ _ _ hf h

#print axioms transfer

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadLinkRoot
