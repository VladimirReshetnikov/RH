import IPRADerivations.Combinatorics.WeightedTests.SpreadGaugeLevel
import IPRADerivations.Combinatorics.WeightedTests.SpreadGaugeBound

/-! # Uniform parameters for the two level gauges

Both gauges use the same base and level. Only the bounds on the
local rank, denominator and maximum vary with the individual term. -/

set_option autoImplicit false
set_option maxHeartbeats 440000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Gauges

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open SpreadLinkConditions (tests)
open SpreadLinkRatio (combined places)
open SpreadLinkRoot (weights)

variable {a : ℕ} {Γ : List (Fm PTm a)}
variable {b M N n f q r ρ k w u H P Q G j T den x : PTm a}

def parameters (b M N n f : PTm a) :=
  le two b ⋏ le (num 376) n ⋏ le one f ⋏ le (pw b (num 19)) M ⋏
  le M (pw b (num 23)) ⋏ le N (pw b (num 60*n))

def localGauge (b M N n f T G j den x : PTm a) :=
  le j n ⋏ le one den ⋏
  (le x (pw b (num 270*pw n two*f)) ⋎ le x (pw N f*pw b (num 270*pw n two*f))) ⋏
  le (G*pw den two) (pw (pw M (two*j*f)*x*T) two)

ipra_subst parameters
ipra_subst localGauge

theorem parameters_of_level (arith : Γ ⊢[PRAAx] tests b q r N k f ρ w u H P Q)
    (hn : Γ ⊢[PRAAx] le (num 376) (succ ρ))
    (cap : Γ ⊢[PRAAx] le
      (pw N (two*f)*pw b (num 14*f)*pw (combined one Q ρ f) two)
      (pw (pw (q*r) (places ρ f)*combined (weights b w u f) P ρ f) two)) :
    Γ ⊢[PRAAx] parameters b (q*r) N (succ ρ) f := by
  ipra_rcases SpreadLinkFilling.guards _ _ _ _ _ _ _ arith.andE₁ as ⟨hb,_,lo,hi,_⟩
  exact .andI (le_trans (by ipra_le!) hb) (.andI hn (.andI arith.andE₁.andE₂.andE₂.andE₂.andE₁
    (.andI lo (.andI hi (level_bound arith cap)))))

theorem local_bound (p : Γ ⊢[PRAAx] parameters b M N n f)
    (h : Γ ⊢[PRAAx] localGauge b M N n f T G j den x) :
    Γ ⊢[PRAAx] le G (pw (pw b (pw n (num 3)*f)*T) two) := by
  unfold parameters at p
  unfold localGauge at h
  ipra_rcases p as ⟨hb,hn,_,_,hm,hN⟩
  ipra_rcases h as ⟨hj,hd,hx,hg⟩
  exact gauge_bound_of_cleared (le_trans Common.one_le_two hb) hn hj hm hd hN hx hg

#print axioms parameters_of_level
#print axioms local_bound

end LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Gauges
