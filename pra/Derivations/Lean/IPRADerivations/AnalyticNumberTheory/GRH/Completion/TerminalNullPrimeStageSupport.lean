import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPrimeStageSize
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.EvenPowerSupportCount

/-! # Price of an inert stage supported by a short power

The row codes are retained on the support, so their class-one
credit is unchanged. The repeated weights and their column
offsets together cost at most twice the uniform budget after
credit. The remaining costs have the same allowance. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.PrimeStage

open_ipra
open LeanProofs.IPRA.Analysis.GradedExponential (cost_of_credit)
open LeanProofs.IPRA.Foundations.LeastExponent (leastExponent)
open EvenPowerSupport (supportTable supportCount marked_preserved weighted_count_add)
open PrimeRemainderPlaceWeights (offWeight split_weight_bounds)
open TerminalNullChoice.Stage (boxOffset columnOffset)
open Totient (phi)

variable {n : ℕ} {Γ : List (Fm PTm n)} (a : PrimeStage n)

theorem support_price (L V R H X i M cost w₀ other : PTm n) (W : ZT n)
    (ok : Γ ⊢[PRAAx] a.valid) (inert : a.branch = .inert)
    (marks : Γ ⊢[PRAAx] a.marks ≐ supportTable a.p a.q (succ i) a.D M)
    (short : Γ ⊢[PRAAx] lt (pw a.p i) L)
    (base : Γ ⊢[PRAAx] le a.p a.N) (cube : Γ ⊢[PRAAx] le (L*L*L) a.N)
    (positive : Γ ⊢[PRAAx] le one R) (rate : Γ ⊢[PRAAx] le V R)
    (level : Γ ⊢[PRAAx] le (num 11*H) X) :
    let B := columnOffset a.m a.h a.j a.g
    let J := boxOffset a.m a.h a.j a.g
    let Q := phi a.D
    let U := Q*(a.x*a.b)
    let r := leastExponent a.p L
    let w := offWeight a.x a.N a.b
    let t := supportCount a.p a.q (succ i) a.D M
    (Γ ⊢[PRAAx] le (L*(a.b+B)) (a.x*a.b)) →
    (Γ ⊢[PRAAx] le (a.N*L*(B+J)) (a.x*a.b)) →
    (Γ ⊢[PRAAx] le (a.N*L*L*B) (a.x*a.b)) →
    (Γ ⊢[PRAAx] le (a.p*L*other) (two*U)) →
    (Γ ⊢[PRAAx] zle (ZT.ofNat (w₀+cost)-W) (ZT.ofNat (r*(w+B)*t+other))) →
    (Γ ⊢[PRAAx] zle (ZT.ofNat H*a.price L V cost w₀ W) (ZT.ofNat (two*U*X*R))) := by
  intro B J Q U r w t size offset overhead rest adjusted
  refine a.price_bound L V R H X cost w₀ W ok positive rate level size offset ?_ ?_
  · unfold exceptional
    rw [inert]
    exact le_congr (mul_zero _).eqSymm (.eqRefl _) (zero_le _)
  unfold valid at ok
  ipra_rcases ok as ⟨hp,_,hD,hx,hN,hb,div,_⟩
  have split := split_weight_bounds a.D a.x a.N a.b hD hx hN hb div
  have weight := le_congr (.eqRefl _) split.andE₂.andE₂.andE₂.andE₂ (le_refl _)
  have bound : Γ ⊢[PRAAx] le (a.p*L*r*(w+B)*t)
      (Q*(a.x*a.b+a.N*L*L*B)+a.p*L*w*markedCount a.q a.D M) :=
    weighted_count_add a.q a.D M B hp.andE₁ short base cube weight
  have credit : Γ ⊢[PRAAx] markedCount a.q a.D a.marks ≐ markedCount a.q a.D M := by
    ipra_rw [marks] using [ClassOneMarks.subst_markedCount]
    exact marked_preserved _ _ _ _ _ (Common.one_le_succ i)
  have paid : Γ ⊢[PRAAx] le (a.p*L*r*(w+B)*t)
      (two*U+a.p*L*(w*markedCount a.q a.D a.marks)) := by
    ipra_rw [credit]
    dsimp only [U]
    ipra_le sl bound + 𝔞 Q*sl overhead
  rw [inert]
  refine cost_of_credit ?_ paid rest
  ipra_zle 𝔞 (a.p*L)*zsl adjusted

#print axioms support_price

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.PrimeStage
