import IPRADerivations.AnalyticNumberTheory.HarmonicSums.Elementary.ScaledOppositeWeights
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPrimeStageSlots
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPrimeStageSize

/-! # Pricing a comparison with no row charge

Only the ramified case needs a bound for the exceptional column.
The slot bound is shared by the two cases. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 9600

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.PrimeStage

open_ipra
open PrimeRemainderPlaceWeights (split_weight_bounds scaled_zero_allowance offWeight)
open PrimeRemainderAdmissibleMultiple (weightBase)
open TerminalNullChoice.Stage (boxOffset columnOffset)
open SiteRead (tableBounds exactCounts)
open Totient (phi)

variable {n : ℕ} {Γ : List (Fm PTm n)} (a : PrimeStage n)

theorem exceptional_le (L : PTm n)
    (ok : Γ ⊢[PRAAx] a.valid) (hL : Γ ⊢[PRAAx] le one L)
    (size : a.branch = .ramified →
      (Γ ⊢[PRAAx] le (a.p*L) a.x ⋏ le (a.p*L*succ a.m) a.N))
    (offset : Γ ⊢[PRAAx] le
      (a.N*L*(columnOffset a.m a.h a.j a.g + boxOffset a.m a.h a.j a.g)) (a.x*a.b)) :
    Γ ⊢[PRAAx] le (a.p*L*a.exceptional) (num 3*(phi a.D*(a.x*a.b))) := by
  unfold exceptional
  cases branch : a.branch with
  | inert => exact le_congr (mul_zero _).eqSymm (.eqRefl _) (zero_le _)
  | ramified =>
    have cond := size branch
    unfold valid at ok
    ipra_rcases ok as ⟨_,_,hD,hx,hN,hb,div,hm,_⟩
    have weight := (split_weight_bounds a.D a.x a.N a.b hD hx hN hb div).andE₂.andE₂.andE₂.andE₂
    have cap := scaled_zero_allowance weight hL (le_of_lt hm) cond.andE₁ cond.andE₂ offset
    ipra_le 𝔞 (phi a.D)*sl cap

theorem plain_price (L v R H X t V G Z : PTm n)
    (ok : Γ ⊢[PRAAx] a.valid)
    (hN : Γ ⊢[PRAAx] le (num 4) a.N) (sites : Γ ⊢[PRAAx] le a.D a.N)
    (rankSize : Γ ⊢[PRAAx] le a.rank a.N)
    (scale : Γ ⊢[PRAAx] le (pw a.N (num 13)) a.b)
    (base : Γ ⊢[PRAAx] a.b ≐ weightBase a.D a.N)
    (hp : Γ ⊢[PRAAx] le a.p a.N)
    (hL : Γ ⊢[PRAAx] le one L) (hlN : Γ ⊢[PRAAx] le L a.N)
    (positive : Γ ⊢[PRAAx] le one R) (rate : Γ ⊢[PRAAx] le v R)
    (level : Γ ⊢[PRAAx] le (num 11*H) X)
    (small : a.branch = .ramified →
      (Γ ⊢[PRAAx] le (a.p*L) a.x ⋏ le (a.p*L*succ a.m) a.N))
    (columns : Γ ⊢[PRAAx] tableBounds V t (phi a.D) a.rank)
    (hist : Γ ⊢[PRAAx] exactCounts V a.counts (phi a.D) a.rank) :
    let B := columnOffset a.m a.h a.j a.g
    let J := boxOffset a.m a.h a.j a.g
    let Q := phi a.D
    let U := Q*(a.x*a.b)
    let d := a.traceDegree t V a.rank G Z
    let cost := slotCost a.p Q a.rank d
    (Γ ⊢[PRAAx] le (L*(a.b+B)) (a.x*a.b)) →
    (Γ ⊢[PRAAx] le (a.N*L*(B+J)) (a.x*a.b)) →
    (Γ ⊢[PRAAx] zle (ZT.ofNat H*a.price L v cost zero (ZT.ofNat zero)) (ZT.ofNat (two*U*X*R))) := by
  intro B J Q U d cost size offset
  refine a.price_bound L v R H X cost zero (ZT.ofNat zero) ok positive rate level size offset
    (a.exceptional_le L ok hL small offset) ?_
  have hJ : Γ ⊢[PRAAx] le J (a.x*a.b) := le_trans (le_add_left J B)
    (le_trans (le_congr (one_mul _) (.eqRefl _)
      (mul_le_mul_right _ (Common.one_le_mul _ _ (le_trans hL hlN) hL))) offset)
  have slots := a.slots_and_denominator L zero t V G Z ok hN sites rankSize hJ scale base hp hlN
    (zero_le _) columns hist
  have cap : Γ ⊢[PRAAx] le (a.p*L*cost) (two*U) :=
    le_trans (mul_le_mul_left _ (le_add_right _ _)) slots
  let A := offWeight a.x a.N a.b*markedCount a.q a.D a.marks
  change Γ ⊢[PRAAx] zle (ZT.ofNat (a.p*L*two)*(ZT.ofNat (zero+cost)-ZT.ofNat zero))
    (ZT.ofNat (num 8*U+a.p*L*a.branch.step*A))
  ipra_zle 2*sl cap + 4*𝔞 U + 𝔞 (a.p*L*a.branch.step*A)

#print axioms exceptional_le
#print axioms plain_price

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.PrimeStage
