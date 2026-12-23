import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPrimeStageCutoff
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCollisionScale
import IPRADerivations.Analysis.Exponential.FiniteSeries.Graded.NetThreshold

/-! # A threshold common to the lifts at a small prime

The test keeps the marked saving and pays once for the higher columns
and unmarked sites. It has no factorial, rational ceiling, sum over
powers or entry of the collision matrix. The hypothesis on the early
columns and the price comparison still require source proofs. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.PrimeStage

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Analysis.GradedExponential (halfThreshold netPrice net_threshold_le)
open PrimeRemainderPlaceWeights (offWeight)
open TerminalNullChoice.Stage (boxOffset columnOffset)
open TerminalOriginalPrimeGainSum (gainNumerator)
open Totient (phi)

variable {n : ℕ} {Γ : List (Fm PTm n)} (a : PrimeStage n)

/-- The threshold does not depend on the stage index, the mark table,
the shape of a filling or the rational multiplier. -/
def commonThreshold (L H Y : PTm n) : ZT n :=
  halfThreshold L H (fact a.N)
    (gainNumerator a.d a.p a.q a.D a.places a.x a.N a.b one a.m) Y

def price (L V cost w : PTm n) (W : ZT n) : ZT n :=
  let B := columnOffset a.m a.h a.j a.g
  let J := boxOffset a.m a.h a.j a.g
  let Q := phi a.D
  let T := columnTotal (residueWeights a.D a.places a.x a.N a.b) B Q
  netPrice a.p L a.branch.step
    (offWeight a.x a.N a.b*markedCount a.q a.D a.marks) (a.activeCount*Q*(B+J))
    a.exceptional T (V*(a.x*a.b)*liveCount a.q a.D a.marks) (w+cost) W

theorem threshold_le (L H Y R V cost w : PTm n) (W : ZT n)
    (ok : Γ ⊢[PRAAx] a.valid)
    (hq : Γ ⊢[PRAAx] le one a.q) (hd : Γ ⊢[PRAAx] dvd a.q a.D)
    (small : Γ ⊢[PRAAx] le a.p a.N) (hL : Γ ⊢[PRAAx] le one L) (hH : Γ ⊢[PRAAx] le one H)
    (early : Γ ⊢[PRAAx] a.earlyCovered L V)
    (loss : Γ ⊢[PRAAx] a.p*Y ≐ two*fact a.N*R)
    (test : Γ ⊢[PRAAx] zle (ZT.ofNat H*a.price L V cost w W) (ZT.ofNat R)) :
    Γ ⊢[PRAAx] zle (a.commonThreshold L H Y) (W+a.lower cost w) := by
  have den := (a.branch.scale_laws a.p ok.andE₁).andE₂.andE₁
  have laws := a.price_laws ok
  have charge := a.scaled_charge L V ok hq hd early
  have pos := Common.one_le_of_pos (Primes.fact_pos (Γ := Γ) a.N)
  refine IntOrder.zle_trans ?_ (IntOrder.zle_add (IntOrder.zle_refl W) (a.counted_at_cutoff cost w ok))
  dsimp only [commonThreshold,countedLower,countedAllowance]
  dsimp only [price] at test
  refine net_threshold_le (le_trans Common.one_le_two ok.andE₁.andE₁) hL hH pos den
    laws.andE₁ laws.andE₂.andE₁ laws.andE₂.andE₂ ?_ ?_ charge loss test
  · have bit := Common.sg_of_one_le (Common.one_le_monus_of_lt _ _ (Common.lt_succ_of_le small))
    ipra_rw [bit,one_mul]
    refine le_congr (.eqRefl _) ?_ (le_refl _)
    ipra_ring
  · unfold activeCount
    refine le_congr (.eqRefl _) ?_ (le_refl _)
    ipra_ring

#print axioms threshold_le

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.PrimeStage
