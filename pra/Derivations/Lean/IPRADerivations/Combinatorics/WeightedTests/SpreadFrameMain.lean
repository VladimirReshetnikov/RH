import IPRADerivations.Combinatorics.WeightedTests.SpreadFrameComparison
import IPRADerivations.Combinatorics.WeightedTests.SpreadFrameLoss
import IPRADerivations.Combinatorics.WeightedTests.SpreadFrameCounts

/-! # The frame estimate for pairs in the same class

Here the benchmark is the main moment. Use the forward mass
comparison and the ordinary cardinality bounds to pay for the
frame expression within a third of the exponent k f. -/

set_option autoImplicit false
set_option maxHeartbeats 610000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Frame

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open SpreadLinkConditions (tests)
open SpreadLinkRatio (lifts)
open SpreadLinkReserve (reserve)
open SpreadBesselFactorials (series)
open SpreadNeighborRankWeights.Program (cardinalities numerator)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {G d L B C N k f ρ W X J b w H u P Q q r : PTm n}

theorem main_bound (arith : Γ ⊢[PRAAx] tests b q r N k f ρ w u H P Q)
    (hp : Γ ⊢[PRAAx] le one P) (hq : Γ ⊢[PRAAx] le Q (num 16*P))
    (hw : Γ ⊢[PRAAx] le one W)
    (forward : Γ ⊢[PRAAx] SpreadLinkRatio.volume P Q k f ρ (X*reserve f (lifts ρ)) J
      (series k (pred (lifts ρ))))
    (card : Γ ⊢[PRAAx] cardinalities G d L k N f ρ B C X (numerator b w H u k f ρ J) W) :
    Γ ⊢[PRAAx] le (L*amount B d C N P Q b k f ρ)
      (pw b (quo (k*f) (num 3))*(divisor P Q b w H u k f ρ*(G*(d*d)))) := by
  unfold tests at arith
  ipra_rcases arith as ⟨bounds,_,pos,cap,_,hk,_,_,_,_⟩
  unfold SpreadLinkFilling.range at bounds
  ipra_rcases bounds as ⟨hb,_,width,hf,hn,_,_⟩
  have rev := volume P Q b k f ρ hp hq width hf hb
  have h := compare_volumes hp pos cap (SpreadBesselFactorials.positive _ _) forward rev.andE₁
  exact le_trans (compare_counts hw hn hk card h)
    (mul_le_mul_right _ (loss_bound hb width hf))

#print axioms main_bound

end LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Frame
