import IPRADerivations.Combinatorics.WeightedTests.SpreadOpenCounts

/-! # Cancel the level and the weighted frame scales

The squared inverse covolume is (W L / (U K))² times the scalar
c/e, where L/K is the weighted product of the frame scales, W the
level power and U the unipotent order. No division of terms is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 12500

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Frame

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open SpreadLinkRatio (unipotent lifts)
open SpreadNeighborRankWeights.Program (factorials numerator)
open SpreadBesselDegree (product)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable {M f ρ k j P B m C b a g w h u c e y : PTm n}
variable {G H d K L : PTm 2}

def reduced (G H c e a g b w h u k f ρ : PTm n) :=
  le (pw (H*divisor a g b w h u k f ρ*c) (num 4))
    (pw b (k*f)*pw (G*factorials k f ρ*numProd a g b k f ρ*e) (num 4))

ipra_subst reduced [subst_divisor,SpreadNeighborRankWeights.Program.subst_factorials,subst_numProd]

def covolTop (W L c : PTm n) := pw (W*L) two*c
def covolBottom (U K e : PTm n) := pw (U*K) two*e

ipra_subst covolTop
ipra_subst covolBottom

theorem normalize_covolume
    (hm : Γ ⊢[PRAAx] le one M) (hj : Γ ⊢[PRAAx] le j ρ)
    (hd : Γ ⊢[PRAAx] le (ap2 (prodF d) f y) C)
    (hp : Γ ⊢[PRAAx] le (P*C) (B*unipotent M f ρ k*m))
    (scalar : Γ ⊢[PRAAx] reduced (ap2 (prodF G) f y) (ap2 (prodF H) f y)
      c e a g b w h u k f ρ) (N : PTm n) :
    let W := pw N (k*f)
    let t := covolTop W (ap2 (prodF L) f y) c
    let z := covolBottom (unipotent M f ρ k) (ap2 (prodF K) f y) e
    Γ ⊢[PRAAx] normalization G H d K L y f k b t z P M j (divisor a g b w h u k f ρ) W
      (amount B m C N a g b k f ρ) := by
  intro W t z
  unfold reduced at scalar
  let shared := pw (ap2 (prodF K) f y) two*pw (W*ap2 (prodF L) f y) two
  have count := open_counts hm hj hd hp
  have cost := Common.mul_le_mul scalar (pw_le_pw (num 4) (mul_le_mul_left shared count))
  dsimp only [normalization,t,z,covolTop,covolBottom,amount,frameCost,W]
  unfold shared W at cost
  exact le_congr (by ipra_pow_eq) (by ipra_pow_eq) cost

#print axioms normalize_covolume

end LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Frame
