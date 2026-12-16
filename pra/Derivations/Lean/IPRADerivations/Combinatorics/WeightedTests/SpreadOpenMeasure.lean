import IPRADerivations.Combinatorics.WeightedTests.SpreadOpenDegree
import IPRADerivations.Combinatorics.WeightedTests.SpreadOpenOrder

/-! # The squared inverse covolume from the table of places

The column denominator is positive throughout. The two remaining
counts refer to coordinates and labelled classes, respectively. -/

set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 10700

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Frame

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open SpreadLinkRatio (unipotent lifts)
open SpreadNeighborRankWeights.Program (factorials numerator)
open SpreadBesselDegree (product)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace PlaceTable

variable {f y M N k ρ b z v a g R w h u B m C P j : PTm n}

def measureNum (s : PlaceTable) (y N k f ρ v g : PTm n) :=
  covolTop (pw N (k*f)) (ap2 (prodF (s.frame columnNum)) f y) (rootNum v g k f ρ)

def measureDen (s : PlaceTable) (y M k f ρ z a : PTm n) :=
  covolBottom (unipotent M f ρ k) (ap2 (prodF (s.frame columnDen)) f y) (rootDen z a k f ρ)

ipra_subst measureNum [subst_covolTop,subst_rootNum]
ipra_subst measureDen [subst_covolBottom,SpreadLinkRatio.subst_unipotent,subst_rootDen]

private theorem positive_columns (ρ M k t : PTm n) {D : PTm n}
    (hd : Γ ⊢[PRAAx] le one D) (hn : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] le one (weightedProduct columnDen columnShift (columnData ρ M D N) k t) := by
  unfold weightedProduct
  ipra_prod_pos [_hi] with [hd,hn] using [subst_columnData]
  ipra_rw [weightedColumn_at,columnDen_at]
  exact pw_one_le (Common.one_le_mul _ _ hn (pw_one_le hd _)) _

theorem measure_positive (s : PlaceTable) (k ρ : PTm n)
    (hm : Γ ⊢[PRAAx] le one M) (hn : Γ ⊢[PRAAx] le one (inst1 s.prime y))
    (hz : Γ ⊢[PRAAx] le one z) (ha : Γ ⊢[PRAAx] le one a)
    (data : Γ ⊢[PRAAx] s.inputs f y) :
    Γ ⊢[PRAAx] le one (s.measureDen y M k f ρ z a) := by
  have pos : Γ ⊢[PRAAx] le one (ap2 (prodF (s.frame columnDen)) f y) := by
    ipra_prod_pos [hi] with [hn] using [subst_inst1]
    rw [frame_at]
    exact positive_columns _ _ _ _ (data.allOpen.wk.impE hi).andE₁ hn
  have root := pw_one_le (Common.one_le_mul _ _ (pw_one_le Common.one_le_two ρ)
    (pw_one_le (Common.one_le_mul _ _ hz ha) (depth k ρ))) f
  have hu : Γ ⊢[PRAAx] le one (unipotent M f ρ k) := pw_one_le hm _
  exact Common.one_le_mul _ _ (pw_one_le (Common.one_le_mul _ _ hu pos) _) root

theorem measure (s : PlaceTable) (N : PTm n)
    (hk : Γ ⊢[PRAAx] le one k) (hv : Γ ⊢[PRAAx] le one v)
    (hz : Γ ⊢[PRAAx] le z (num 4*v)) (ha : Γ ⊢[PRAAx] le a (R*g))
    (hb : Γ ⊢[PRAAx] le (pw (num 8*k*R) (num 4)) b)
    (hm : Γ ⊢[PRAAx] le one M) (hj : Γ ⊢[PRAAx] le j ρ)
    (hd : Γ ⊢[PRAAx] le (ap2 (prodF s.count) f y) C)
    (hp : Γ ⊢[PRAAx] le (P*C) (B*unipotent M f ρ k*m))
    (deg : Γ ⊢[PRAAx] degreeBound (ap2 (prodF s.degree) f y) (ap2 (prodF s.unit) f y)
      z v b w h u k f ρ) :
    Γ ⊢[PRAAx] normalization s.degree s.unit s.count (s.frame columnDen) (s.frame columnNum)
      y f k b (s.measureNum y N k f ρ v g) (s.measureDen y M k f ρ z a) P M j
      (divisor a g b w h u k f ρ) (pw N (k*f)) (amount B m C N a g b k f ρ) :=
  normalize_covolume hm hj hd hp (reduce_degree hk hv hz ha hb deg) N

#print axioms measure_positive
#print axioms measure

end PlaceTable
end LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Frame
