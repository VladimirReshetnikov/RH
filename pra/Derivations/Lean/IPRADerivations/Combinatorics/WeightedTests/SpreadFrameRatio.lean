import IPRADerivations.Combinatorics.WeightedTests.SpreadReverseTotals

/-! # A frame bound independent of the two genus masses

D is a shared factor, such as the reduced Levi order times the
class and coordinate counts. The numerator uses the full level
power. The denominator contains the degree numerator and the
denominator of the frame product. -/

set_option autoImplicit false
set_option maxHeartbeats 620000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open SpreadBesselFactorials (series)
open SpreadLinkRoot (weights)
open SpreadLinkRatio (lifts places combined unipotent scale)
open SpreadLinkConditions (tests)
open SpreadNeighborRankWeights.Program (factorials numerator)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {C X J N b q r k f ρ w u H P Q t : PTm n}

def frameCost (D N k f ρ C X : PTm n) := D*(pw (pw N k) f*C*(X*factorials k f ρ))

ipra_subst frameCost [SpreadNeighborRankWeights.Program.subst_factorials]

theorem frame_ratio (D : PTm n) (arith : Γ ⊢[PRAAx] tests b q r N k f ρ w u H P Q)
    (hH : Γ ⊢[PRAAx] le k H)
    (cap : Γ ⊢[PRAAx] le
      (pw N (two*f)*pw b (num 14*f)*pw (combined one Q ρ f) two)
      (pw (pw (q*r) (places ρ f)*combined (weights b w u f) P ρ f) two))
    (price : Γ ⊢[PRAAx] le (scale k f C * pw b (t + lifts ρ * f)) (pw b (two*(k*f))))
    (vol : Γ ⊢[PRAAx] reverseVolume P Q k f ρ X J (series k (pred (lifts ρ))) b t) :
    Γ ⊢[PRAAx] le (pw (pw b (num 5)) (k*f)*frameCost D N k f ρ C X)
      (pw (q*r) (k*f)*(numerator b w H u k f ρ J*(D*unipotent (q*r) f ρ k))) := by
  have hb := le_trans (pw_one_le Common.one_le_two _) arith.andE₁.andE₁
  have hm := le_trans (pw_one_le hb _) (SpreadLinkFilling.guards _ _ _ _ _ _ _
    arith.andE₁).andE₂.andE₂.andE₁
  have hq := Common.one_le_mul _ _ (pw_one_le (le_refl (Γ := Γ) one) (lifts ρ))
    (pw_one_le arith.andE₂.andE₂.andE₁ (places ρ f))
  have h := arith.andE₂.andE₂.andE₂.andE₂
  have mass := reverse_totals h.andE₂.andE₁ hH
    (le_congr (.eqRefl _) (Common.mul_one_right _) h.andE₁) vol
  have paid := full_upper_moment b (q*r) N k f ρ C _ _ _ _ _ hq hb hm cap mass price
  exact le_congr (by unfold frameCost; ipra_ring) (by ipra_ring) (mul_le_mul_left D paid)

#print axioms frame_ratio

end LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers
