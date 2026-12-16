import IPRADerivations.Combinatorics.WeightedTests.SpreadReverseMass
import IPRADerivations.Combinatorics.WeightedTests.SpreadBesselLower
import IPRADerivations.Combinatorics.WeightedTests.SpreadUpperMoment
import IPRADerivations.Combinatorics.WeightedTests.SpreadLinkRescale

/-! # Upper moment ratio from the two rank totals

Use the same clearing denominator and factorial product as in the
lower dimension estimate. The bounds on source and target counts
now go in the opposite directions. -/

set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 8600

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open SpreadBesselFactorials (series positive)
open SpreadLinkRoot (weights)
open SpreadLinkRatio (lifts places combined source scale)
open SpreadLinkFilling (bessel)
open SpreadLinkConditions (tests)
open SpreadNeighborRankWeights.Program (factorials numerator payment)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {G d L B C X J W N b q r k f ρ w u H P Q t : PTm n}

def reverseCounts (G d L k N f ρ B C X Y W : PTm n) :=
  le one W ⋏ le (d*W) (B*source N k f C X) ⋏ le (G*Y) (L*(W*factorials k f ρ))

ipra_subst reverseCounts

theorem reverse_totals (hk : Γ ⊢[PRAAx] le one k) (hH : Γ ⊢[PRAAx] le k H)
    (ha : Γ ⊢[PRAAx] le (weights b w u f) (pw b f))
    (vol : Γ ⊢[PRAAx] reverseVolume P Q k f ρ X J (series k (pred (lifts ρ))) b t) :
    let S := factorials k f ρ
    let Y := numerator b w H u k f ρ J
    Γ ⊢[PRAAx] le (X*S * pw (combined (weights b w u f) P ρ f) k)
      (Y * pw (combined one Q ρ f) k * pw (fact (pred k)) f * pw b (t + lifts ρ * f)) := by
  intro S Y
  refine reverse_mass (F := series k (pred (lifts ρ))) (J := J*S) hk (positive _ _) ha ?_ ?_
  · unfold reverseVolume at vol ⊢
    exact le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_right S vol)
  · have split := SpreadBesselFactorials.split k (lifts ρ) hk (by unfold lifts; ipra_le!)
    have cost := mul_le_mul_left (J*S) (bessel_product_lower k (lifts ρ) b w H u f hk hH)
    ipra_rw [← split]
    unfold Y numerator
    exact le_congr (.eqRefl _) (by unfold S factorials; ipra_ring) cost

theorem ratio_of_totals (arith : Γ ⊢[PRAAx] tests b q r N k f ρ w u H P Q)
    (hH : Γ ⊢[PRAAx] le k H)
    (cap : Γ ⊢[PRAAx] le
      (pw N (two*f)*pw b (num 14*f)*pw (combined one Q ρ f) two)
      (pw (pw (q*r) (places ρ f)*combined (weights b w u f) P ρ f) two))
    (price : Γ ⊢[PRAAx] le (scale k f C * pw b (t + lifts ρ * f)) (pw b (two*(k*f))))
    (vol : Γ ⊢[PRAAx] reverseVolume P Q k f ρ X J (series k (pred (lifts ρ))) b t)
    (card : Γ ⊢[PRAAx] reverseCounts G d L k N f ρ B C X (numerator b w H u k f ρ J) W) :
    Γ ⊢[PRAAx] le (pw (pw b (num 5)) (k*f)*(G*(d*d)))
      (pw (q*r) (k*f)*(L*(bessel q r k f ρ B*d))) := by
  have hb := le_trans (pw_one_le Common.one_le_two _) arith.andE₁.andE₁
  have hm := le_trans (pw_one_le hb _) (SpreadLinkFilling.guards _ _ _ _ _ _ _
    arith.andE₁).andE₂.andE₂.andE₁
  have hq := Common.one_le_mul _ _ (pw_one_le (le_refl (Γ := Γ) one) (lifts ρ))
    (pw_one_le arith.andE₂.andE₂.andE₁ (places ρ f))
  have h := arith.andE₂.andE₂.andE₂.andE₂
  have mass := reverse_totals h.andE₂.andE₁ hH
    (le_congr (.eqRefl _) (Common.mul_one_right _) h.andE₁) vol
  have S := payment (Γ := Γ) k f ρ
  refine upper_ratio _ _ _ _ B _ _ _ _ _ _ _ _ _ _ _ _ _ hq hb hm cap mass price
    (Common.one_le_mul _ _ card.andE₁ S) (le_refl _) ?_ card.andE₂.andE₂
  unfold source
  have src := card.andE₂.andE₁
  unfold source at src
  exact le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_right (factorials k f ρ) src)

#print axioms reverse_totals
#print axioms ratio_of_totals

end LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers
