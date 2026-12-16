import IPRADerivations.Combinatorics.WeightedTests.SpreadFrameRatio
import IPRADerivations.Combinatorics.WeightedTests.SpreadFrameFactors

/-! # The mixed moment bound with computed frame factors

The common class factor is B d. It occurs in the frame numerator
and in the identity term. The denominator is the product of the
frame denominator and the Bessel degree numerator. -/

set_option autoImplicit false
set_option maxHeartbeats 730000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Frame

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open SpreadLinkRoot (weights)
open SpreadLinkRatio (lifts places combined unipotent scale)
open SpreadLinkConditions (tests)
open SpreadLinkFilling (bessel)
open SpreadNeighborRankWeights.Program (numerator)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {N b q r k f ρ w u H P Q : PTm n}

def loss (k f ρ : PTm n) := f*(two*ρ+one+quo k (num 8))

def amount (B d C N P Q b k f ρ : PTm n) :=
  frameCost (B*d) N k f ρ C (numProd P Q b k f ρ)

def divisor (P Q b w H u k f ρ : PTm n) :=
  numerator b w H u k f ρ (denProd P Q b k f ρ)

ipra_subst loss
ipra_subst amount
ipra_subst divisor [SpreadNeighborRankWeights.Program.subst_numerator]

theorem divisor_positive (arith : Γ ⊢[PRAAx] tests b q r N k f ρ w u H P Q)
    (hp : Γ ⊢[PRAAx] le one P) (hH : Γ ⊢[PRAAx] le k H) :
    Γ ⊢[PRAAx] le one (divisor P Q b w H u k f ρ) := by
  unfold tests at arith
  ipra_rcases arith as ⟨_,_,_,_,_,hk,hw,wb,_,_⟩
  have ha : Γ ⊢[PRAAx] le one (weights b w u f) :=
    Common.one_le_mul _ _ (pw_one_le (le_trans hw wb) _) (pw_one_le hw _)
  exact Common.one_le_mul _ _ (positive _ _ _ _ _ _ hp)
    (le_trans (pw_one_le ha _) (bessel_product_lower _ _ _ _ _ _ _ hk hH))

theorem bound (B d C : PTm n) (arith : Γ ⊢[PRAAx] tests b q r N k f ρ w u H P Q)
    (hp : Γ ⊢[PRAAx] le one P) (hq : Γ ⊢[PRAAx] le Q (num 16*P))
    (hH : Γ ⊢[PRAAx] le k H)
    (cap : Γ ⊢[PRAAx] le
      (pw N (two*f)*pw b (num 14*f)*pw (combined one Q ρ f) two)
      (pw (pw (q*r) (places ρ f)*combined (weights b w u f) P ρ f) two))
    (price : Γ ⊢[PRAAx] le (num 4*(loss k f ρ + lifts ρ * f)) (num 3*(k*f)) ⟶
      le (scale k f C * pw b (loss k f ρ + lifts ρ * f)) (pw b (two*(k*f)))) :
    let v := divisor P Q b w H u k f ρ
    Γ ⊢[PRAAx] le one v ⋏ le (pw (pw b (num 5)) (k*f)*amount B d C N P Q b k f ρ)
      (pw (q*r) (k*f)*(v*(bessel q r k f ρ B*d))) := by
  intro v
  have hw := arith.andE₁.andE₂.andE₂.andE₁
  have hf := arith.andE₁.andE₂.andE₂.andE₂.andE₁
  have vol := volume P Q b k f ρ hp hq hw hf arith.andE₁.andE₁
  have paid := price.impE (reverse_room hw vol.andE₂)
  refine .andI (divisor_positive arith hp hH) ?_
  exact le_congr (.eqRefl _) (by unfold bessel v divisor; ipra_ring)
    (frame_ratio (B*d) arith hH cap paid vol.andE₁)

#print axioms divisor_positive
#print axioms bound

end LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Frame
