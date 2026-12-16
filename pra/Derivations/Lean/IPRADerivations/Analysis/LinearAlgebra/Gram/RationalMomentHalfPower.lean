import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalMomentMinor

/-! # One norm estimate for the two open-cell rates -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadLinkConditions (tests)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadLinkFilling (bessel)
open RationalSymmetricFactorization (symmetric positivePivots)
open RationalBlockTriangular (matAdd)
open RationalMatrixAlgebra (matEq)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace MomentParameters

variable {s : MomentParameters n} {H Z A E : PTm n}

open RationalEnergyComparison (transfer_bound)

def halfPower (s : MomentParameters n) := pw s.b (quo s.k two*s.f)

theorem square_half (even : Γ ⊢[PRAAx] s.k ≐ two*quo s.k two) :
    Γ ⊢[PRAAx] pw s.halfPower two ≐ pw s.b (s.k*s.f) := by
  unfold halfPower
  ipra_pow_eq with [even]

/-- Use the same price for the full matrix on either mask. The factor
four allows separate estimates for a main term and an error. -/
def openNorm (s : MomentParameters n) (x : Cut n) (H Z : PTm n) :=
  RationalMatrixFamilies.PairData.sizeTest H Z s.m s.P
    (pw (pw s.level (two*x.rank*s.f)*x.maximum s.N s.f) s.k)
    s.divisor (num 4*s.halfPower) (s.cost*s.amount*pw x.index s.k)

private theorem change_rate {x : Cut n} {r : PairRow n} {v Y : PTm n}
    (pos : Γ ⊢[PRAAx] le one v)
    (price : Γ ⊢[PRAAx] le (num 4*(v*(s.halfPower*s.amount))) (pw s.b (s.k*s.f)*(Y*s.divisor)))
    (h : Γ ⊢[PRAAx] s.openNorm x H Z) :
    Γ ⊢[PRAAx] (s.atLevel r).localSize x H Z s.m s.P v (pw s.b (s.k*s.f)) (s.cost*Y) := by
  let G := pw (pw s.level (two*x.rank*s.f)*x.maximum s.N s.f) s.k
  have pg := OrderTactics.one_le_of_mul_right (le_congr (.eqRefl _)
    (mul_assoc s.divisor s.P G) h.andE₁)
  refine .andI (le_congr (.eqRefl _) (mul_assoc v s.P G).eqSymm
    (Common.one_le_mul _ _ pos pg)) (transfer_bound h.andE₁ h.andE₂ ?_)
  change Γ ⊢[PRAAx] le (v*s.P*G*(num 4*s.halfPower*(s.cost*s.amount*pw x.index s.k)))
    (pw s.b (s.k*s.f)*(s.cost*Y*pw x.index s.k)*(s.divisor*s.P*G))
  exact le_congr (by ipra_ring) (by ipra_ring)
    (mul_le_mul_left (s.P*G*s.cost*pw x.index s.k) price)

theorem rates_of_openNorm (r : PairRow n) {x : Cut n}
    (h : Γ ⊢[PRAAx] s.ready H)
    (ok : Γ ⊢[PRAAx] s.openNorm x H Z) :
    let a := s.atLevel r
    Γ ⊢[PRAAx] (neg (a.rank ≐ zero) ⟶ s.mixed a x H Z) ⋏ s.diagonal a x H Z := by
  intro a
  unfold ready clocks bounds at h
  ipra_rcases h as ⟨_,_,⟨arith,par,hk,even,_⟩,budget,_,_,hl,_,_,_,price⟩
  have hb := le_trans Common.one_le_two par.andE₁
  have base := le_trans (by ipra_pow_le : Γ ⊢[PRAAx] le (num 16) (pw two (num 32))) arith.andE₁.andE₁
  have ht : Γ ⊢[PRAAx] le one (succ s.ρ) := Common.one_le_succ _
  have big := le_trans (le_congr (Common.mul_one_right _) (.eqRefl _)
    (mul_le_mul_left (num 32000) (pw_one_le ht (num 9)))) hk
  have dim : Γ ⊢[PRAAx] le (num 3) (s.k*s.f) :=
    le_congr (Common.mul_one_right _) (.eqRefl _)
      (Common.mul_le_mul (le_trans (by ipra_le!) big) par.andE₂.andE₂.andE₁)
  have hv : Γ ⊢[PRAAx] le one s.divisor := budget.andE₁
  have scale : Γ ⊢[PRAAx] le (pw (s.halfPower*s.amount*s.divisor) two)
      (pw s.b (s.k*s.f)*pw (s.divisor*s.amount) two) := by
    exact le_congr (by ipra_pow_eq) (congrMul (square_half even) (.eqRefl _))
      (le_refl (pw s.halfPower two * pw (s.divisor*s.amount) two))
  have costs := Frame.both base dim hv scale budget.andE₂.andE₁
  have main := change_rate (r := r) hv costs.andE₁ ok
  exact .andI (.impI (a.positive_rank_size x hb.wk Prf.hyp0 price.wk main.wk))
    (change_rate hl costs.andE₂ ok)

#print axioms rates_of_openNorm

end MomentParameters

end LeanProofs.IPRA.Analysis.PairedDiscriminants
