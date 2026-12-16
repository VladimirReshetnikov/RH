import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalMomentOpenPrice

/-! # Derive the common bound from a principal matrix and a cutoff error -/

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

open RationalMatrixFamilies (PairData)
open LeanProofs.IPRA.Foundations.DemandClosure (maximum_le maximum_left)

theorem openNorm_of_sum {U V : PTm n} {x : Cut n} {r : PairRow n}
    (h : Γ ⊢[PRAAx] s.ready H)
    (hi : Γ ⊢[PRAAx] le one x.index)
    (large : Γ ⊢[PRAAx] lt (pw s.N s.f*x.minor) x.term)
    (sum : Γ ⊢[PRAAx] matEq (matAdd A E s.m s.m) Z s.m s.m)
    (hj : Γ ⊢[PRAAx] le x.rank (succ s.ρ))
    (cap : Γ ⊢[PRAAx] le x.term (pw s.b (num 270*pw (succ s.ρ) two*s.f)))
    (hd : Γ ⊢[PRAAx] le one V)
    (main : Γ ⊢[PRAAx] (s.atLevel r).principal x H s.m A (succ s.ρ) U V)
    (tail : Γ ⊢[PRAAx] (s.atLevel r).error H s.m E s.b)
    (scale : Γ ⊢[PRAAx] le (pw (U*s.P*Frame.levelPower s.level x.rank s.f s.k*s.divisor) two)
      (pw s.b (s.k*s.f)*pw (V*s.cost*s.amount) two)) :
    Γ ⊢[PRAAx] s.openNorm x H Z := by
  unfold ready clocks bounds at h
  ipra_rcases h as ⟨sh,ph,⟨arith,par,hk,even,_⟩,budget,hc,hp,_,count,_⟩
  have hb := le_trans Common.one_le_two par.andE₁
  have hm := le_trans (pw_one_le hb _) par.andE₂.andE₂.andE₂.andE₁
  have order := arith.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
  have hx := le_trans (Common.one_le_succ _) large
  have top : Γ ⊢[PRAAx] x.maximum s.N s.f ≐ x.term :=
    le_antisymm (maximum_le (le_refl _) (le_of_lt large)) (maximum_left _ _)
  have room := pw_le_pw_exp (Common.one_le_succ s.ρ)
    (by ipra_le! : Γ ⊢[PRAAx] le (num 3) (num 9))
  have cube : Γ ⊢[PRAAx] le (pw (succ s.ρ) (num 3)) s.k := by ipra_le! with [room,hk]
  have cost := le_trans (mul_le_mul_left s.divisor
    (le_trans (le_congr (Common.mul_one_right _) (.eqRefl _) (mul_le_mul_left s.P hc)) count))
    budget.andE₂.andE₂
  unfold openNorm
  ipra_rw [top] using [PairData.subst_sizeTest]
  exact PairData.separate_costs sh ph sum
    (Common.one_le_mul _ _ (Common.one_le_mul _ _ budget.andE₁ hp)
      (pw_one_le (Common.one_le_mul _ _ (pw_one_le hm _) hx) _))
    (Common.one_le_mul _ _ hd (pw_one_le hx _)) (pw_one_le (pw_one_le hb _) two)
    main tail (principal_price x even order hx hi scale)
    (error_price x.index hb hi (Frame.open_gauge par cube hj cap) cost)

#print axioms openNorm_of_sum

end MomentParameters

end LeanProofs.IPRA.Analysis.PairedDiscriminants
