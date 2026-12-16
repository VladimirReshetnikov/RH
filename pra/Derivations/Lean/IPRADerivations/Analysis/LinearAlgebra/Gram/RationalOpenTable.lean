import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalOpenMoments
import IPRADerivations.Combinatorics.WeightedTests.SpreadOpenOrder
import IPRADerivations.Combinatorics.WeightedTests.SpreadOpenBudgets

/-! # Open-cell size tests with the computed place table and frame amounts

The arithmetic of the dimension proof supplies both transfers of
scale. The pairing input concerns the original product of the local
constants before estimating the frame factors or changing moments. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 11500

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.PairRow

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers
open LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Frame (PlaceTable columnDen columnNum)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadLinkConditions (tests)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadLinkFilling (bessel)
open RationalSymmetricFactorization (symmetric positivePivots)
open RationalBlockTriangular (matAdd)
open RationalMatrixAlgebra (matEq)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {H m A E Z P b ρ c e y R L q p w u h a g B C : PTm n}

theorem open_table (r : PairRow n) (x : Cut n) (s : PlaceTable)
    (sh : Γ ⊢[PRAAx] symmetric H m) (ph : Γ ⊢[PRAAx] positivePivots H m)
    (sum : Γ ⊢[PRAAx] matEq (matAdd A E m m) Z m m)
    (arith : Γ ⊢[PRAAx] tests b q p r.N r.k r.f ρ w u h a g)
    (budget : Γ ⊢[PRAAx] Frame.budgets R m L b q p r.N r.k r.f ρ w u h a g B C)
    (par : Γ ⊢[PRAAx] Gauges.parameters b r.M r.N (succ ρ) r.f)
    (hk : Γ ⊢[PRAAx] le (num 32000*pw (succ ρ) (num 9)) r.k)
    (hj : Γ ⊢[PRAAx] le x.rank (succ ρ))
    (cap : Γ ⊢[PRAAx] le x.term (pw b (num 270*pw (succ ρ) two*r.f)))
    (hi : Γ ⊢[PRAAx] le one x.index)
    (large : Γ ⊢[PRAAx] lt (pw r.N r.f*x.minor) x.term)
    (hp : Γ ⊢[PRAAx] le one P) (hl : Γ ⊢[PRAAx] le one L) (he : Γ ⊢[PRAAx] le one e)
    (count : Γ ⊢[PRAAx] le P (bessel q p r.k r.f ρ B*m))
    (read : Γ ⊢[PRAAx] s.matchesAt y ρ r.k r.N b) (inputs : Γ ⊢[PRAAx] s.inputs r.f y)
    (main : Γ ⊢[PRAAx] r.principal x H m A (succ ρ)
      (ap2 (prodF s.top) r.f y*c) (ap2 (prodF s.bottom) r.f y*e))
    (tail : Γ ⊢[PRAAx] r.error H m E b) :
    let v := Frame.divisor a g b w h u r.k r.f ρ
    let W := pw r.N (r.k*r.f)
    let X := Frame.amount B m C r.N a g b r.k r.f ρ
    (Γ ⊢[PRAAx] Frame.normalization s.degree s.unit s.count (s.frame columnDen) (s.frame columnNum)
      y r.f r.k b c e P r.M x.rank v W X) →
    (Γ ⊢[PRAAx] r.localSize x H Z m P v (pw b (r.k*r.f)) (W*X) ⋏
      r.localSize x H Z m P L (pw b (r.k*r.f)) (W*(R*(m*m)))) := by
  intro v W X volume
  have hn := le_trans Common.one_le_two arith.andE₁.andE₂.andE₂.andE₂.andE₂.andE₁
  have order := arith.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
  have rows := s.evaluate (le_trans Common.one_le_two par.andE₁) order hn
    par.andE₂.andE₂.andE₂.andE₂.andE₂ read inputs
  ipra_rcases rows as ⟨pos,deg,frame,places⟩
  exact r.open_moments x sh ph sum par hk hj cap hi large hp budget.andE₁ arith.andE₁.andE₁ hl
    (Common.one_le_mul _ _ pos he) deg frame main tail places volume budget.andE₂.andE₁
    (le_trans (mul_le_mul_left v count) budget.andE₂.andE₂)

#print axioms open_table

end LeanProofs.IPRA.Analysis.PairedDiscriminants.PairRow
