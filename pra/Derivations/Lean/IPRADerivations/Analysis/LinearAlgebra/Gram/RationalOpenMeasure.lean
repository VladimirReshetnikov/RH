import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalOpenTable
import IPRADerivations.Combinatorics.WeightedTests.SpreadOpenMeasure

/-! # The open-cell estimate with the computed covolume

The rank in a level gauge is the cell rank truncated at ρ. Count
classes in the pair numerator and all coordinates in the dimension.
Both moment bounds now use the same computed principal constant. -/

set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 14500

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.PairRow

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers
open LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Frame (PlaceTable)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadLinkConditions (tests)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadLinkFilling (bessel)
open RationalSymmetricFactorization (symmetric positivePivots)
open RationalBlockTriangular (matAdd)
open RationalMatrixAlgebra (matEq)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {H m A E Z P b ρ z v J y R L q p w u h a g B C : PTm n}

theorem open_measure (r : PairRow n) (x : Cut n) (s : PlaceTable)
    (sh : Γ ⊢[PRAAx] symmetric H m) (ph : Γ ⊢[PRAAx] positivePivots H m)
    (sum : Γ ⊢[PRAAx] matEq (matAdd A E m m) Z m m)
    (arith : Γ ⊢[PRAAx] tests b q p r.N r.k r.f ρ w u h a g)
    (budget : Γ ⊢[PRAAx] Frame.budgets R m L b q p r.N r.k r.f ρ w u h a g B C)
    (par : Γ ⊢[PRAAx] Gauges.parameters b r.M r.N (succ ρ) r.f)
    (hk : Γ ⊢[PRAAx] le (num 32000*pw (succ ρ) (num 9)) r.k)
    (hj : Γ ⊢[PRAAx] le x.rank ρ)
    (cap : Γ ⊢[PRAAx] le x.term (pw b (num 270*pw (succ ρ) two*r.f)))
    (hi : Γ ⊢[PRAAx] le one x.index)
    (large : Γ ⊢[PRAAx] lt (pw r.N r.f*x.minor) x.term)
    (hp : Γ ⊢[PRAAx] le one P) (hl : Γ ⊢[PRAAx] le one L)
    (level : Γ ⊢[PRAAx] r.M ≐ q*p)
    (hv : Γ ⊢[PRAAx] le one v) (hz : Γ ⊢[PRAAx] le one z)
    (pi : Γ ⊢[PRAAx] le z (num 4*v)) (ha : Γ ⊢[PRAAx] le one a)
    (clock : Γ ⊢[PRAAx] le a (J*g)) (base : Γ ⊢[PRAAx] le (pw (num 8*r.k*J) (num 4)) b)
    (hc : Γ ⊢[PRAAx] le one C)
    (coord : Γ ⊢[PRAAx] le (ap2 (prodF s.count) r.f y) C)
    (count : Γ ⊢[PRAAx] le (P*C) (bessel q p r.k r.f ρ B*m))
    (degree : Γ ⊢[PRAAx] Frame.degreeBound (ap2 (prodF s.degree) r.f y)
      (ap2 (prodF s.unit) r.f y) z v b w h u r.k r.f ρ)
    (read : Γ ⊢[PRAAx] s.matchesAt y ρ r.k r.N b) (inputs : Γ ⊢[PRAAx] s.inputs r.f y)
    (main : Γ ⊢[PRAAx] r.principal x H m A (succ ρ)
      (ap2 (prodF s.top) r.f y*s.measureNum y r.N r.k r.f ρ v g)
      (ap2 (prodF s.bottom) r.f y*s.measureDen y r.M r.k r.f ρ z a))
    (tail : Γ ⊢[PRAAx] r.error H m E b) :
    let D := Frame.divisor a g b w h u r.k r.f ρ
    let W := pw r.N (r.k*r.f)
    let X := Frame.amount B m C r.N a g b r.k r.f ρ
    Γ ⊢[PRAAx] r.localSize x H Z m P D (pw b (r.k*r.f)) (W*X) ⋏
      r.localSize x H Z m P L (pw b (r.k*r.f)) (W*(R*(m*m))) := by
  intro D W X
  have hn := le_trans Common.one_le_two arith.andE₁.andE₂.andE₂.andE₂.andE₂.andE₁
  have order := arith.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
  have hm := le_trans (pw_one_le (le_trans Common.one_le_two par.andE₁) _)
    par.andE₂.andE₂.andE₂.andE₁
  have den := s.measure_positive r.k ρ hm
    (le_congr (.eqRefl _) read.andE₂.andE₂.andE₁.eqSymm hn) hz ha inputs
  have small : Γ ⊢[PRAAx] le P (bessel q p r.k r.f ρ B*m) :=
    le_trans (le_congr (Common.mul_one_right _) (.eqRefl _) (mul_le_mul_left P hc)) count
  refine r.open_table x s sh ph sum arith budget par hk (le_trans hj (by ipra_le!)) cap hi
    large hp hl den small read inputs main tail ?_
  refine s.measure r.N order hv pi clock base hm hj coord ?_ degree
  ipra_rw [level] using [LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadLinkRatio.subst_unipotent]
  exact count

#print axioms open_measure

end LeanProofs.IPRA.Analysis.PairedDiscriminants.PairRow
