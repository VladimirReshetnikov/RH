import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.FrameChartMass
import IPRADerivations.Foundations.BoundedSumSearch

/-! # A vector witnessing a nonzero chart entry -/

set_option autoImplicit false
set_option maxHeartbeats 520000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports
open LeanProofs.IPRA.Foundations.BoundedReflection (wit wit_of_sum_ne_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {g : PTm 2} {p t y l Z : PTm n}

def chartWitness (g : PTm 2) (p t y l : PTm n) := wit (destinationBit g) (pw p t) (pairT y l)

ipra_subst chartWitness [wit,Search.mu]

theorem destinationBit_support (hit : Γ ⊢[PRAAx] neg (inst2 (destinationBit g) Z (pairT y l) ≐ zero)) :
    Γ ⊢[PRAAx] neg (Z ≐ zero) ⋏ inst2 g Z y ≐ l := by
  have nz : Γ ⊢[PRAAx] neg (Z ≐ zero) :=
    .impI (hit.wk.impE ((congrInst2 _ Prf.hyp0 (.eqRefl _)).eqTrans (destinationBit_zero _ _ _)))
  refine .andI nz (.orE (Common.eqb_zero_or_one (inst2 g Z y) l) ?_ (Common.eq_of_eqb Prf.hyp0))
  exact .botE _ (hit.wk.impE ((destinationBit_nonzero g y l nz.wk).eqTrans Prf.hyp0))

theorem chartWitness_spec
    (hit : Γ ⊢[PRAAx] neg (inst2 (chartRow g) l (chartData p t y) ≐ zero)) :
    let v := chartWitness g p t y l
    Γ ⊢[PRAAx] lt v (pw p t) ⋏ neg (v ≐ zero) ⋏ inst2 g v y ≐ l := by
  have h : Γ ⊢[PRAAx] neg (chartCount g p t y l ≐ zero) :=
    .impI (hit.wk.impE ((chartRow_at _ _ _ _ _).eqTrans Prf.hyp0))
  have a := wit_of_sum_ne_zero (destinationBit g) h
  exact .andI a.andE₁ (destinationBit_support a.andE₂)

#print axioms destinationBit_support
#print axioms chartWitness_spec

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
