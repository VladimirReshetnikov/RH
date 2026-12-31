import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicLevelCover
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryMovingClassCover

/-! # The ordinary class bound with computed principal transitions

The frame table suffices at any positive level within the bit
budget. In particular no extra inverse action table is required. -/

set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 62000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryMovingTrace

open_ipra
open LeanProofs.IPRA.Analysis
open CyclotomicFrame (classArgs levelCovered levelCount frameTable level_count level_cover)
open FinalLevelPlaceCount (fullCount)
open OrdinaryTwistParameter (coefficient coefficient_spec)
open PrimeRemainderAdmissibleConductor (conductor)
open TerminalLiftKernel.Program (traceEnergy traceRadius energy_radius trace_budget class_count classes)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def principalCover (Y L mask : PTm 2) (N d X U D K x i : PTm n) :=
  let P := conductor (num 18480) X
  let T := atLevel d X
  let b := traceRadius P d U
  let z := classArgs T.E T.C P U D x
  le (levelCount Y L mask N T.E T.C P U D b K x) (classes X) ⋏
    (frameTable Y L mask N T.E T.a T.C P U D (U*traceEnergy P d U) x ⟶
      lt i N ⟶ neg (inst2 mask i z ≐ zero) ⟶ levelCovered Y L mask N T.E T.a T.C P U D b K x i)

theorem principal_cover (Y L mask : PTm 2) (N d X U D K x i : PTm n)
    (res : Γ ⊢[PRAAx] rem d (num 18480) ≐ num 9239)
    (hx : Γ ⊢[PRAAx] le (num 62501) X) (hd : Γ ⊢[PRAAx] le d X)
    (hp : Γ ⊢[PRAAx] le one (conductor (num 18480) X))
    (hf : Γ ⊢[PRAAx] le (fullCount (num 18480) X) (pw X (num 12)))
    (hu : Γ ⊢[PRAAx] le U (pw X (num 7)))
    (hk : Γ ⊢[PRAAx] le one K ⋏ le K (pw two (pw X (num 3)))) :
    Γ ⊢[PRAAx] principalCover Y L mask N d X U D K x i := by
  let P := conductor (num 18480) X
  let T := atLevel d X
  let b := traceRadius P d U
  unfold principalCover
  refine .andI ?_ ?_
  · have budget := trace_budget X P U K d b hx hf hu hk.andE₂ hd (le_refl _)
    exact le_trans (level_count Y L mask N T.E T.C P U D b K x hk.andE₁) (class_count _ _ _ _ _ budget)
  ipra_enter [t,hi,ai] with [res,hp,hk]
  have c := coefficient_spec res
  have cap := energy_radius P d U (coefficient d) hp c.andE₂.andE₁ c.andE₂.andE₂.andE₁
  exact level_cover Y L mask N T.E T.a T.C P U D _ _ b K x i hk.andE₁ (trace_basis_at_level d X res)
    t (AnalyticNumberTheory.Order.phi_positive hp) (metric_weight d X) cap hi ai

#print axioms principal_cover

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryMovingTrace
