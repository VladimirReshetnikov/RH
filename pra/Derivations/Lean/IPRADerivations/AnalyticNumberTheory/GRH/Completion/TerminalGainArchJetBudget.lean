import IPRADerivations.AnalyticNumberTheory.PrimeNumberTheorem.Moduli.HarmonicWeightedFactorial
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGainArchFactorial
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGainArchLevelReadback
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGainArchLoss

/-! The cofinal near rank and weight base pay the entire Stirling
error of the source jet length. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainArchJetBudget

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderHarmonicBound (logNum)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open TerminalGainCofinalSource (data geometry)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem paid (x m b M L : PTm n)
    (hx : Γ ⊢[PRAAx] le one x) (small : Γ ⊢[PRAAx] le x b)
    (wide : Γ ⊢[PRAAx] le (pw two (num 34)) b)
    (rank : Γ ⊢[PRAAx] le (m*m) (num 4*x))
    (hM : Γ ⊢[PRAAx] le (x*b) M) (hL : Γ ⊢[PRAAx] le (M*fact (x*b)) L) :
    let a := x*b
    let F := fact L
    Γ ⊢[PRAAx] le (m*(logNum M F (fact a)+a*F))
      (m*a*logNum M F a+a*logNum M F b) :=
  HarmonicLogFactorial.weighted_upper x m b M L hx small wide rank hM hL

variable {Δ : List (Fm PTm 1)}

/-- At the original cofinal jet length the rank-weighted logarithm
of the factorial is bounded using the actual weight base. -/
theorem cofinal (s : Inputs) (x t B P M L : PTm 1)
    (srcF : Δ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Δ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Δ ⊢[PRAAx] le (cutoffWithPlaces s t) x) (hB : Δ ⊢[PRAAx] le one B)
    (hM : Δ ⊢[PRAAx] le (x*(data s x t B P).base) M)
    (hL : Δ ⊢[PRAAx] le (M*fact (x*(data s x t B P).base)) L) :
    let z := data s x t B P
    let a := x*z.base
    let F := fact L
    Δ ⊢[PRAAx] le (z.lifts*(logNum M F (fact a)+a*F))
      (z.lifts*a*logNum M F a+a*logNum M F z.base) := by
  intro z a F
  ipra_rcases geometry s x t B P srcF srcG large hB as ⟨hx₄,_,rank,_,big,_,wide,_⟩
  have hx := le_trans (Common.one_le_succ (num 3)) hx₄
  have xLe := le_trans (le_base_pw (Common.one_le_succ (num 123))) big
  exact paid x z.lifts z.base M L hx xLe wide rank hM hL

#print axioms cofinal

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainArchJetBudget
