import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaPeakLaw
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaPeakSquare

/-! The two actual degree-two sections σ(z)² and K(−1/2,z) have no common zero. This holds on every positive grid independently of the chart height. -/

set_option autoImplicit false
set_option maxHeartbeats 470000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaPeakBase

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (decode)
open TerminalVacuumJacobiSigmaHalfTwisted (halfPoint)
open TerminalVacuumJacobiSigmaKernelBase (base next_square)
open TerminalVacuumJacobiSigmaNormalize (sigmaF sigma sigma_name)
open TerminalVacuumJacobiSigmaPeakLaw (sigma_separation)
open TerminalVacuumJacobiSigmaPeakSquare (square_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem no_base (B d H : PTm n) (a b : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] neg (base B d H a b) := by
  refine .impI ?_
  have h : base B d H a b :: Γ ⊢[PRAAx] base B d H a b := Prf.hyp0
  have shifted := next_square B d H a b hB.wk hd.wk h
  exact (sigma_separation B d H a b hB.wk hd.wk).impE
    (.andI (square_zero sigmaF (sigma B d H a b) (sigma_name B d H a b hB.wk hd.wk) h.andE₁)
      (square_zero sigmaF (sigma B d H (a+halfPoint B) b)
        (sigma_name B d H (a+halfPoint B) b hB.wk hd.wk) shifted))

def statement (B d H : PTm n) (a b : ZT n) :=
  (le one B ⋏ le (num 5) d) ⟶ neg (base B d H a b)

theorem base_law (B d H : PTm n) (a b : ZT n) : Γ ⊢[PRAAx] statement B d H a b :=
  .impI (no_base B d H a b Prf.hyp0.andE₁ Prf.hyp0.andE₂)

theorem base_law_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 5
    (statement (var 0) (var 1) (var 2) (decode (var 3)) (decode (var 4))) :=
  closeUniv 5 (base_law _ _ _ _ _)

#print axioms no_base
#print axioms base_law
#print axioms base_law_closed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaPeakBase
