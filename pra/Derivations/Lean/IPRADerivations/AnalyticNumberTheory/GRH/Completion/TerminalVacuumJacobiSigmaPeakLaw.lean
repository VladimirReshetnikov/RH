import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaPeakCancel
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaPeakJacobi

/-! The actual normalized sigma names at a pair of half-period translates never vanish together. All signed grid points are covered. -/

set_option autoImplicit false
set_option maxHeartbeats 470000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaPeakLaw

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (decode)
open GaussianNameEquivalence (cross_trans)
open TerminalVacuumJacobiSigmaCoordinates (halfAddress)
open TerminalVacuumJacobiSigmaHalfTwisted (halfPoint)
open TerminalVacuumJacobiSigmaLatticeZero (vanishes)
open TerminalVacuumJacobiSigmaPeakCancel (cancel)
open TerminalVacuumJacobiSigmaPeakJacobi (jacobi_separation)
open TerminalVacuumJacobiSigmaSignedCongr (sigma_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem sigma_separation (B d H : PTm n) (a b : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] neg (vanishes B d H a b ⋏ vanishes B d H (a+halfPoint B) b) := by
  refine .impI ?_
  let x := a+halfPoint B
  let A := vanishes B d H a b ⋏ vanishes B d H x b
  have h : A :: Γ ⊢[PRAAx] A := Prf.hyp0
  have same := sigma_congr B d H (halfAddress B x) b a b hB hd
    (by ipra_lc [halfAddress,x,halfPoint]) (by ipra_lc)
  have second := cross_trans _ _ _ _ _ _ same.wk h.andE₁
  exact (jacobi_separation B d zero zero (halfAddress B x) b hB.wk hd.wk).impE
    (.andI (cancel B d H x b hB.wk hd.wk h.andE₂)
      (cancel B d H (halfAddress B x) b hB.wk hd.wk second))

def statement (B d H : PTm n) (a b : ZT n) :=
  (le one B ⋏ le (num 5) d) ⟶ neg (vanishes B d H a b ⋏ vanishes B d H (a+halfPoint B) b)

theorem sigma_law (B d H : PTm n) (a b : ZT n) : Γ ⊢[PRAAx] statement B d H a b :=
  .impI (sigma_separation B d H a b Prf.hyp0.andE₁ Prf.hyp0.andE₂)

theorem sigma_law_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 5
    (statement (var 0) (var 1) (var 2) (decode (var 3)) (decode (var 4))) :=
  closeUniv 5 (sigma_law _ _ _ _ _)

#print axioms sigma_separation
#print axioms sigma_law
#print axioms sigma_law_closed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaPeakLaw
