import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaLatticeIsolation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaPeriodCocycle

/-! Close the normalized sigma period and local zero laws under
all mesh, point and translation quantifiers in iPRA. -/

set_option autoImplicit false
set_option maxHeartbeats 320000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaLatticeLaw

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (decode)
open GaussianNameArithmetic (multiplyF multiplyData)
open GaussianNameEquivalence (crossEquivalent)
open GaussianNameReciprocal (apart)
open GaussianNameRingLaws (oneF)
open TerminalVacuumJacobiSigmaLatticeDistance (atPoint distance)
open TerminalVacuumJacobiSigmaLatticeInverse (target)
open TerminalVacuumJacobiSigmaLatticeIsolation (near anchor zero_iff punctured)
open TerminalVacuumJacobiSigmaLatticeZero (vanishes)
open TerminalVacuumJacobiSigmaNormalize (sigmaF sigma)
open TerminalVacuumJacobiSigmaPeriod (sigma_period sigma_return)
open TerminalVacuumJacobiSigmaPeriodFactor (multiplierF multiplier undo multiplier_unit)
open TerminalVacuumJacobiSigmaSimpleZero (simpleZero simple_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def periodLaw (B d H : PTm n) (a b u v : ZT n) :=
  let x := sigma B d H a b
  let y := target B d H a b u v
  let p := multiplier (two*B) d a b u v
  let q := undo (two*B) d a b u v
  crossEquivalent (multiplyF multiplierF sigmaF) sigmaF (multiplyData multiplierF sigmaF p x) y ⋏
    crossEquivalent (multiplyF multiplierF sigmaF) sigmaF (multiplyData multiplierF sigmaF q y) x ⋏
    crossEquivalent (multiplyF multiplierF multiplierF) oneF (multiplyData multiplierF multiplierF p q) zero

def isolationLaw (B d H : PTm n) (a b u v : ZT n) :=
  near B d H a b u v ⟶
    Fm.iff (vanishes B d H a b) (atPoint B a b u v) ⋏
    (le one (distance B a b u v) ⟶ apart sigmaF (anchor B d H a b u v) (sigma B d H a b))

theorem period_law (B d H : PTm n) (a b u v : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] periodLaw B d H a b u v :=
  .andI (sigma_period B d H a b u v hB hd) (.andI (sigma_return B d H a b u v hB hd)
    (multiplier_unit _ d a b u v (Common.one_le_mul _ _ Common.one_le_two hB) hd))

theorem isolation_law (B d H : PTm n) (a b u v : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d) (hH : Γ ⊢[PRAAx] le one H) :
    Γ ⊢[PRAAx] isolationLaw B d H a b u v :=
  .impI (.andI (zero_iff B d H a b u v hB.wk hd.wk hH.wk Prf.hyp0)
    (.impI (punctured B d H a b u v hB.wk.wk hd.wk.wk hH.wk.wk Prf.hyp1 Prf.hyp0)))

def statement (B d H : PTm n) (a b u v : ZT n) :=
  (le one B ⋏ le (num 5) d ⋏ le one H) ⟶
    simpleZero d H ⋏ periodLaw B d H a b u v ⋏ isolationLaw B d H a b u v

theorem lattice_law (B d H : PTm n) (a b u v : ZT n) : Γ ⊢[PRAAx] statement B d H a b u v := by
  refine .impI ?_
  have h : (le one B ⋏ le (num 5) d ⋏ le one H) :: Γ ⊢[PRAAx] le one B ⋏ le (num 5) d ⋏ le one H := Prf.hyp0
  exact .andI (simple_zero d H h.andE₂.andE₁ h.andE₂.andE₂)
    (.andI (period_law B d H a b u v h.andE₁ h.andE₂.andE₁)
      (isolation_law B d H a b u v h.andE₁ h.andE₂.andE₁ h.andE₂.andE₂))

theorem lattice_law_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 7
    (statement (var 0) (var 1) (var 2) (decode (var 3)) (decode (var 4)) (decode (var 5)) (decode (var 6))) :=
  closeUniv 7 (lattice_law _ _ _ _ _ _ _)

#print axioms period_law
#print axioms isolation_law
#print axioms lattice_law
#print axioms lattice_law_closed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaLatticeLaw
