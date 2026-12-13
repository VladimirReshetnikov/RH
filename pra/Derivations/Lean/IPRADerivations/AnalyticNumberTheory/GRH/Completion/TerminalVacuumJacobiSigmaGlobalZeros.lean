import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaHorizontalExcludes

/-! All zeros of the normalized Jacobi sigma on arbitrary signed meshes are lattice points, with explicit signed quotient witnesses. -/

set_option autoImplicit false
set_option maxHeartbeats 185000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaGlobalZeros

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (remainder quotient)
open TerminalVacuumJacobiSigmaDoubleClock (times)
open TerminalVacuumJacobiSigmaDyadicRemainder (multiple)
open TerminalVacuumJacobiSigmaBandSelection (exponent)
open TerminalVacuumJacobiSigmaLatticeZero (vanishes)
open TerminalVacuumJacobiSigmaDyadicTest (lattice zero_at)
open TerminalVacuumJacobiSigmaLatticeDistance (atPoint)
open TerminalVacuumJacobiSigmaVerticalRows (remaining)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem only (B d H : PTm n) (a b : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (hz : Γ ⊢[PRAAx] vanishes B d H a b) :
    Γ ⊢[PRAAx] lattice B a b := by
  let i := exponent (two*B) a
  refine .orE (remaining B d H a b hB hd hz) Prf.hyp0 ?_
  exact .botE _ ((TerminalVacuumJacobiSigmaHorizontalExcludes.excludes
    B d (times i a) (times i b) hB.wk hd.wk Prf.hyp0.andE₂.andE₁ Prf.hyp0.andE₁).impE
      Prf.hyp0.andE₂.andE₂)

theorem classify (B d H : PTm n) (a b : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] Fm.iff (vanishes B d H a b) (lattice B a b) :=
  .andI (.impI (only B d H a b hB.wk hd.wk Prf.hyp0))
    (.impI (zero_at B d H a b hB.wk hd.wk Prf.hyp0))

theorem locate (B d H : PTm n) (a b : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (hz : Γ ⊢[PRAAx] vanishes B d H a b) :
    Γ ⊢[PRAAx] atPoint B a b (quotient a (two*B)) (quotient b (two*B)) := by
  have h := only B d H a b hB hd hz
  have hN := Common.one_le_mul _ _ Common.one_le_two hB
  exact .andI (multiple _ a hN h.andE₁) (multiple _ b hN h.andE₂)

def law (B d H : PTm n) (a b : ZT n) :=
  (le one B ⋏ le (num 5) d) ⟶ Fm.iff (vanishes B d H a b) (lattice B a b) ⋏
    (vanishes B d H a b ⟶ atPoint B a b (quotient a (two*B)) (quotient b (two*B)))

theorem result (B d H : PTm n) (a b : ZT n) : Γ ⊢[PRAAx] law B d H a b :=
  .impI (.andI (classify B d H a b Prf.hyp0.andE₁ Prf.hyp0.andE₂)
    (.impI (locate B d H a b Prf.hyp1.andE₁ Prf.hyp1.andE₂ Prf.hyp0)))

theorem zeros_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 7
    (law (var 0) (var 1) (var 2) ⟨var 3,var 4⟩ ⟨var 5,var 6⟩) :=
  closeUniv 7 (result _ _ _ _ _)

#print axioms only
#print axioms classify
#print axioms locate
#print axioms result
#print axioms zeros_closed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaGlobalZeros
