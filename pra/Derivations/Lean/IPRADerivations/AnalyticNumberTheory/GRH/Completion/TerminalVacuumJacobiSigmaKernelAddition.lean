import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaKernelFour

/-! The unrestricted sigma addition formula and two-node interpolation law. Both points are arbitrary signed addresses, including the vanishing loci. -/

set_option autoImplicit false
set_option maxHeartbeats 165000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaKernelAddition

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianNameEquivalence (crossEquivalent cross_trans)
open TerminalVacuumJacobiSigmaHalfTwisted (halfPoint)
open TerminalVacuumJacobiSigmaKernel (kernelF kernel)
open TerminalVacuumJacobiSigmaKernelMatch (agrees)
open TerminalVacuumJacobiSigmaKernelInterpolate (linearF linear)
local notation "o" => ZT.ofNat zero

variable {n : ℕ} {Γ : List (Fm PTm n)}

def interpolation (B d H : PTm n) (a b r s : ZT n) :=
  crossEquivalent kernelF (linearF kernelF kernelF)
    (kernel B d H a b r s)
    (linear kernelF kernelF (kernel B d H o o r s)
      (kernel B d H (halfPoint B) o r s) B d H a b)

theorem addition (B d H : PTm n) (a b r s : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] agrees B d H a b r s :=
  TerminalVacuumJacobiSigmaKernelMinor.recover B d H a b r s hB hd
    (TerminalVacuumJacobiSigmaKernelFour.identity B d H a b r s (halfPoint B) o o o hB hd)

theorem interpolate (B d H : PTm n) (a b r s : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] interpolation B d H a b r s :=
  cross_trans _ _ _ _ _ _ (addition B d H a b r s hB hd)
    (TerminalVacuumJacobiSigmaKernelDeterminant.interpolant B d H a b r s hB hd)

def law (B d H : PTm n) (a b r s : ZT n) :=
  (le one B ⋏ le (num 5) d) ⟶ agrees B d H a b r s ⋏ interpolation B d H a b r s

theorem result (B d H : PTm n) (a b r s : ZT n) :
    Γ ⊢[PRAAx] law B d H a b r s :=
  .impI (.andI (addition B d H a b r s Prf.hyp0.andE₁ Prf.hyp0.andE₂)
    (interpolate B d H a b r s Prf.hyp0.andE₁ Prf.hyp0.andE₂))

theorem addition_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 11
    (law (var 0) (var 1) (var 2)
      ⟨var 3,var 4⟩ ⟨var 5,var 6⟩ ⟨var 7,var 8⟩ ⟨var 9,var 10⟩) :=
  closeUniv 11 (result _ _ _ _ _ _ _)

#print axioms addition
#print axioms interpolate
#print axioms result
#print axioms addition_closed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaKernelAddition
