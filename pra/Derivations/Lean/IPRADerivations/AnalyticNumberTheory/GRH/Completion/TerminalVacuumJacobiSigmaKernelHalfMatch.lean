import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaKernelMatch
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaKernelHalfShift
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaKernelHalfDet

/-! The determinant identity is invariant under simultaneous
real half-period translation. The proof cancels only the multiplier,
never a putative nonzero value of the section. -/

set_option autoImplicit false
set_option maxHeartbeats 470000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaKernelHalfMatch

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianNameArithmetic (multiplyF multiplyData)
open GaussianNameEquivalence (crossEquivalent cross_trans cross_symm)
open TerminalVacuumJacobiLatticeLaw (displace)
open TerminalVacuumJacobiSigmaHalfTwisted (halfPoint)
open TerminalVacuumJacobiSigmaHalfMultiplier (mu mu_name)
open TerminalVacuumJacobiSigmaKernel (kernelF kernel kernel_name)
open TerminalVacuumJacobiSigmaKernelDeterminant (detF det det_name)
open TerminalVacuumJacobiSigmaKernelMatch (agrees)
open TerminalVacuumJacobiSigmaPeriodFactor (multiplierF undo undo_name multiplier_unit)

variable {n : ℕ} {Γ : List (Fm PTm n)}

local notation "o" => ZT.ofNat zero
local notation "l" => (-ZT.ofNat one)

theorem joint (B d H : PTm n) (a b r s : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] crossEquivalent (multiplyF multiplierF kernelF) kernelF
      (multiplyData multiplierF kernelF (mu B d (a+r) (b+s)) (kernel B d H a b r s))
      (kernel B d H (a+halfPoint B) b (r+halfPoint B) s) :=
  TerminalVacuumJacobiSigmaKernelHalfShift.joint B d H a b r s _ _ _ _ l o hB hd
    (by ipra_lc [halfPoint,displace]) (by ipra_lc [displace])
    (by ipra_lc [halfPoint,displace]) (by ipra_lc [displace])

theorem shift (B d H : PTm n) (a b r s : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (same : Γ ⊢[PRAAx] agrees B d H a b r s) :
    Γ ⊢[PRAAx] agrees B d H (a+halfPoint B) b (r+halfPoint B) s :=
  cross_trans _ _ _ _ _ _ (cross_symm _ _ _ _ (joint B d H a b r s hB hd))
    (cross_trans _ _ _ _ _ _ (NameTactics.multiply_cross (mu_name B d (a+r) (b+s) hB hd) same)
      (TerminalVacuumJacobiSigmaKernelHalfDet.joint B d H a b r s hB hd))

theorem unshift (B d H : PTm n) (a b r s : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (same : Γ ⊢[PRAAx] agrees B d H (a+halfPoint B) b (r+halfPoint B) s) :
    Γ ⊢[PRAAx] agrees B d H a b r s := by
  have hN := Common.one_le_mul _ _ Common.one_le_two hB
  have step := cross_trans _ _ _ _ _ _ (joint B d H a b r s hB hd)
    (cross_trans _ _ _ _ _ _ same (cross_symm _ _ _ _ (TerminalVacuumJacobiSigmaKernelHalfDet.joint B d H a b r s hB hd)))
  unfold agrees
  ipra_name_ring with [step,mu_name B d (a+r) (b+s) hB hd,kernel_name B d H a b r s hB hd,
    det_name B d H a b r s hB hd,undo_name _ d (a+r) (b+s) l o hN hd,
    multiplier_unit _ d (a+r) (b+s) l o hN hd] using [mu]

theorem invariant (B d H : PTm n) (a b r s : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] Fm.iff (agrees B d H a b r s) (agrees B d H (a+halfPoint B) b (r+halfPoint B) s) :=
  .andI (.impI (shift _ _ _ _ _ _ _ hB.wk hd.wk Prf.hyp0))
    (.impI (unshift _ _ _ _ _ _ _ hB.wk hd.wk Prf.hyp0))

#print axioms joint
#print axioms shift
#print axioms unshift
#print axioms invariant

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaKernelHalfMatch
