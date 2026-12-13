import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaKernelHalfMatch

/-! Closed iPRA transformations under simultaneous half-period
shifts. The last equivalence specializes to the real half-period
where the interpolating determinant has the same multiplier. -/

set_option autoImplicit false
set_option maxHeartbeats 470000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaKernelHalfLaw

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
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (decode)
open TerminalVacuumJacobiSigmaPeriodFactor (multiplier)
open TerminalVacuumJacobiSigmaKernelHalfShift (simultaneous)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def statement (B d H : PTm n) (a b r s u v : ZT n) :=
  let m := multiplier (two*B) d (a+r) (b+s) u v
  let t := halfPoint B
  (le one B ⋏ le (num 5) d) ⟶
    crossEquivalent (multiplyF multiplierF kernelF) kernelF
      (multiplyData multiplierF kernelF m (kernel B d H a b r s))
      (kernel B d H (displace B a u) (displace B b v) (displace B r u) (displace B s v)) ⋏
    crossEquivalent (multiplyF multiplierF detF) detF
      (multiplyData multiplierF detF (mu B d (a+r) (b+s)) (det B d H a b r s))
      (det B d H (a+t) b (r+t) s) ⋏
    Fm.iff (agrees B d H a b r s) (agrees B d H (a+t) b (r+t) s)

theorem joint_law (B d H : PTm n) (a b r s u v : ZT n) :
    Γ ⊢[PRAAx] statement B d H a b r s u v := by
  refine .impI ?_
  have h : (le one B ⋏ le (num 5) d) :: Γ ⊢[PRAAx] le one B ⋏ le (num 5) d := Prf.hyp0
  exact .andI (simultaneous _ _ _ _ _ _ _ _ _ h.andE₁ h.andE₂)
    (.andI (TerminalVacuumJacobiSigmaKernelHalfDet.joint _ _ _ _ _ _ _ h.andE₁ h.andE₂)
      (TerminalVacuumJacobiSigmaKernelHalfMatch.invariant _ _ _ _ _ _ _ h.andE₁ h.andE₂))

theorem joint_law_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 9
    (statement (var 0) (var 1) (var 2) (decode (var 3)) (decode (var 4)) (decode (var 5))
      (decode (var 6)) (decode (var 7)) (decode (var 8))) :=
  closeUniv 9 (joint_law _ _ _ _ _ _ _ _ _)

#print axioms joint_law
#print axioms joint_law_closed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaKernelHalfLaw
