import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaKernelDeterminant

/-! The determinant and the alternating sigma product agree at
both interpolation nodes and on the diagonal. Their common transformation
law propagates any such match along a lattice translate. -/

set_option autoImplicit false
set_option maxHeartbeats 470000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaKernelMatch

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianEuclideanDistanceName (pointCN)
open GaussianNameArithmetic (addF addData multiplyF multiplyData)
open GaussianNameEquivalence (crossEquivalent cross_trans cross_symm)
open GaussianNameRingLaws (zeroF negativeF negativeData)
open TerminalVacuumJacobiLatticeLaw (displace)
open TerminalVacuumJacobiSigmaHalfTwisted (halfPoint)
open TerminalVacuumJacobiSigmaKernel (kernelF kernel kernel_name)
open TerminalVacuumJacobiSigmaKernelDeterminant (detF det det_name interpolant)
open TerminalVacuumJacobiSigmaKernelInterpolate (at_origin at_half)
open TerminalVacuumJacobiSigmaKernelLinearPeriod (linear_period)
open TerminalVacuumJacobiSigmaKernelPeriod (first second double_name)
open TerminalVacuumJacobiSigmaPolarMultiplier (doubleF double)

variable {n : ℕ} {Γ : List (Fm PTm n)}

local notation "o" => ZT.ofNat zero

def agrees (B d H : PTm n) (a b r s : ZT n) :=
  crossEquivalent kernelF detF (kernel B d H a b r s) (det B d H a b r s)

theorem origin (B d H : PTm n) (r s : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] agrees B d H o o r s :=
  cross_symm _ _ _ _ (cross_trans _ _ _ _ _ _ (interpolant B d H o o r s hB hd)
    (at_origin _ _ _ _ _ _ _ (kernel_name _ _ _ _ _ _ _ hB hd) (kernel_name _ _ _ _ _ _ _ hB hd) hB hd))

theorem half_node (B d H : PTm n) (r s : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] agrees B d H (halfPoint B) o r s :=
  cross_symm _ _ _ _ (cross_trans _ _ _ _ _ _ (interpolant B d H (halfPoint B) o r s hB hd)
    (at_half _ _ _ _ _ _ _ (kernel_name _ _ _ _ _ _ _ hB hd) (kernel_name _ _ _ _ _ _ _ hB hd) hB hd))

theorem diagonal (B d H : PTm n) (a b : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] agrees B d H a b a b :=
  cross_trans _ _ _ _ _ _ (TerminalVacuumJacobiSigmaKernel.diagonal B d H zero a b hB hd)
    (cross_symm _ _ _ _ (TerminalVacuumJacobiSigmaKernelDeterminant.diagonal B d H zero a b hB hd))

theorem det_period (B d H : PTm n) (a b r s u v : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    let N := two*B
    Γ ⊢[PRAAx] crossEquivalent (multiplyF doubleF detF) detF
      (multiplyData doubleF detF (double N d a b u v) (det B d H a b r s))
      (det B d H (displace N a u) (displace N b v) r s) := by
  intro N
  have trans := linear_period _ _ _ _ B d H a b u v (kernel_name B d H o o r s hB hd)
    (kernel_name B d H (halfPoint B) o r s hB hd) hB hd
  exact cross_trans _ _ _ _ _ _ (NameTactics.multiply_cross
    (double_name N d a b u v (Common.one_le_mul _ _ Common.one_le_two hB) hd) (interpolant B d H a b r s hB hd))
    (cross_trans _ _ _ _ _ _ trans (cross_symm _ _ _ _ (interpolant B d H _ _ r s hB hd)))

theorem translate (B d H : PTm n) (a b r s u v : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (h : Γ ⊢[PRAAx] agrees B d H a b r s) :
    Γ ⊢[PRAAx] agrees B d H (displace (two*B) a u) (displace (two*B) b v) r s :=
  cross_trans _ _ _ _ _ _ (cross_symm _ _ _ _ (first B d H a b r s u v hB hd))
    (cross_trans _ _ _ _ _ _ (NameTactics.multiply_cross
      (double_name _ d a b u v (Common.one_le_mul _ _ Common.one_le_two hB) hd) h)
      (det_period B d H a b r s u v hB hd))

theorem swap (B d H : PTm n) (a b r s : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (h : Γ ⊢[PRAAx] agrees B d H a b r s) :
    Γ ⊢[PRAAx] agrees B d H r s a b :=
  cross_trans _ _ _ _ _ _ (TerminalVacuumJacobiSigmaKernel.skew B d H a b r s hB hd)
    (cross_trans _ _ _ _ _ _ (NameTactics.negative_cross h)
      (cross_symm _ _ _ _ (TerminalVacuumJacobiSigmaKernelDeterminant.skew B d H a b r s hB hd)))

#print axioms origin
#print axioms half_node
#print axioms diagonal
#print axioms det_period
#print axioms translate
#print axioms swap

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaKernelMatch
