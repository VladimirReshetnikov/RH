import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaOdd
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaRationalPoint

/-! The degree-two candidate K(z,w) = σ(z+w)σ(z−w) on a common
CM mesh. Its alternating symmetry and special values are equalities of
native names, including at all zeros. -/

set_option autoImplicit false
set_option maxHeartbeats 470000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaKernel

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianEuclideanDistanceName (pointCN)
open GaussianNameArithmetic (multiplyF multiplyData multiply_fast)
open GaussianNameEquivalence (crossEquivalent cross_trans cross_symm)
open GaussianNameRingLaws (zeroF negativeF negativeData)
open TerminalVacuumJacobiSigmaNormalize (sigmaF sigma sigma_name)
open TerminalVacuumJacobiSigmaOdd (sigma_odd)
open TerminalVacuumJacobiSigmaSignedCongr (sigma_congr)
open TerminalVacuumJacobiSigmaMeshZero (sigma_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

local notation "Z0" => ZT.ofNat zero

def kernelF := multiplyF sigmaF sigmaF
def kernel (B d H : PTm n) (a b r s : ZT n) :=
  multiplyData sigmaF sigmaF (sigma B d H (a+r) (b+s)) (sigma B d H (a-r) (b-s))

def square (B d H : PTm n) (a b : ZT n) :=
  multiplyData sigmaF sigmaF (sigma B d H a b) (sigma B d H a b)

theorem kernel_name (B d H : PTm n) (a b r s : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] pointCN kernelF (kernel B d H a b r s) :=
  multiply_fast _ _ _ _ (sigma_name _ _ _ _ _ hB hd) (sigma_name _ _ _ _ _ hB hd)

theorem square_name (B d H : PTm n) (a b : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] pointCN kernelF (square B d H a b) :=
  multiply_fast _ _ _ _ (sigma_name _ _ _ _ _ hB hd) (sigma_name _ _ _ _ _ hB hd)

theorem skew (B d H : PTm n) (a b r s : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] crossEquivalent kernelF (negativeF kernelF)
      (kernel B d H r s a b) (negativeData (kernel B d H a b r s)) := by
  have plus := sigma_congr B d H (r+a) (s+b) (a+r) (b+s) hB hd (by ipra_lc) (by ipra_lc)
  have flip := sigma_congr B d H (r-a) (s-b) (-(a-r)) (-(b-s)) hB hd (by ipra_lc) (by ipra_lc)
  have minus := cross_trans _ _ _ _ _ _ flip (sigma_odd B d H (a-r) (b-s) hB hd)
  ipra_name_ring with [plus,minus,sigma_name B d H (a-r) (b-s) hB hd] using [kernelF,kernel]

theorem diagonal (B d H z : PTm n) (a b : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] crossEquivalent kernelF zeroF (kernel B d H a b a b) z := by
  have diff := sigma_congr B d H (a-a) (b-b) Z0 Z0 hB hd (by ipra_lc) (by ipra_lc)
  have vanish := cross_trans _ _ _ _ _ _ diff (sigma_zero B d H z hB hd)
  ipra_name_ring with [vanish,sigma_name B d H (a+a) (b+b) hB hd] using [kernelF,kernel]

theorem right_zero (B d H : PTm n) (a b : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] crossEquivalent kernelF kernelF (kernel B d H a b Z0 Z0) (square B d H a b) :=
  NameTactics.multiply_cross
    (sigma_congr B d H _ _ _ _ hB hd (by ipra_lc) (by ipra_lc))
    (sigma_congr B d H _ _ _ _ hB hd (by ipra_lc) (by ipra_lc))

theorem left_zero (B d H : PTm n) (a b : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] crossEquivalent kernelF (negativeF kernelF)
      (kernel B d H Z0 Z0 a b) (negativeData (square B d H a b)) :=
  cross_trans _ _ _ _ _ _ (skew B d H a b Z0 Z0 hB hd)
    (NameTactics.negative_cross (right_zero B d H a b hB hd))

#print axioms kernel_name
#print axioms square_name
#print axioms skew
#print axioms diagonal
#print axioms right_zero
#print axioms left_zero

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaKernel
