import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaZeroRatio

/-! Two explicit reciprocal charts produce a common multiplier of both degree-two coordinates when the argument is translated by a sigma zero. -/

set_option autoImplicit false
set_option maxHeartbeats 165000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaZeroAction

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianEuclideanDistanceName (pointCN)
open GaussianNameArithmetic (multiplyF multiplyData multiply_fast)
open GaussianNameEquivalence (crossEquivalent cross_symm cross_trans)
open GaussianNameReciprocal (apart name_fast product_one)
open GaussianNameRingLaws (zeroF)
open TerminalVacuumJacobiSigmaNormalize (sigmaF sigma sigma_name)
open TerminalVacuumJacobiSigmaKernel (kernelF kernel kernel_name square square_name)
open TerminalVacuumJacobiSigmaKernelColumns (columnF originColumn halfColumn origin_name half_name)
open TerminalVacuumJacobiSigmaKernelDeterminant (termF term detF det)
open TerminalVacuumJacobiSigmaKernelAddition (addition)
open TerminalVacuumJacobiSigmaKernelScalar (scale_name)
open TerminalVacuumJacobiSigmaLatticeZero (vanishes)
open TerminalVacuumJacobiSigmaSignedCongr (sigma_congr)
open TerminalVacuumJacobiSigmaPeakColumns (originCost columns)
open TerminalVacuumJacobiSigmaZeroSeparation (excludes_zero)
open GaussianNameArithmetic (addF addData)
open GaussianNameRingLaws (multiply_zero_right multiply_zero_left)
open TerminalVacuumJacobiSigmaKernelFour (balance_law)
open TerminalVacuumJacobiSigmaKernel (right_zero)
open TerminalVacuumJacobiSigmaHalfTwisted (halfPoint)
local notation "o" => ZT.ofNat zero
local notation "KF" => multiplyF kernelF kernelF
local notation "kp" => multiplyData kernelF kernelF
open GaussianNameReciprocal (nameF nameData)
open GaussianNameRingLaws (negativeF negativeData multiply_commutative)
open TerminalVacuumJacobiSigmaZeroProjective (proportional)
open TerminalVacuumJacobiSigmaPeakSection (squareCost rowCost)
open TerminalVacuumJacobiSigmaPeakEither (here there)
open TerminalVacuumJacobiSigmaZeroRatio (ratioF ratio carries solve solve_right)
local notation "RF" => TerminalVacuumJacobiSigmaZeroRatio.ratioF kernelF

variable {n : ℕ} {Γ : List (Fm PTm n)}

def action (f : PR 2) (B d H R : PTm n) (a b x y : ZT n) :=
  let S := square B d H
  let C := kernel B d H (halfPoint B) o
  pointCN f R ⋏ carries f kernelF R (S a b) (S x y) ⋏ carries f kernelF R (C a b) (C x y)

def first (B d H : PTm n) (a b x y : ZT n) :=
  ratio kernelF (squareCost (here B d H a b)) (square B d H a b) (square B d H x y)

def second (B d H : PTm n) (a b x y : ZT n) :=
  ratio kernelF (rowCost B d H (there B d H a b) a b)
    (kernel B d H (halfPoint B) o a b) (kernel B d H (halfPoint B) o x y)

def charts (B d H : PTm n) (a b x y : ZT n) :=
  action RF B d H (first B d H a b x y) a b x y ⋎ action RF B d H (second B d H a b x y) a b x y

theorem available (B d H : PTm n) (a b r s : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (hz : Γ ⊢[PRAAx] vanishes B d H r s) :
    Γ ⊢[PRAAx] charts B d H a b (a+r) (b+s) := by
  have x := square_name B d H a b hB hd
  have y := square_name B d H (a+r) (b+s) hB hd
  have u := kernel_name B d H (halfPoint B) o a b hB hd
  have v := kernel_name B d H (halfPoint B) o (a+r) (b+s) hB hd
  have e := proportional B d H a b r s hB hd hz
  refine .orE (TerminalVacuumJacobiSigmaPeakSection.cover B d H a b hB hd) ?_ ?_
  · refine .orI₁ (.andI (TerminalVacuumJacobiSigmaZeroRatio.regular _ _ _ _ x.wk y.wk Prf.hyp0) ?_)
    exact .andI
      (solve _ _ _ _ _ _ x.wk y.wk x.wk y.wk Prf.hyp0 (multiply_commutative _ _ _ _ x.wk y.wk))
      (solve _ _ _ _ _ _ x.wk y.wk u.wk v.wk Prf.hyp0 e.wk)
  · refine .orI₂ (.andI (TerminalVacuumJacobiSigmaZeroRatio.regular _ _ _ _ u.wk v.wk Prf.hyp0) ?_)
    exact .andI
      (solve_right _ _ _ _ _ _ u.wk v.wk x.wk y.wk Prf.hyp0 e.wk)
      (solve _ _ _ _ _ _ u.wk v.wk u.wk v.wk Prf.hyp0 (multiply_commutative _ _ _ _ u.wk v.wk))

#print axioms available

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaZeroAction
