import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaZeroActionComposition

/-! The normalized sigma product vanishes exactly when the two degree-two rows are projectively equal. The equality is witnessed by one of two computed Gaussian ratios. -/

set_option autoImplicit false
set_option maxHeartbeats 160000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaKernelCoincidence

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
open TerminalVacuumJacobiSigmaZeroAction (action charts)
open TerminalVacuumJacobiSigmaKernelScalar (scaleF scale)
open TerminalVacuumJacobiSigmaKernel (skew)
open TerminalVacuumJacobiSigmaZeroMultiplier (left right)
open TerminalVacuumJacobiSigmaZeroActionUnit (invertible)
open private remove from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaZeroProjective

variable {n : ℕ} {Γ : List (Fm PTm n)}

def coincident (B d H : PTm n) (a b x y : ZT n) :=
  crossEquivalent kernelF zeroF (kernel B d H x y a b) zero

theorem from_action (f : PR 2) (B d H R : PTm n) (a b x y : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (h : Γ ⊢[PRAAx] action f B d H R a b x y) :
    Γ ⊢[PRAAx] coincident B d H a b x y := by
  have e := TerminalVacuumJacobiSigmaZeroMultiplier.left f B d H R a b x y a b hB hd h
  have v := TerminalVacuumJacobiSigmaKernel.diagonal B d H zero a b hB hd
  exact cross_trans _ _ _ _ _ _ (cross_symm _ _ _ _ e)
    (cross_trans _ _ _ _ _ _ (NameTactics.multiply_cross h.andE₁ v) (multiply_zero_right _ _ _ _))

theorem proportional_rows (B d H : PTm n) (a b x y : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (h : Γ ⊢[PRAAx] coincident B d H a b x y) :
    let S := square B d H
    let C := kernel B d H (halfPoint B) o
    Γ ⊢[PRAAx] crossEquivalent KF KF (kp (S a b) (C x y)) (kp (S x y) (C a b)) := by
  intro S C
  have z := NameTactics.multiply_cross h (kernel_name B d H (halfPoint B) o o o hB hd)
  have vanish := cross_trans _ _ _ _ _ _ z (multiply_zero_left _ _ _ zero)
  have u := kernel_name B d H (halfPoint B) o a b hB hd
  have v := kernel_name B d H (halfPoint B) o x y hB hd
  have n := multiply_fast _ _ _ _ (kernel_name B d H a b o o hB hd) v
  have e := cross_trans _ _ _ _ _ _ (remove _ _ _ vanish n)
    (balance_law B d H x y a b (halfPoint B) o o o hB hd)
  have l := NameTactics.multiply_cross (right_zero B d H a b hB hd) v
  have r := NameTactics.multiply_cross (right_zero B d H x y hB hd) u
  exact cross_trans _ _ _ _ _ _ (cross_symm _ _ _ _ l) (cross_trans _ _ _ _ _ _ e r)

theorem witnesses (B d H : PTm n) (a b p q : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (h : Γ ⊢[PRAAx] coincident B d H a b p q) :
    Γ ⊢[PRAAx] charts B d H a b p q := by
  have x := square_name B d H a b hB hd
  have y := square_name B d H p q hB hd
  have u := kernel_name B d H (halfPoint B) o a b hB hd
  have v := kernel_name B d H (halfPoint B) o p q hB hd
  have e := proportional_rows B d H a b p q hB hd h
  refine .orE (TerminalVacuumJacobiSigmaPeakSection.cover B d H a b hB hd) ?_ ?_
  · refine .orI₁ (.andI (TerminalVacuumJacobiSigmaZeroRatio.regular _ _ _ _ x.wk y.wk Prf.hyp0) ?_)
    exact .andI
      (solve _ _ _ _ _ _ x.wk y.wk x.wk y.wk Prf.hyp0 (multiply_commutative _ _ _ _ x.wk y.wk))
      (solve _ _ _ _ _ _ x.wk y.wk u.wk v.wk Prf.hyp0 e.wk)
  · refine .orI₂ (.andI (TerminalVacuumJacobiSigmaZeroRatio.regular _ _ _ _ u.wk v.wk Prf.hyp0) ?_)
    exact .andI
      (solve_right _ _ _ _ _ _ u.wk v.wk x.wk y.wk Prf.hyp0 e.wk)
      (solve _ _ _ _ _ _ u.wk v.wk u.wk v.wk Prf.hyp0 (multiply_commutative _ _ _ _ u.wk v.wk))


theorem criterion (B d H : PTm n) (a b x y : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] Fm.iff (coincident B d H a b x y) (charts B d H a b x y) :=
  .andI (.impI (witnesses B d H a b x y hB.wk hd.wk Prf.hyp0))
    (.impI (.orE Prf.hyp0
      (from_action _ _ _ _ _ _ _ _ _ hB.wk.wk hd.wk.wk Prf.hyp0)
      (from_action _ _ _ _ _ _ _ _ _ hB.wk.wk hd.wk.wk Prf.hyp0)))

#print axioms from_action
#print axioms proportional_rows
#print axioms witnesses
#print axioms criterion

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaKernelCoincidence
