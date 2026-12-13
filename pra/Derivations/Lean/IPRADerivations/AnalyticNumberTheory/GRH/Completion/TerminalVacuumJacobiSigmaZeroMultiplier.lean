import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaZeroAction

/-! An action on the two interpolation coordinates acts on every kernel slice, in either variable. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaZeroMultiplier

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

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem determinant (f : PR 2) (B d H R : PTm n) (a b x y u v : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (h : Γ ⊢[PRAAx] action f B d H R a b x y) :
    Γ ⊢[PRAAx] carries f detF R (det B d H a b u v) (det B d H x y u v) := by
  have s1 := cross_symm _ _ _ _ h.andE₂.andE₁
  have s2 := cross_symm _ _ _ _ h.andE₂.andE₂
  unfold carries
  ipra_name_ring with [h.andE₁,s1,s2,square_name B d H a b hB hd,square_name B d H u v hB hd,
    kernel_name B d H (halfPoint B) o a b hB hd,kernel_name B d H (halfPoint B) o u v hB hd,
    scale_name B d H hB hd] using [detF,det,termF,term,columnF,originColumn]

theorem left (f : PR 2) (B d H R : PTm n) (a b x y u v : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (h : Γ ⊢[PRAAx] action f B d H R a b x y) :
    Γ ⊢[PRAAx] carries f kernelF R (kernel B d H a b u v) (kernel B d H x y u v) := by
  have start := NameTactics.multiply_cross h.andE₁ (addition B d H a b u v hB hd)
  exact cross_trans _ _ _ _ _ _ start
    (cross_trans _ _ _ _ _ _ (determinant f B d H R a b x y u v hB hd h)
      (cross_symm _ _ _ _ (addition B d H x y u v hB hd)))

theorem right (f : PR 2) (B d H R : PTm n) (a b x y u v : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (h : Γ ⊢[PRAAx] action f B d H R a b x y) :
    Γ ⊢[PRAAx] carries f kernelF R (kernel B d H u v a b) (kernel B d H u v x y) :=
  TerminalVacuumJacobiSigmaZeroRatio.reverse f kernelF _ _ _ _ _ h.andE₁
    (kernel_name B d H a b u v hB hd) (kernel_name B d H x y u v hB hd)
    (skew B d H a b u v hB hd) (skew B d H x y u v hB hd)
    (left f B d H R a b x y u v hB hd h)

#print axioms determinant
#print axioms left
#print axioms right

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaZeroMultiplier
