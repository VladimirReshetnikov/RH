import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaZeroGroupLaw

/-! Translation by a sigma zero leaves the degree-two projective point fixed. First prove the identity with two arbitrary auxiliary points and no division. -/

set_option autoImplicit false
set_option maxHeartbeats 205000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaZeroProjective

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

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem pair_zero (B d H : PTm n) (a b r s : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (hz : Γ ⊢[PRAAx] vanishes B d H r s) :
    Γ ⊢[PRAAx] crossEquivalent kernelF zeroF (kernel B d H (a+r) (b+s) a b) zero := by
  have e := sigma_congr B d H (a+r-a) (b+s-b) r s hB hd (by ipra_lc) (by ipra_lc)
  have z := cross_trans _ _ _ _ _ _ e hz
  have v := sigma_name B d H (a+r+a) (b+s+b) hB hd
  exact cross_trans _ _ _ _ _ _ (NameTactics.multiply_cross v z) (multiply_zero_right _ _ _ _)

private theorem remove (f : PR 2) (x y : PTm n)
    (hx : Γ ⊢[PRAAx] crossEquivalent f zeroF x zero)
    (hy : Γ ⊢[PRAAx] pointCN f y) :
    Γ ⊢[PRAAx] crossEquivalent f (addF f f) y (addData x y) := by
  ipra_name_ring with [hx,hy]

theorem exchange (B d H : PTm n) (a b r s t u v w : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (hz : Γ ⊢[PRAAx] vanishes B d H r s) :
    let K := kernel B d H
    Γ ⊢[PRAAx] crossEquivalent KF KF (kp (K a b v w) (K t u (a+r) (b+s)))
      (kp (K (a+r) (b+s) v w) (K t u a b)) := by
  intro K
  have z := NameTactics.multiply_cross (pair_zero B d H a b r s hB hd hz)
    (kernel_name B d H t u v w hB hd)
  have zeroProduct := cross_trans _ _ _ _ _ _ z (multiply_zero_left _ _ _ zero)
  have n := multiply_fast _ _ _ _ (kernel_name B d H a b v w hB hd)
    (kernel_name B d H t u (a+r) (b+s) hB hd)
  exact cross_trans _ _ _ _ _ _ (remove _ _ _ zeroProduct n)
    (balance_law B d H (a+r) (b+s) a b t u v w hB hd)

theorem proportional (B d H : PTm n) (a b r s : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (hz : Γ ⊢[PRAAx] vanishes B d H r s) :
    let S := square B d H
    let C := kernel B d H (halfPoint B) o
    Γ ⊢[PRAAx] crossEquivalent KF KF (kp (S a b) (C (a+r) (b+s)))
      (kp (S (a+r) (b+s)) (C a b)) := by
  intro S C
  have l := NameTactics.multiply_cross (right_zero B d H a b hB hd)
    (kernel_name B d H (halfPoint B) o (a+r) (b+s) hB hd)
  have r' := NameTactics.multiply_cross (right_zero B d H (a+r) (b+s) hB hd)
    (kernel_name B d H (halfPoint B) o a b hB hd)
  exact cross_trans _ _ _ _ _ _ (cross_symm _ _ _ _ l)
    (cross_trans _ _ _ _ _ _ (exchange B d H a b r s (halfPoint B) o o o hB hd hz) r')

#print axioms pair_zero
#print axioms exchange
#print axioms proportional

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaZeroProjective
