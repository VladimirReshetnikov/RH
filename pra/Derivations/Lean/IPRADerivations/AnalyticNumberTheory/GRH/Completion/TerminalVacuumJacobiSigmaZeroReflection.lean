import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaZeroShift
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaPeakSquare

/-! A sigma zero can be subtracted from or added to a vanishing argument. The proof cancels the reciprocal column before using tightness to remove the square. -/

set_option autoImplicit false
set_option maxHeartbeats 220000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaZeroReflection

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
open TerminalVacuumJacobiSigmaZeroShift (pivot)
open TerminalVacuumJacobiSigmaPeakSquare (square_zero)
open GaussianNameRingLaws (multiply_zero_left multiply_zero_right)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem cancel (f g : PR 2) (x y k : PTm n)
    (hx : Γ ⊢[PRAAx] pointCN f x) (hy : Γ ⊢[PRAAx] pointCN g y)
    (apartY : Γ ⊢[PRAAx] apart g k y)
    (h : Γ ⊢[PRAAx] crossEquivalent (multiplyF f g) zeroF (multiplyData f g x y) zero) :
    Γ ⊢[PRAAx] crossEquivalent f zeroF x zero := by
  have i := name_fast g k y hy apartY
  have u := product_one g k y hy apartY
  have e := NameTactics.multiply_cross h i
  refine cross_trans _ _ _ _ _ _ ?_ (cross_trans _ _ _ _ _ _ e (multiply_zero_left _ _ _ _))
  ipra_name_ring with [hx,hy,i,u]

theorem detect (B d H : PTm n) (a b r s : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (hz : Γ ⊢[PRAAx] vanishes B d H r s)
    (hk : Γ ⊢[PRAAx] crossEquivalent kernelF zeroF (kernel B d H a b r s) zero) :
    Γ ⊢[PRAAx] vanishes B d H a b := by
  have e := cross_symm _ _ _ _ (TerminalVacuumJacobiSigmaZeroShift.product B d H a b r s hB hd hz)
  have t := cancel kernelF columnF _ _ _ (square_name B d H a b hB hd)
    (origin_name B d H r s hB hd) (pivot B d H r s hB hd hz) (cross_trans _ _ _ _ _ _ e hk)
  exact square_zero sigmaF _ (sigma_name B d H a b hB hd) t

theorem from_sum (B d H : PTm n) (a b r s : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (hz : Γ ⊢[PRAAx] vanishes B d H r s)
    (hv : Γ ⊢[PRAAx] vanishes B d H (a+r) (b+s)) :
    Γ ⊢[PRAAx] vanishes B d H a b := by
  have e := NameTactics.multiply_cross hv (sigma_name B d H (a-r) (b-s) hB hd)
  exact detect B d H a b r s hB hd hz (cross_trans _ _ _ _ _ _ e (multiply_zero_left _ _ _ _))

theorem from_difference (B d H : PTm n) (a b r s : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (hz : Γ ⊢[PRAAx] vanishes B d H r s)
    (hv : Γ ⊢[PRAAx] vanishes B d H (a-r) (b-s)) :
    Γ ⊢[PRAAx] vanishes B d H a b := by
  have e := NameTactics.multiply_cross (sigma_name B d H (a+r) (b+s) hB hd) hv
  exact detect B d H a b r s hB hd hz (cross_trans _ _ _ _ _ _ e (multiply_zero_right _ _ _ _))

#print axioms cancel
#print axioms detect
#print axioms from_sum
#print axioms from_difference

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaZeroReflection
