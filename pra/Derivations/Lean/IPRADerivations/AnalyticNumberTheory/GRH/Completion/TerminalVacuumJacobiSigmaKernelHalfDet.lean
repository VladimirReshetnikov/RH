import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaKernelDeterminant
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaKernelHalfFactor
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaKernelHalfSquare

/-! The two monomials of the determinant are exchanged by
a joint real half-period translation. Each picks up a minus sign
and a common multiplier, leaving the same law as the sigma product. -/

set_option autoImplicit false
set_option maxHeartbeats 660000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaKernelHalfDet

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianNameArithmetic (multiplyF multiplyData)
open GaussianNameEquivalence (crossEquivalent cross_trans cross_symm)
open GaussianNameRingLaws (negativeF negativeData)
open TerminalVacuumJacobiSigmaHalfTwisted (halfPoint)
open TerminalVacuumJacobiSigmaHalfMultiplier (mu mu_name)
open TerminalVacuumJacobiSigmaKernel (kernelF kernel kernel_name square square_name)
open TerminalVacuumJacobiSigmaKernelColumns (columnF originColumn)
open TerminalVacuumJacobiSigmaKernelDeterminant (detF det det_name termF term term_name)
open TerminalVacuumJacobiSigmaKernelHalfFactor (product reverse_product)
open TerminalVacuumJacobiSigmaKernelHalfSquare (shift_row shift_square)
open TerminalVacuumJacobiSigmaKernelScalar (scale_name)
open TerminalVacuumJacobiSigmaPeriodFactor (multiplierF)

variable {n : ℕ} {Γ : List (Fm PTm n)}

local notation "o" => ZT.ofNat zero

theorem exchanged (B d H : PTm n) (a b r s : ZT n) (m : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (hm : Γ ⊢[PRAAx] GaussianEuclideanDistanceName.pointCN multiplierF m)
    (sign : Γ ⊢[PRAAx] crossEquivalent (multiplyF multiplierF multiplierF) (negativeF multiplierF)
      (multiplyData multiplierF multiplierF (mu B d (a-halfPoint B) b) (mu B d r s)) (negativeData m)) :
    Γ ⊢[PRAAx] crossEquivalent termF (negativeF (multiplyF multiplierF termF))
      (term B d H (a+halfPoint B) b (r+halfPoint B) s)
      (negativeData (multiplyData multiplierF termF m (term B d H r s a b))) := by
  let t := halfPoint B
  have first := shift_square B d H a b hB hd
  have second := shift_row B d H r s hB hd
  ipra_name_ring with [first,second,sign,hm,mu_name B d (a-t) b hB hd,mu_name B d r s hB hd,
    square_name B d H r s hB hd,kernel_name B d H t o a b hB hd,scale_name B d H hB hd]
    using [termF,term,columnF,originColumn,t]

theorem joint (B d H : PTm n) (a b r s : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] crossEquivalent (multiplyF multiplierF detF) detF
      (multiplyData multiplierF detF (mu B d (a+r) (b+s)) (det B d H a b r s))
      (det B d H (a+halfPoint B) b (r+halfPoint B) s) := by
  have hm := mu_name B d (a+r) (b+s) hB hd
  have left := exchanged B d H a b r s _ hB hd hm (product B d a b r s hB hd)
  have right := exchanged B d H r s a b _ hB hd hm (reverse_product B d a b r s hB hd)
  ipra_name_ring with [left,right,hm,term_name B d H a b r s hB hd,term_name B d H r s a b hB hd]
    using [detF,det]

#print axioms exchanged
#print axioms joint

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaKernelHalfDet
