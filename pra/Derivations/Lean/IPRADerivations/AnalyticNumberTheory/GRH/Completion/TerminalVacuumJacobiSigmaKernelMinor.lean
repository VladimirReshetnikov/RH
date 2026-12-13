import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaParityMinor
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaKernelMatch

/-! Clearing the interpolation denominator gives the four-point Plücker identity evaluated at z, w, the half-period and zero. -/

set_option autoImplicit false
set_option maxHeartbeats 660000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaKernelMinor

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianEuclideanDistanceName (pointCN)
open GaussianNameArithmetic (multiplyF multiplyData multiply_fast addF addData add_fast)
open GaussianNameEquivalence (crossEquivalent cross_trans cross_symm)
open GaussianNameRingLaws (negativeF negativeData negative_fast)
open TerminalVacuumJacobiSigmaHalfTwisted (halfPoint)
open TerminalVacuumJacobiSigmaKernel (kernelF kernel kernel_name square square_name right_zero)
open TerminalVacuumJacobiSigmaKernelDeterminant (detF det det_name termF term)
open TerminalVacuumJacobiSigmaKernelColumns (columnF originColumn)
open TerminalVacuumJacobiSigmaKernelScalar (scaleF scale scale_name scale_unit)
open TerminalVacuumJacobiSigmaKernelMatch (agrees)
open TerminalVacuumJacobiSigmaParityMinor (minorF minor)

variable {n : ℕ} {Γ : List (Fm PTm n)}

local notation "o" => ZT.ofNat zero

def matrix (B d H : PTm n) (a b r s : ZT n) :=
  let t := halfPoint B
  minor kernelF kernelF (kernel B d H a b o o) (kernel B d H t o a b)
    (kernel B d H r s o o) (kernel B d H t o r s)

def relation (B d H : PTm n) (a b r s : ZT n) :=
  crossEquivalent (multiplyF kernelF kernelF) (minorF kernelF kernelF)
    (multiplyData kernelF kernelF (kernel B d H a b r s) (kernel B d H (halfPoint B) o o o))
    (matrix B d H a b r s)

theorem clear (B d H : PTm n) (a b r s : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] crossEquivalent (multiplyF detF kernelF) (minorF kernelF kernelF)
      (multiplyData detF kernelF (det B d H a b r s) (kernel B d H (halfPoint B) o o o))
      (matrix B d H a b r s) := by
  ipra_name_ring with [square_name B d H a b hB hd,square_name B d H r s hB hd,
    right_zero B d H a b hB hd,right_zero B d H r s hB hd,right_zero B d H (halfPoint B) o hB hd,
    square_name B d H (halfPoint B) o hB hd,scale_name B d H hB hd,scale_unit B d H zero hB hd,
    kernel_name B d H (halfPoint B) o a b hB hd,kernel_name B d H (halfPoint B) o r s hB hd]
    using [matrix,minorF,minor,detF,det,termF,term,columnF,originColumn]

theorem recover (B d H : PTm n) (a b r s : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (rel : Γ ⊢[PRAAx] relation B d H a b r s) :
    Γ ⊢[PRAAx] agrees B d H a b r s := by
  have eq := cross_trans _ _ _ _ _ _ rel (cross_symm _ _ _ _ (clear B d H a b r s hB hd))
  unfold agrees
  ipra_name_ring with [eq,kernel_name B d H a b r s hB hd,det_name B d H a b r s hB hd,
    right_zero B d H (halfPoint B) o hB hd,square_name B d H (halfPoint B) o hB hd,
    scale_name B d H hB hd,scale_unit B d H zero hB hd]

#print axioms clear
#print axioms recover

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaKernelMinor
