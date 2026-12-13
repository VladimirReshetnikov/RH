import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaKernelLinearPeriod

/-! The two-point interpolant to K(z,w) in z is the explicit
alternating determinant σ(z)² C(w) − σ(w)² C(z), where C(z) = K(t,z)/σ(t)².
There is no division by a value at either variable point. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaKernelDeterminant

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianEuclideanDistanceName (pointCN)
open GaussianNameArithmetic (addF addData add_fast multiplyF multiplyData multiply_fast)
open GaussianNameEquivalence (crossEquivalent cross_trans cross_symm)
open GaussianNameRingLaws (oneF zeroF negativeF negativeData negative_fast)
open TerminalVacuumJacobiSigmaHalfTwisted (halfPoint)
open TerminalVacuumJacobiSigmaKernel (kernelF kernel square kernel_name square_name left_zero)
open TerminalVacuumJacobiSigmaKernelColumns (columnF originColumn halfColumn origin_name half_name)
open TerminalVacuumJacobiSigmaKernelScalar (scaleF scale scale_name)
open TerminalVacuumJacobiSigmaKernelInterpolate (linearF linear at_origin at_half)

variable {n : ℕ} {Γ : List (Fm PTm n)}

local notation "o" => ZT.ofNat zero

abbrev termF := multiplyF kernelF columnF
def detF := addF termF (negativeF termF)

def term (B d H : PTm n) (a b r s : ZT n) :=
  multiplyData kernelF columnF (square B d H a b) (originColumn B d H r s)

def det (B d H : PTm n) (a b r s : ZT n) :=
  addData (term B d H a b r s) (negativeData (term B d H r s a b))

theorem term_name (B d H : PTm n) (a b r s : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] pointCN termF (term B d H a b r s) :=
  multiply_fast _ _ _ _ (square_name _ _ _ _ _ hB hd) (origin_name _ _ _ _ _ hB hd)

theorem det_name (B d H : PTm n) (a b r s : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] pointCN detF (det B d H a b r s) :=
  add_fast _ _ _ _ (term_name _ _ _ _ _ _ _ hB hd)
    (negative_fast _ _ (term_name _ _ _ _ _ _ _ hB hd))

theorem skew (B d H : PTm n) (a b r s : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] crossEquivalent detF (negativeF detF) (det B d H r s a b)
      (negativeData (det B d H a b r s)) := by
  ipra_name_ring with [term_name B d H a b r s hB hd,term_name B d H r s a b hB hd]
    using [detF,det]

theorem diagonal (B d H z : PTm n) (a b : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] crossEquivalent detF zeroF (det B d H a b a b) z := by
  ipra_name_ring with [term_name B d H a b a b hB hd] using [detF,det]

theorem interpolant (B d H : PTm n) (a b r s : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] crossEquivalent detF (linearF kernelF kernelF)
      (det B d H a b r s) (linear kernelF kernelF (kernel B d H o o r s)
        (kernel B d H (halfPoint B) o r s) B d H a b) := by
  ipra_name_ring with [scale_name B d H hB hd,square_name B d H a b hB hd,square_name B d H r s hB hd,
    kernel_name B d H (halfPoint B) o a b hB hd,kernel_name B d H (halfPoint B) o r s hB hd,
    left_zero B d H r s hB hd]
    using [linearF,linear,detF,det,termF,term,columnF,originColumn,halfColumn]

#print axioms term_name
#print axioms det_name
#print axioms skew
#print axioms diagonal
#print axioms interpolant

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaKernelDeterminant
