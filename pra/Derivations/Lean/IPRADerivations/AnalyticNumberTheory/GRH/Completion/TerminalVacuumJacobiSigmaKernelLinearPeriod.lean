import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaKernelInterpolate

/-! Each column and every two-point interpolant carries the
same degree-two multiplier as K(z,w) in z. -/

set_option autoImplicit false
set_option maxHeartbeats 470000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaKernelLinearPeriod

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianEuclideanDistanceName (pointCN)
open GaussianNameArithmetic (multiplyF multiplyData multiply_fast addF addData add_fast)
open GaussianNameEquivalence (crossEquivalent cross_trans cross_symm)
open GaussianNameRingLaws (oneF zeroF)
open TerminalVacuumJacobiSigmaHalfTwisted (halfPoint)
open TerminalVacuumJacobiSigmaKernelColumns (columnF originColumn halfColumn origin_name half_name
  origin_at_origin origin_at_half half_at_origin half_at_half)
open TerminalVacuumJacobiLatticeLaw (displace)
open TerminalVacuumJacobiSigmaKernel (kernelF kernel square square_name kernel_name)
open TerminalVacuumJacobiSigmaKernelPeriod (first second square_period double_name)
open TerminalVacuumJacobiSigmaKernelScalar (scale_name)
open TerminalVacuumJacobiSigmaKernelInterpolate (linearF linear linear_name at_origin at_half)
open TerminalVacuumJacobiSigmaPolarMultiplier (doubleF double)

variable {n : ℕ} {Γ : List (Fm PTm n)}

local notation "o" => ZT.ofNat zero

theorem origin_period (B d H : PTm n) (a b u v : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    let N := two*B
    Γ ⊢[PRAAx] crossEquivalent (multiplyF doubleF columnF) columnF
      (multiplyData doubleF columnF (double N d a b u v) (originColumn B d H a b))
      (originColumn B d H (displace N a u) (displace N b v)) := by
  intro N
  have hN := Common.one_le_mul _ _ Common.one_le_two hB
  have step := second B d H (halfPoint B) o a b u v hB hd
  dsimp only at step
  ipra_name_ring with [step,scale_name B d H hB hd,double_name N d a b u v hN hd,
    kernel_name B d H (halfPoint B) o a b hB hd] using [columnF,originColumn,N]

theorem half_period (B d H : PTm n) (a b u v : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    let N := two*B
    Γ ⊢[PRAAx] crossEquivalent (multiplyF doubleF columnF) columnF
      (multiplyData doubleF columnF (double N d a b u v) (halfColumn B d H a b))
      (halfColumn B d H (displace N a u) (displace N b v)) := by
  intro N
  have hN := Common.one_le_mul _ _ Common.one_le_two hB
  have step := square_period B d H a b u v hB hd
  dsimp only at step
  ipra_name_ring with [step,scale_name B d H hB hd,double_name N d a b u v hN hd,
    square_name B d H a b hB hd] using [columnF,halfColumn,N]

theorem linear_period (f g : PR 2) (x y B d H : PTm n) (a b u v : ZT n)
    (hx : Γ ⊢[PRAAx] pointCN f x) (hy : Γ ⊢[PRAAx] pointCN g y)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    let N := two*B
    Γ ⊢[PRAAx] crossEquivalent (multiplyF doubleF (linearF f g)) (linearF f g)
      (multiplyData doubleF (linearF f g) (double N d a b u v) (linear f g x y B d H a b))
      (linear f g x y B d H (displace N a u) (displace N b v)) := by
  intro N
  have hN := Common.one_le_mul _ _ Common.one_le_two hB
  have left := origin_period B d H a b u v hB hd
  have right := half_period B d H a b u v hB hd
  dsimp only at left right
  ipra_name_ring with [hx,hy,left,right,double_name N d a b u v hN hd,
    origin_name B d H a b hB hd,half_name B d H a b hB hd] using [linearF,linear,N]

#print axioms origin_period
#print axioms half_period
#print axioms linear_period

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaKernelLinearPeriod
