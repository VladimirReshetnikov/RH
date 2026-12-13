import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaKernelAddition
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaPeakColumns
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaLatticeIsolation

/-! At any zero of sigma the addition relation becomes an exact product formula with a computably invertible constant, uniformly in the other point. -/

set_option autoImplicit false
set_option maxHeartbeats 340000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaZeroShift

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

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem square_vanishes (B d H : PTm n) (r s : ZT n)
    (hz : Γ ⊢[PRAAx] vanishes B d H r s) :
    Γ ⊢[PRAAx] crossEquivalent kernelF zeroF (square B d H r s) zero := by
  unfold vanishes at hz
  ipra_name_ring with [hz] using [kernelF,square]

theorem pivot (B d H : PTm n) (r s : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (hz : Γ ⊢[PRAAx] vanishes B d H r s) :
    Γ ⊢[PRAAx] apart columnF (originCost B d H r s) (originColumn B d H r s) := by
  have vanish : Γ ⊢[PRAAx] crossEquivalent columnF zeroF (halfColumn B d H r s) zero := by
    ipra_name_ring with [square_vanishes B d H r s hz,scale_name B d H hB hd]
      using [columnF,halfColumn]
  refine .orE (columns B d H r s hB hd) Prf.hyp0 ?_
  exact .botE _ ((excludes_zero _ _ _ zero (half_name B d H r s hB.wk hd.wk) Prf.hyp0).impE vanish.wk)

theorem product (B d H : PTm n) (a b r s : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (hz : Γ ⊢[PRAAx] vanishes B d H r s) :
    Γ ⊢[PRAAx] crossEquivalent kernelF termF (kernel B d H a b r s) (term B d H a b r s) := by
  refine cross_trans _ _ _ _ _ _ (addition B d H a b r s hB hd) ?_
  ipra_name_ring with [square_vanishes B d H r s hz,square_name B d H a b hB hd,
    origin_name B d H a b hB hd,origin_name B d H r s hB hd] using [detF,det,termF,term]

#print axioms square_vanishes
#print axioms pivot
#print axioms product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaZeroShift
