import IPRADerivations.Analysis.LinearAlgebra.Local.RationalOptimalKernelLift
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantMenu

/-! # Pricing a lift on the auxiliary columns

A verified lift pays the exact valuation row plus its determinant
valuation times the clearing factor. The Smith lift attains the
minimum fee for this row system. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7800

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct

open_ipra
open LeanProofs.IPRA.Analysis
open Products (fact)
open Primes (prime)
open TerminalOriginalPrimeExponent (SourceData)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalDeterminantGramMatrix (gramMatrix)
open RationalBlockMatrices (subMat)
open RationalLocalLattice (hasFullColRank)
open RationalLocalGramBridge (gram_value_eq_hcat_subMat)
open RationalGramDefect (bestShift liftCoefficients liftTest liftCost optimal_kernel_lift
  kernel_lift_minimum)

variable {Γ : List (Fm PTm 1)}

def liftFee (z : SourceData) (p H B T C L h r c : PTm 1) :=
  let m := h*r+c
  let Q := determinant (gramMatrix H B m) m
  let W := two*(z.baseLogDen*z.baseLogDen)*fact z.far
  (valuationRow z Q h r).val p (var 0) +
    ZT.ofNat W * liftCost p T C (subMat B zero (h*r) m c) L (h*r) c

theorem optimal_lift_fee (z : SourceData) (p H B T L h r c : PTm 1)
    (hp : Γ ⊢[PRAAx] prime p) (size : Γ ⊢[PRAAx] le (h*r+c) L)
    (rank : Γ ⊢[PRAAx] hasFullColRank p T L (h*r+c))
    (metric : Γ ⊢[PRAAx] nonzero (determinant H (h*r+c)))
    (basis : Γ ⊢[PRAAx] nonzero (determinant B (h*r+c))) :
    let m := h*r+c
    let Y := subMat B zero zero m (h*r)
    let Z := subMat B zero (h*r) m c
    let C := liftCoefficients p T Y Z L (h*r) c
    Γ ⊢[PRAAx] liftTest p T C Y Z L (h*r) c ⋏
      ZT.eq (menuFee z p H B T L h r c (bestShift p T B L (h*r) c))
        (liftFee z p H B T C L h r c) := by
  intro m Y Z C
  have split := gram_value_eq_hcat_subMat p H B (h*r) c hp metric basis
  have lift := optimal_kernel_lift p T Y Z L (h*r) c hp size rank split.andE₁
  have price := minimum_menu_fee z p H B T L h r c (ZT.ofNat zero) hp size rank metric basis
  refine .andI lift.andE₁ (ZT.derive ?_)
  unfold liftFee
  rw [ZT.toZ_eq price.andE₂.andE₁,ZT.toZ_add,ZT.toZ_add,ZT.toZ_mul,ZT.toZ_mul,ZT.toZ_eq lift.andE₂]
  rfl

theorem menu_le_lift_fee (z : SourceData) (p H B T C L h r c : PTm 1)
    (hp : Γ ⊢[PRAAx] prime p) (size : Γ ⊢[PRAAx] le (h*r+c) L)
    (rank : Γ ⊢[PRAAx] hasFullColRank p T L (h*r+c))
    (metric : Γ ⊢[PRAAx] nonzero (determinant H (h*r+c)))
    (basis : Γ ⊢[PRAAx] nonzero (determinant B (h*r+c)))
    (test : Γ ⊢[PRAAx] liftTest p T C (subMat B zero zero (h*r+c) (h*r))
      (subMat B zero (h*r) (h*r+c) c) L (h*r) c) :
    Γ ⊢[PRAAx] zle (menuFee z p H B T L h r c (bestShift p T B L (h*r) c))
      (liftFee z p H B T C L h r c) := by
  have split := gram_value_eq_hcat_subMat p H B (h*r) c hp metric basis
  have low := kernel_lift_minimum p T C _ _ L (h*r) c hp size rank split.andE₁ test
  have best := optimal_lift_fee z p H B T L h r c hp size rank metric basis
  refine PolynomialBisection.zle_congr (ZT.toZ_eq best.andE₂).symm rfl ?_
  unfold liftFee
  ipra_zle 𝔞 (two*(z.baseLogDen*z.baseLogDen)*fact z.far) * zsl low

#print axioms optimal_lift_fee
#print axioms menu_le_lift_fee

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct
