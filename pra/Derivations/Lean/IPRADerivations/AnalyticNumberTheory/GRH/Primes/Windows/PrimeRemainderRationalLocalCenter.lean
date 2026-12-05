import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderPhysicalLocalTail
import IPRADerivations.Analysis.Euler.Integration.Incomplete.IntegerValues.GaussianEulerIncompleteFactorialDenominator

/-! Every positive rational physical center can use the original cubic
mesh interface. This representation leaves the independent fine step
and the separate geometric integer scale free. -/

set_option autoImplicit false
set_option maxHeartbeats 320000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderRationalLocalCenter

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianDominantPairAlgebra (radiusPoint radius_congr)
open GaussianEulerIncompleteFactorialDenominator (radius_add_same radius_rescale)
open GaussianRationalHorner (positive_product qadd)
open GaussianRationalSyntheticDivision (qadd_congr)
open PrimeRemainderPhysicalGermScale (normalizedSample)
open PrimeRemainderPhysicalLocalTail (normalizedLocalPoint physicalPoint)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The cubic-mesh numerator for the exact rational physical offset P/Q
at the cubic-mesh parameter a=Q. -/
def cubicNumerator (P Q : PTm n) : PTm n := P*pw Q two

theorem numerator_positive (P Q : PTm n) (hP : Γ ⊢[PRAAx] le one P) (hQ : Γ ⊢[PRAAx] le one Q) :
    Γ ⊢[PRAAx] le one (cubicNumerator P Q) :=
  positive_product P (pw Q two) hP (pw_one_le hQ two)

private theorem cube_factor (Q : PTm n) : Γ ⊢[PRAAx] pw Q (num 3) ≐ Q*pw Q two :=
  (pw_succ Q two).eqTrans (mul_comm (pw Q two) Q)

/-- The original chart condition on g/a³ is precisely the corresponding
condition on the rational numerator and denominator. -/
theorem center_threshold_iff (P Q T : PTm n) (hQ : Γ ⊢[PRAAx] le one Q) :
    Γ ⊢[PRAAx] Fm.iff (le (cubicNumerator P Q*T) (pw Q (num 3))) (le (P*T) Q) := by
  let W := pw Q two
  have left : Γ ⊢[PRAAx] cubicNumerator P Q*T ≐ (P*T)*W := by
    unfold cubicNumerator W
    ipra_ring
  have right := cube_factor (Γ := Γ) Q
  refine .andI (.impI ?_) (.impI ?_)
  · exact Common.mul_cancel_le (pw_one_le hQ two).wk
      (le_congr (left.eqTrans (mul_comm (P*T) W)).wk (right.eqTrans (mul_comm Q W)).wk Prf.hyp0)
  · exact le_congr left.eqSymm.wk right.eqSymm.wk (mul_le_mul_right W Prf.hyp0)

theorem physical_center (P Q : PTm n) (hQ : Γ ⊢[PRAAx] le one Q) :
    Γ ⊢[PRAAx] radiusPoint (cubicNumerator P Q) (pw Q (num 3)) ≐ radiusPoint P Q :=
  (radius_congr (.eqRefl _) (cube_factor Q)).eqTrans
    (radius_rescale P Q (pw Q two) hQ (pw_one_le hQ two))

theorem normalized_center (P Q B : PTm n) (hQ : Γ ⊢[PRAAx] le one Q) :
    Γ ⊢[PRAAx] normalizedSample B Q (cubicNumerator P Q) ≐ radiusPoint (P*B) Q := by
  have numerator : Γ ⊢[PRAAx] cubicNumerator P Q*B ≐ (P*B)*pw Q two := by
    unfold cubicNumerator
    ipra_ring
  exact (radius_congr numerator (cube_factor Q)).eqTrans
    (radius_rescale (P*B) Q (pw Q two) hQ (pw_one_le hQ two))

/-- The refined physical node is the rational center plus its
independent increment. -/
theorem physical_node (P Q S j : PTm n) (hQ : Γ ⊢[PRAAx] le one Q) :
    Γ ⊢[PRAAx] physicalPoint Q (cubicNumerator P Q) S j ≐
      qadd (radiusPoint P Q) (radiusPoint j S) :=
  qadd_congr (physical_center P Q hQ) (.eqRefl _)

theorem normalized_node (P Q B S j : PTm n) (hQ : Γ ⊢[PRAAx] le one Q) :
    Γ ⊢[PRAAx] normalizedLocalPoint B Q (cubicNumerator P Q) S j ≐
      qadd (radiusPoint (P*B) Q) (radiusPoint (j*B) S) :=
  qadd_congr (normalized_center P Q B hQ) (.eqRefl _)

/-- Repack each refined node as a single cubic-coordinate witness for
the existing strict-right Euler mean interface. -/
theorem repack_node (P Q S j : PTm n) (hQ : Γ ⊢[PRAAx] le one Q) (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] physicalPoint Q (cubicNumerator P Q) S j ≐
      radiusPoint (cubicNumerator (P*S+j*Q) (Q*S)) (pw (Q*S) (num 3)) := by
  have left := (radius_rescale (Γ := Γ) P Q S hQ hS).eqSymm
  have right : Γ ⊢[PRAAx] radiusPoint j S ≐ radiusPoint (j*Q) (Q*S) :=
    (radius_rescale j S Q hS hQ).eqSymm.eqTrans (radius_congr (.eqRefl _) (mul_comm S Q))
  exact (physical_node P Q S j hQ).eqTrans
    ((qadd_congr left right).eqTrans ((radius_add_same (P*S) (j*Q) (Q*S) (positive_product Q S hQ hS)).eqTrans
      (physical_center (P*S+j*Q) (Q*S) (positive_product Q S hQ hS)).eqSymm))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderRationalLocalCenter
