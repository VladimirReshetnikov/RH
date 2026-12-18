import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCoordinateProjection
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSignedEnergy
import IPRADerivations.Foundations.FilteredEnumerationCode

/-! # The trace of a coordinate projection counts the selected entries -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalCoordinateProjection

open_ipra
open LeanProofs.IPRA.Foundations.BoundedReflection (sgB inst2_sgB)
open LeanProofs.IPRA.Foundations.FilteredEnumerationCode (count)
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalFiniteSum (term subst_term)
open RationalGramDiagonal (weight_read)
open RationalMatrixAlgebra (diagMat_diag)
open RationalMatrixTraceAndProjectors (matTrace diagSumBody inst2_diagSumBody)
open RationalSignedEnergy (natural_sum)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem sign_indicator (w : PTm 2) (N t : PTm n) :
    Γ ⊢[PRAAx] indicator (sgB w) N t := by
  unfold indicator
  ipra_enter [_hi] using [subst_inst2]
  rw [inst2_sgB]
  ipra_scope i sh Δ shifting [t]
  ipra_cases Common.sg_zero_or_one (inst2 w i t') as [h,h]
  · exact (congrMul h (.eqRefl _)).eqTrans ((zero_mul _).eqTrans h.eqSymm)
  · exact (congrMul h (.eqRefl _)).eqTrans (one_mul _)

theorem mask_count (w : PTm 2) (N t : PTm n) :
    Γ ⊢[PRAAx] matTrace (mask (sgB w) N t) N ≐ natCode (count w N t) := by
  refine natural_sum diagSumBody (sgB w) _ _ _ ?_
  ipra_enter [hi] using [subst_term,subst_natCode,subst_inst2,subst_mask]
  rw [term,inst2_diagSumBody]
  exact (diagMat_diag _ _ _ _ hi hi (.eqRefl _)).eqTrans (weight_read _ _ _ _ hi)

#print axioms sign_indicator
#print axioms mask_count

end LeanProofs.IPRA.Analysis.RationalCoordinateProjection
