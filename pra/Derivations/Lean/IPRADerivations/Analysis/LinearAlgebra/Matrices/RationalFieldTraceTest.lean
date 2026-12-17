import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalEqualizerRank
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalIdentityMetric
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockRank

/-! # One field-linear trace test separates two field matrices

Retract the image of the difference using block elimination. Pairing
the difference with this retraction gives its rational rank. This
avoids testing with matrix units that need not respect the field. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 15000

namespace LeanProofs.IPRA.Analysis

open_ipra
open RationalArgmin (rationalEq rationalLE_congr reflexive)
open RationalBlockAlgebraDeterminant (isRatField isBlockAlgMat isBlockAlgMat_sub)
open RationalDivision (subtract_rationalEq_congr rationalEq_refl subtract_self)
open RationalIdentityMetric (sym pivots)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub matTrace matMul_sub_left matTrace_congr_matEq matTrace_sub)
open RationalOrthogonalBasis (le_of_natCode_le)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B C E a u v h d m : PTm n}

namespace RationalIndependentColumns

theorem equal_of_retraction_trace
    (fix : let D := matSub A B d m
           Γ ⊢[PRAAx] matEq (matMul (matMul D C d m d) D d d m) D d m)
    (eq : Γ ⊢[PRAAx] rationalEq (matTrace (matMul A C d m d) d) (matTrace (matMul B C d m d) d)) :
    Γ ⊢[PRAAx] matEq A B d m := by
  have rank := trace_of_retraction (identityMat d) _ _ d m (sym d) (pivots d) fix
  have diff := (matTrace_congr_matEq (matMul_sub_left (Γ := Γ) A B C d m d)).eqTrans
    (matTrace_sub _ _ d)
  have nil := rank.eqSymm.eqTrans (diff.eqTrans
    ((subtract_rationalEq_congr eq (rationalEq_refl _)).eqTrans (subtract_self _)))
  exact equal_of_zero_rank (sym d) (pivots d)
    (le_antisymm (le_of_natCode_le (rationalLE_congr nil.eqSymm (.eqRefl _) (reflexive _)))
      (zero_le _))

#print axioms equal_of_retraction_trace

end RationalIndependentColumns

namespace RationalBlockRank

def traceTest (A B u v h : PTm n) :=
  fstT (scan (matSub A B (u*h) (v*h)) u v h v)

theorem trace_test_field (field : Γ ⊢[PRAAx] isRatField E a h)
    (ha : Γ ⊢[PRAAx] isBlockAlgMat E a u v h A)
    (hb : Γ ⊢[PRAAx] isBlockAlgMat E a u v h B) :
    Γ ⊢[PRAAx] isBlockAlgMat E a v u h (traceTest A B u v h) :=
  (invariant field (isBlockAlgMat_sub ha hb) (le_refl v)).andE₁

theorem equal_of_field_trace (field : Γ ⊢[PRAAx] isRatField E a h)
    (ha : Γ ⊢[PRAAx] isBlockAlgMat E a u v h A)
    (hb : Γ ⊢[PRAAx] isBlockAlgMat E a u v h B) :
    let W := traceTest A B u v h
    let r := fun X => matTrace (matMul X W (u*h) (v*h) (u*h)) (u*h)
    (Γ ⊢[PRAAx] rationalEq (r A) (r B)) → (Γ ⊢[PRAAx] matEq A B (u*h) (v*h)) := by
  intro W r eq
  have inv := invariant field (isBlockAlgMat_sub ha hb) (le_refl v)
  exact RationalIndependentColumns.equal_of_retraction_trace (fixes_all inv.andE₂.andE₁) eq

#print axioms trace_test_field
#print axioms equal_of_field_trace

end RationalBlockRank
end LeanProofs.IPRA.Analysis
