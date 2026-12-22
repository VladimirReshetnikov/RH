import IPRADerivations.Analysis.RationalArithmetic.Embeddings.RationalSignedInteger
import IPRADerivations.Analysis.RationalArithmetic.Distances.GaussianRationalMetric

/-! # Bounding a scaled rational square by its cleared price -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalEnergyComparison

open_ipra
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_sq)
open GaussianRationalMetric (comparison_of_cleared)
open RationalSignedInteger (natCode natCode_represents)
open RationalArgmin (rationalLE denominator_positive)
open RationalArithmetic (multiply multiply_value represents)
open RationalRepresentations (represents_multiply scalar_congr)
open RationalSupMetric (numeratorOf denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem square_price {D x R : PTm n}
    (bound : Γ ⊢[PRAAx] le (D*pw (zabs (numeratorOf x)) two) (R*pw (denominatorOf x) two)) :
    Γ ⊢[PRAAx] rationalLE (multiply (natCode D) (multiply x x)) (natCode R) := by
  let a := zabs (numeratorOf x)
  let d := denominatorOf x
  have val : Γ ⊢[PRAAx] represents (multiply (natCode D) (multiply x x))
      (ZT.ofNat (D*(a*a))) (d*d) := by
    refine scalar_congr (.eqRefl _) ?_ (one_mul _)
      (represents_multiply _ _ _ _ _ _ (natCode_represents D) (multiply_value x x))
    apply ZT.derive
    unfold a
    rw [ZT.toZ_mul, ZT.toZ_mul, ZT.toZ_ofNat, ZT.toZ_ofNat, Q.mk_mul, map_mul, zabs_sq]
  exact comparison_of_cleared _ _ _ _ _ _ (Common.one_le_mul _ _ (denominator_positive x)
    (denominator_positive x)) (le_refl one) val (natCode_represents R)
    (le_congr ((congrMul (.eqRefl D) (Common.pw_two a)).eqTrans (one_mul _).eqSymm)
      (congrMul (.eqRefl R) (Common.pw_two d)) bound)

#print axioms square_price

end LeanProofs.IPRA.Analysis.RationalEnergyComparison
