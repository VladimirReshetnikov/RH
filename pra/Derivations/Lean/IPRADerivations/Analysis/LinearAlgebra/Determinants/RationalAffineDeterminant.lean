import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalAffineExpansion
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalImageTransport
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalMatrixAlgebra
import IPRADerivations.Analysis.RationalArithmetic.Representations.RationalRepresentationOrder

/-! # The signed numerator of an integral determinant along a line

The matrix can be given by any integral representative of P+iQ.
This permits a subsequent change to a multiplication matrix obtained
from coordinates in an integral basis. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalAffineDeterminant

open_ipra
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (count)
open AffineDifference (total)
open RationalArithmetic (represents)
open RationalDeterminantPrimeIntegral (integerMatrix determinant_denominator_one)
open RationalIntegralBlocks (integer_add)
open RationalImageTransport (integer_scale)
open RationalMatrixAlgebra (matEq determinant_congr_matEq matEq_refl)
open RationalRepresentationOrder (represents_of_rationalEq)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSupMetric (numeratorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem integer_line {P Q d : PTm n} (i : PTm n) (hp : Γ ⊢[PRAAx] integerMatrix P d)
    (hq : Γ ⊢[PRAAx] integerMatrix Q d) : Γ ⊢[PRAAx] integerMatrix (line P Q d i) d :=
  integer_add hp (integer_scale i hq)

theorem numerator_of_matEq (P Q d : PTm 1) (i y : PTm n) {M : PTm n}
    (hp : Γ ⊢[PRAAx] integerMatrix (inst1 P y) (inst1 d y))
    (hq : Γ ⊢[PRAAx] integerMatrix (inst1 Q y) (inst1 d y))
    (hm : Γ ⊢[PRAAx] integerMatrix M (inst1 d y))
    (eq : Γ ⊢[PRAAx] matEq M (line (inst1 P y) (inst1 Q y) (inst1 d y) i)
      (inst1 d y) (inst1 d y)) :
    Γ ⊢[PRAAx] ZT.eq (numeratorOf (determinant M (inst1 d y)))
      (total (coeff P d) (coeff Q d) (orientation d) (inst1 d y) (count (inst1 d y)) zero i y) := by
  have h := represents_of_rationalEq (determinant_congr_matEq _ _ _ eq) (expansion P Q d i y hp hq)
  have den := determinant_denominator_one _ _ hm
  ipra_lc [represents] -ZT.toZ_eq h +
    ZT.toZ Γ (total (coeff P d) (coeff Q d) (orientation d) (inst1 d y) (count (inst1 d y)) zero i y) *
      natEq den

theorem numerator {Γ : List (Fm PTm 1)} {P Q d : PTm 1} (i : PTm 1)
    (hp : Γ ⊢[PRAAx] integerMatrix P d) (hq : Γ ⊢[PRAAx] integerMatrix Q d) :
    Γ ⊢[PRAAx] ZT.eq (numeratorOf (determinant (line P Q d i) d))
      (total (coeff P d) (coeff Q d) (orientation d) d (count d) zero i (var 0)) := by
  have h := numerator_of_matEq (Γ := Γ) (M := line P Q d i) P Q d i (var 0)
  simp only [inst1_var] at h
  exact h hp hq (integer_line i hp hq) (matEq_refl _ _ _)

#print axioms integer_line
#print axioms numerator_of_matEq
#print axioms numerator

end LeanProofs.IPRA.Analysis.RationalAffineDeterminant
