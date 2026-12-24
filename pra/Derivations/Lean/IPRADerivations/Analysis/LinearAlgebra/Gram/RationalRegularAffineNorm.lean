import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalAffineDeterminant
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalRegularAffineLine
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntegralAdjugateAux

/-! # Absolute determinant of a multiplication matrix on an integral line

The degree is the size of the basis. The column X may use any
integral encoding with the same entries as P+iQ. -/

set_option autoImplicit false
set_option maxHeartbeats 950000

namespace LeanProofs.IPRA.Analysis.RationalAffineDeterminant

open_ipra
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (count)
open LeanProofs.IPRA.IntOrder (zabs zabs_congr)
open AffineDifference (total)
open RationalIntegralAdjugate (weight)
open RationalIntegralBlocks (integerBasis integerRect integer_regular)
open RationalMatrixAlgebra (matEq matEq_refl)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalStarAlgebraTraceForm (regRep subst_regRep)
open RationalSupMetric (numeratorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem regular_numerator (E P Q d : PTm 1) (i y : PTm n) {X : PTm n}
    (basis : Γ ⊢[PRAAx] integerBasis (inst1 E y) (inst1 d y))
    (hp : Γ ⊢[PRAAx] integerRect (inst1 P y) (inst1 d y) one)
    (hq : Γ ⊢[PRAAx] integerRect (inst1 Q y) (inst1 d y) one)
    (hx : Γ ⊢[PRAAx] integerRect X (inst1 d y) one)
    (eq : Γ ⊢[PRAAx] matEq X (column (inst1 P y) (inst1 Q y) (inst1 d y) i) (inst1 d y) one) :
    Γ ⊢[PRAAx] ZT.eq (numeratorOf (determinant (regRep (inst1 E y) (inst1 d y) X) (inst1 d y)))
      (total (coeff (regRep E d P) d) (coeff (regRep E d Q) d) (orientation d)
        (inst1 d y) (count (inst1 d y)) zero i y) := by
  have h := numerator_of_matEq (Γ := Γ) (M := regRep (inst1 E y) (inst1 d y) X)
    (regRep E d P) (regRep E d Q) d i y
  simp only [inst1,subst_regRep] at h
  exact h (integer_regular basis hp) (integer_regular basis hq) (integer_regular basis hx)
    (regular_line _ _ eq)

theorem regular_weight {Γ : List (Fm PTm 1)} {E P Q d : PTm 1} (i : PTm 1)
    (basis : Γ ⊢[PRAAx] integerBasis E d)
    (hp : Γ ⊢[PRAAx] integerRect P d one) (hq : Γ ⊢[PRAAx] integerRect Q d one) :
    Γ ⊢[PRAAx] weight (regRep E d (column P Q d i)) d ≐
      zabs (total (coeff (regRep E d P) d) (coeff (regRep E d Q) d) (orientation d)
        d (count d) zero i (var 0)) := by
  have h := regular_numerator (Γ := Γ) (X := column P Q d i) E P Q d i (var 0)
  simp only [inst1_var] at h
  exact zabs_congr (ZT.toZ_eq (h basis hp hq (integer_column i hp hq) (matEq_refl _ _ _)))

#print axioms regular_numerator
#print axioms regular_weight

end LeanProofs.IPRA.Analysis.RationalAffineDeterminant
