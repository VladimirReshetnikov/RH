import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalStarAlgebraTraceForm
import IPRADerivations.Foundations.NegativeTranslation

/-! # Retained formulas for rational algebra tables

Matrix equality uses two bounded universal quantifiers with
quantifier-free rational equality. The unit, associativity and
commutativity laws add only further guarded universal quantifiers. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.NegativeTranslation (Retained)
open RationalMatrixAlgebra (matEq)
open RationalStarAlgebraTraceForm (isRatAlg isCommRatAlg)

variable {n : ℕ}

theorem retained_matEq (A B r s : PTm n) : Retained (matEq A B r s) :=
  .all (.imp (.qf trivial) (.all (.qf ⟨trivial,trivial⟩)))

theorem retained_alg (E e d : PTm n) : Retained (isRatAlg E e d) :=
  .and (.all (.imp (.qf trivial) (retained_matEq _ _ _ _)))
    (.and (retained_matEq _ _ _ _)
      (.all (.imp (.qf trivial) (.all (.imp (.qf trivial) (retained_matEq _ _ _ _))))))

theorem retained_comm_alg (E e d : PTm n) : Retained (isCommRatAlg E e d) :=
  .and (retained_alg E e d)
    (.all (.imp (.qf trivial) (.all (.imp (.qf trivial) (retained_matEq _ _ _ _)))))

#print axioms retained_matEq
#print axioms retained_alg
#print axioms retained_comm_alg

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
