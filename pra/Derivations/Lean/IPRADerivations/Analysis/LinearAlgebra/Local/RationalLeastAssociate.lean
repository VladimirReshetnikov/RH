import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCandidateFamily
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalSelectionUnique

/-! # A least balanced associate of a balanced input

The minimum is attained by a unit. Every balanced associate appears
at a trial index where the fallback is inactive, so the minimum
precedes it in signed lexicographic order. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalBlockAlgebraDeterminant (isRatField)
open RationalDeterminantFamily (boundedEntries)
open RationalIntegralBlocks (integerBasis integerRect)
open RationalOrthogonalBasis (vecZero)
open LeanProofs.IPRA.Foundations.SignedLex (lex subst_lex)
open RationalColumnComparison (reader column_congr)
open RationalMatrixAlgebra (matEq matEq_of_eq matEq_refl matEq_trans)
open RationalStarAlgebraTraceForm (algMul isRatAlg)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D C X Y V W k : PTm n}

def minimumUnit (E e d D C X : PTm n) :=
  choiceUnit E e d D C X (candidateIndex E e d D C X)

ipra_subst minimumUnit [subst_choiceUnit,subst_candidateIndex]

theorem minimum_unit (D C X : PTm n) (alg : Γ ⊢[PRAAx] isRatAlg E e d)
    (base : Γ ⊢[PRAAx] integerBasis E d) (ie : Γ ⊢[PRAAx] integerRect e d one) :
    let U := minimumUnit E e d D C X
    Γ ⊢[PRAAx] inversePair E e d U (unitInverse E e d U) :=
  choice_unit D C X (candidateIndex E e d D C X) alg base ie

theorem minimum_integral (D C : PTm n) (alg : Γ ⊢[PRAAx] isRatAlg E e d)
    (base : Γ ⊢[PRAAx] integerBasis E d) (ie : Γ ⊢[PRAAx] integerRect e d one)
    (ix : Γ ⊢[PRAAx] integerRect X d one) :
    Γ ⊢[PRAAx] integerRect (minimum E e d D C X) d one :=
  integer_product base ix (minimum_unit D C X alg base ie).andE₁

theorem minimum_le (field : Γ ⊢[PRAAx] isRatField E e d)
    (base : Γ ⊢[PRAAx] integerBasis E d) (ie : Γ ⊢[PRAAx] integerRect e d one)
    (cap : Γ ⊢[PRAAx] boundedEntries E d d D) (hd : Γ ⊢[PRAAx] le one d)
    (ix : Γ ⊢[PRAAx] integerRect X d one) (live : Γ ⊢[PRAAx] neg (vecZero X d))
    (bx : Γ ⊢[PRAAx] balanced E d C X)
    (iy : Γ ⊢[PRAAx] integerRect Y d one) (by' : Γ ⊢[PRAAx] balanced E d C Y)
    (inv : Γ ⊢[PRAAx] inversePair E e d V W)
    (eq : Γ ⊢[PRAAx] matEq (algMul E d X V) Y d one) :
    Γ ⊢[PRAAx] lex reader (minimum E e d D C X) Y d := by
  ipra_rcases trial_coverage field base ie cap hd ix iy live bx by' inv eq as ⟨hj,bz,hz⟩
  have alg := field.andE₁.andE₁
  have im := minimum_integral D C alg base ie ix
  have ic := integer_product base ix (choice_unit D C X (RationalColumnSearch.index V d (transitionBound d D C)) alg base ie).andE₁
  exact column_congr im ic im iy (matEq_refl _ _ _)
    (matEq_trans (matEq_of_eq (candidate_eq_trial bz)) hz) (candidate_le E e X hj)

#print axioms minimum_unit
#print axioms minimum_integral
#print axioms minimum_le

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
