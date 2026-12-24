import IPRADerivations.Analysis.LinearAlgebra.Local.RationalSelectionTest

/-! # Uniqueness of the chosen representative in a unit orbit

Coverage upgrades a comparison with the fixed list to a comparison
with every balanced associate. Applying it also to the inverse unit
forces the two selected columns to agree entry by entry. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.SignedLex (lex subst_lex)
open RationalColumnComparison (reader column_congr)
open RationalBlockAlgebraDeterminant (isRatField)
open RationalDeterminantFamily (boundedEntries)
open RationalIntegralBlocks (integerBasis integerRect)
open RationalOrthogonalBasis (vecZero)
open RationalColumnComparison (column_antisymm)
open RationalColumnSearch (index)
open RationalMatrixAlgebra (matEq matEq_refl matEq_symm matEq_trans matMul_congr_left)
open RationalPositiveDefiniteEquivalence (vecZero_congr_matEq)
open RationalStarAlgebraTraceForm (algMul regRep_congr_matEq)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D C X Y V W k : PTm n}

theorem trial_coverage (field : Γ ⊢[PRAAx] isRatField E e d)
    (base : Γ ⊢[PRAAx] integerBasis E d) (ie : Γ ⊢[PRAAx] integerRect e d one)
    (cap : Γ ⊢[PRAAx] boundedEntries E d d D) (hd : Γ ⊢[PRAAx] le one d)
    (ix : Γ ⊢[PRAAx] integerRect X d one) (iy : Γ ⊢[PRAAx] integerRect Y d one)
    (live : Γ ⊢[PRAAx] neg (vecZero X d))
    (bx : Γ ⊢[PRAAx] balanced E d C X) (by' : Γ ⊢[PRAAx] balanced E d C Y)
    (inv : Γ ⊢[PRAAx] inversePair E e d V W)
    (eq : Γ ⊢[PRAAx] matEq (algMul E d X V) Y d one) :
    let j := index V d (transitionBound d D C)
    let Z := trial E e d D C X j
    Γ ⊢[PRAAx] lt j (trials d D C) ⋏ balanced E d C Z ⋏ matEq Z Y d one := by
  have a := balanced_coverage field base ie cap hd ix iy live bx by' inv eq
  have iz := trial_integral D C (index V d (transitionBound d D C)) field.andE₁.andE₁ base ie ix
  exact .andI a.andE₁ (.andI (balanced_congr iy iz (matEq_symm a.andE₂) by') a.andE₂)

theorem selected_le (field : Γ ⊢[PRAAx] isRatField E e d)
    (base : Γ ⊢[PRAAx] integerBasis E d) (ie : Γ ⊢[PRAAx] integerRect e d one)
    (cap : Γ ⊢[PRAAx] boundedEntries E d d D) (hd : Γ ⊢[PRAAx] le one d)
    (ix : Γ ⊢[PRAAx] integerRect X d one) (iy : Γ ⊢[PRAAx] integerRect Y d one)
    (live : Γ ⊢[PRAAx] neg (vecZero X d))
    (sx : Γ ⊢[PRAAx] selected E e d D C X) (by' : Γ ⊢[PRAAx] balanced E d C Y)
    (inv : Γ ⊢[PRAAx] inversePair E e d V W)
    (eq : Γ ⊢[PRAAx] matEq (algMul E d X V) Y d one) :
    Γ ⊢[PRAAx] lex reader X Y d := by
  ipra_rcases trial_coverage field base ie cap hd ix iy live sx.andE₁ by' inv eq as ⟨hj,bz,hz⟩
  exact column_congr ix (trial_integral D C _ field.andE₁.andE₁ base ie ix) ix iy
    (matEq_refl X d one) hz (selected_at sx hj bz)

theorem selected_unique (field : Γ ⊢[PRAAx] isRatField E e d)
    (base : Γ ⊢[PRAAx] integerBasis E d) (ie : Γ ⊢[PRAAx] integerRect e d one)
    (cap : Γ ⊢[PRAAx] boundedEntries E d d D) (hd : Γ ⊢[PRAAx] le one d)
    (ix : Γ ⊢[PRAAx] integerRect X d one) (iy : Γ ⊢[PRAAx] integerRect Y d one)
    (live : Γ ⊢[PRAAx] neg (vecZero X d))
    (sx : Γ ⊢[PRAAx] selected E e d D C X) (sy : Γ ⊢[PRAAx] selected E e d D C Y)
    (inv : Γ ⊢[PRAAx] inversePair E e d V W)
    (eq : Γ ⊢[PRAAx] matEq (algMul E d X V) Y d one) :
    Γ ⊢[PRAAx] matEq X Y d one := by
  have alg := field.andE₁.andE₁
  have rev := matEq_trans
    (matMul_congr_left W d d one (regRep_congr_matEq (E := E) (matEq_symm eq)))
    (associate_cancel alg X inv)
  have ly : Γ ⊢[PRAAx] neg (vecZero Y d) :=
    .impI ((associate_nonzero alg inv live).wk.impE
      (vecZero_congr_matEq (matEq_symm eq).wk Prf.hyp0))
  exact column_antisymm ix iy
    (selected_le field base ie cap hd ix iy live sx sy.andE₁ inv eq)
    (selected_le field base ie cap hd iy ix ly sy sx.andE₁ (inverse_symm field.andE₁ inv) rev)

#print axioms trial_coverage
#print axioms selected_le
#print axioms selected_unique

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
