import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalColumnComparison
import IPRADerivations.Foundations.SignedLexTransitivity

/-! # Lexicographic order on integral columns

For integral columns a tie on all signed entries is exactly matrix
equality. Either column may therefore be replaced by a different
table representing the same column. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalColumnComparison

open_ipra
open LeanProofs.IPRA.Foundations.SignedLex
open RationalIntegralBlocks (integerRect subst_integerRect)
open RationalMatrixAlgebra (matEq subst_matEq)

variable {n : ℕ} {Γ : List (Fm PTm n)} {X Y U V d i q : PTm n}

theorem same_coord (X Y i : PTm n) :
    same reader X Y i = ZT.eq (coord X i) (coord Y i) := by
  rw [same,entry_reader,entry_reader]

theorem weak_coord (X Y i : PTm n) :
    weak reader X Y i = zle (coord X i) (coord Y i) := by
  rw [weak,entry_reader,entry_reader]

theorem agree_of_matEq (ix : Γ ⊢[PRAAx] integerRect X d one)
    (iy : Γ ⊢[PRAAx] integerRect Y d one)
    (h : Γ ⊢[PRAAx] matEq X Y d one) :
    Γ ⊢[PRAAx] agree reader X Y d := by
  unfold agree
  ipra_enter [hi] with [ix,iy,h] using [subst_integerRect,subst_matEq,subst_same]
  rw [same_coord]
  exact coord_eq ix iy h hi

theorem column_antisymm (ix : Γ ⊢[PRAAx] integerRect X d one)
    (iy : Γ ⊢[PRAAx] integerRect Y d one)
    (h : Γ ⊢[PRAAx] lex reader X Y d) (k : Γ ⊢[PRAAx] lex reader Y X d) :
    Γ ⊢[PRAAx] matEq X Y d one :=
  matEq_of_coord_eq ix iy (lex_antisymm h k)

theorem column_congr (ix : Γ ⊢[PRAAx] integerRect X d one)
    (iy : Γ ⊢[PRAAx] integerRect Y d one)
    (iu : Γ ⊢[PRAAx] integerRect U d one) (iv : Γ ⊢[PRAAx] integerRect V d one)
    (a : Γ ⊢[PRAAx] matEq X U d one) (b : Γ ⊢[PRAAx] matEq Y V d one)
    (h : Γ ⊢[PRAAx] lex reader X Y d) :
    Γ ⊢[PRAAx] lex reader U V d :=
  lex_congr (agree_of_matEq ix iu a) (agree_of_matEq iy iv b) h

#print axioms same_coord
#print axioms weak_coord
#print axioms agree_of_matEq
#print axioms column_antisymm
#print axioms column_congr

end LeanProofs.IPRA.Analysis.RationalColumnComparison
