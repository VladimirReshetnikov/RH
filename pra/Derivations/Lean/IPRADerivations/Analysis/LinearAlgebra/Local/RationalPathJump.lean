import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPathKey
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKeyUnit

/-! # Unit multipliers for the jumps of the path

At a positive index i the least matching position is one above
the next index. The two columns at the matching positions have
equal keys, so the transition is an integral unit. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalGaugeMinimum

open_ipra
open RationalBlockAlgebraDeterminant (isRatField)
open RationalDeterminantFamily (boundedEntries)
open RationalIntegralBlocks (integerBasis integerRect subst_integerRect integer_regular)
open RationalIntegralRepresentation (subst_norm)
open RationalOrthogonalBasis (vecZero subst_vecZero)
open RationalStarAlgebraTraceForm (regRep)
open LeanProofs.IPRA.Foundations.KeyDescent (nextIndex subst_nextIndex nextIndex_spec nextIndex_zero)
open RationalColumnKey (transition subst_transition unit_of_key)
open RationalIntegralRepresentation (norm_nonzero)
open RationalMatrixAlgebra (matEq)
open RationalStarAlgebraTraceForm (algMul subst_regRep)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G d e i : PTm n} {E D a u w : PTm n}

def jump (E e d D a i : PTm n) := nextIndex labels i (params E e d D a)

ipra_subst jump [subst_nextIndex,subst_params]

theorem jump_zero (E e d D a : PTm n) :
    Γ ⊢[PRAAx] jump E e d D a zero ≐ zero :=
  nextIndex_zero _ _

theorem jump_match (E e d D a : PTm n) (hi : Γ ⊢[PRAAx] le one i) :
    Γ ⊢[PRAAx] label E e d D a (succ (jump E e d D a i)) ≐ label E e d D a i :=
  (labels_at _ _ _ _ _ _).eqSymm.eqTrans
    ((nextIndex_spec labels (params E e d D a) hi).andE₂.eqTrans (labels_at _ _ _ _ _ _))

theorem jump_unit (field : Γ ⊢[PRAAx] isRatField E e d)
    (base : Γ ⊢[PRAAx] integerBasis E d) (cap : Γ ⊢[PRAAx] boundedEntries E d d D)
    (ia : Γ ⊢[PRAAx] integerRect a d one) (hd : Γ ⊢[PRAAx] le one d)
    (ie : Γ ⊢[PRAAx] integerRect e d one) (live : Γ ⊢[PRAAx] neg (vecZero e d))
    (hi : Γ ⊢[PRAAx] le one i) :
    let G := regRep E d a
    let X := column G d e (succ (jump E e d D a i))
    let Y := column G d e i
    let V := transition E e d X Y
    let W := transition E e d Y X
    Γ ⊢[PRAAx] integerRect V d one ⋏ integerRect W d one ⋏
      matEq (algMul E d X V) Y d one ⋏ matEq (algMul E d Y W) X d one ⋏
      matEq (algMul E d V W) e d one ⋏ matEq (algMul E d W V) e d one := by
  have ig := integer_regular base ia
  let j := jump E e d D a i
  have x := column_spec (succ j) ig ie live
  have y := column_spec i ig ie live
  exact unit_of_key field.andE₁.andE₁ base ie x.andE₁ y.andE₁
    (norm_nonzero field x.andE₂) (column_norm field base cap ia hd ie live (Common.one_le_succ j))
    (norm_nonzero field y.andE₂) (column_norm field base cap ia hd ie live hi)
    (jump_match E e d D a hi)

#print axioms subst_jump
#print axioms jump_zero
#print axioms jump_match
#print axioms jump_unit

end LeanProofs.IPRA.Analysis.RationalGaugeMinimum
