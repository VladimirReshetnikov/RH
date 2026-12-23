import IPRADerivations.Algebra.FiniteFields.Words.FieldRectangle
import IPRADerivations.Algebra.FiniteFields.Words.CompanionInverse
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedHankelCommutant
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedCopiesInverse

/-! # A nondegenerate symmetric pairing for a finite field

One matrix K identifies the column action of every field scalar with
its dual. In degree one K is the identity even if the distinguished
element of the field is zero. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.Algebra.FiniteFields

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField (valid pos base)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

variable {n : ℕ} {Γ : List (Fm PTm n)} {p f H x : PTm n}

def fieldHankel (p f H : PTm n) := lineRows p f (transpose p f f (companionMatrix p f H))

ipra_subst fieldHankel [subst_lineRows,subst_transpose,subst_companionMatrix]

theorem fieldHankel_lt (h : Γ ⊢[PRAAx] valid p f H) :
    Γ ⊢[PRAAx] lt (fieldHankel p f H) (size p f f) :=
  krylov_lt _ _ _ _ (pos h)

private theorem companion_double_transpose (h : Γ ⊢[PRAAx] valid p f H) :
    Γ ⊢[PRAAx] companion p f (transpose p f f (transpose p f f (companionMatrix p f H))) := by
  have hc : Γ ⊢[PRAAx] lt (companionMatrix p f H) (size p f f) := matrix_lt _ h
  ipra_rw [transpose_transpose (pos h) hc] using [subst_companion]
  exact companion_matrix h

theorem fieldHankel_symmetric (h : Γ ⊢[PRAAx] valid p f H) :
    Γ ⊢[PRAAx] transpose p f f (fieldHankel p f H) ≐ fieldHankel p f H :=
  hankel_symmetric (pos h) (companion_double_transpose h) (row_lt _ _ _ _ (pos h))

theorem fieldHankel_scalar (h : Γ ⊢[PRAAx] valid p f H) (hx : Γ ⊢[PRAAx] lt x (pw p f)) :
    let K := fieldHankel p f H
    let M := multiplicationMatrix p f H x
    Γ ⊢[PRAAx] mul p f f f K (transpose p f f M) ≐ mul p f f f M K :=
  (hankel_commutant (pos h) (companion_double_transpose h) (row_lt _ _ _ _ (pos h))
    (scalar_dual_commutes h hx)).eqTrans
      (mul_eq _ _ _ _ (transpose_transpose (pos h) (matrix_lt x h)) (.eqRefl _))

theorem fieldHankel_basis (h : Γ ⊢[PRAAx] valid p f H) :
    let K := fieldHankel p f H
    Γ ⊢[PRAAx] basisChange p f K (frameInverse p f f K) := by
  dsimp only
  ipra_cases (eq_or_ne f one) as [linear,higher] with [h]
  · have e := lineRows_linear (base h) linear (transpose_lt _ _ (companionMatrix p f H) (pos h))
    have q := (basisChange_unit f (base h)).andE₂
    have g := frameTest_of q.andE₁ ((mul_eq _ _ _ _ (.eqRefl _) e).eqTrans q.andE₂)
    exact .andI (fieldHankel_lt h) (frameInverse_spec g)
  have g := frameTest_of (matrix_lt _ h) (companion_inverse h (.impI (higher.wk.impE Prf.hyp0.andE₁)))
  exact (companion_self_dual (base h) h.andE₂.andE₁ (matrix_lt _ h) g (companion_matrix h)).andE₁

theorem fieldHankel_copies (r : PTm n) (h : Γ ⊢[PRAAx] valid p f H) :
    let K := fieldHankel p f H
    Γ ⊢[PRAAx] basisChange p (f*r) (copies p f r K) (copies p f r (frameInverse p f f K)) :=
  .andI (copies_lt _ _ _ (pos h)) (.andI (copies_lt _ _ _ (pos h))
    (copies_inverse r (base h) h.andE₂.andE₁ (fieldHankel_basis h).andE₂.andE₂))

#print axioms fieldHankel_lt
#print axioms fieldHankel_symmetric
#print axioms fieldHankel_scalar
#print axioms fieldHankel_basis
#print axioms fieldHankel_copies

end LeanProofs.IPRA.Algebra.FiniteFields
