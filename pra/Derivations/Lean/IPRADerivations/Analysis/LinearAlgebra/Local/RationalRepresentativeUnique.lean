import IPRADerivations.Analysis.LinearAlgebra.Local.RationalSelectedGenerator

/-! # Characterizing the representative by the selection test

The original input need not be balanced. To compare two associates,
go back along the inverse of the first unit and forward along the
second. In particular, a selected input is fixed entry by entry. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalBlockAlgebraDeterminant (isRatField)
open RationalDeterminantFamily (boundedEntries)
open RationalIntegralBlocks (integerBasis integerRect)
open RationalOrthogonalBasis (vecZero)
open RationalGaugeMinimum (balanceBound)
open RationalMatrixAlgebra (matEq matEq_symm matEq_trans matMul_congr_left)
open RationalSelectedTests (algMul_assoc)
open RationalStarAlgebraTraceForm (algMul regRep_congr_matEq algCoords_regRep)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D C X Y V W k : PTm n}

theorem representative_unique (field : Γ ⊢[PRAAx] isRatField E e d)
    (base : Γ ⊢[PRAAx] integerBasis E d) (ie : Γ ⊢[PRAAx] integerRect e d one)
    (cap : Γ ⊢[PRAAx] boundedEntries E d d D) (hd : Γ ⊢[PRAAx] le one d)
    (ix : Γ ⊢[PRAAx] integerRect X d one) (live : Γ ⊢[PRAAx] neg (vecZero X d))
    (iy : Γ ⊢[PRAAx] integerRect Y d one)
    (sy : Γ ⊢[PRAAx] selected E e d D (balanceBound d D e) Y)
    (inv : Γ ⊢[PRAAx] inversePair E e d V W)
    (eq : Γ ⊢[PRAAx] matEq (algMul E d X V) Y d one) :
    Γ ⊢[PRAAx] matEq (representative E e d D X) Y d one := by
  ipra_rcases selected_generator field base ie cap hd ix live as ⟨hu,ir,lr,_,sr⟩
  have pair := inverse_mul field.andE₁ base (inverse_symm field.andE₁ hu) inv
  have alg := field.andE₁.andE₁
  have back := associate_cancel alg X hu
  exact selected_unique field base ie cap hd ir iy lr sr sy pair (ipra_chain matEq_trans [
    matEq_symm (algMul_assoc alg (representative E e d D X) (unitInverse E e d (generatorUnit E e d D X)) V),
    matMul_congr_left V d d one (regRep_congr_matEq (E := E) back),
    eq])

theorem representative_fixed (field : Γ ⊢[PRAAx] isRatField E e d)
    (base : Γ ⊢[PRAAx] integerBasis E d) (ie : Γ ⊢[PRAAx] integerRect e d one)
    (cap : Γ ⊢[PRAAx] boundedEntries E d d D) (hd : Γ ⊢[PRAAx] le one d)
    (ix : Γ ⊢[PRAAx] integerRect X d one) (live : Γ ⊢[PRAAx] neg (vecZero X d))
    (sx : Γ ⊢[PRAAx] selected E e d D (balanceBound d D e) X) :
    Γ ⊢[PRAAx] matEq (representative E e d D X) X d one :=
  representative_unique field base ie cap hd ix live ix sx (inverse_identity field.andE₁ ie)
    (algCoords_regRep E e d X field.andE₁.andE₁)

#print axioms representative_unique
#print axioms representative_fixed

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
