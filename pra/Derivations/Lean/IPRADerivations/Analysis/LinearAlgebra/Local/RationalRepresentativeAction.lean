import IPRADerivations.Analysis.LinearAlgebra.Local.RationalRepresentativeUnique

/-! # Unit action and dilation on the chosen representative

Changing the input by a unit gives the same representative. Scaling
by a positive integer scales the representative by that integer. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalBlockAlgebraDeterminant (isRatField)
open RationalDeterminantFamily (boundedEntries)
open RationalIntegralBlocks (integerBasis integerRect)
open RationalOrthogonalBasis (vecZero)
open RationalColumnHeight (height_zero height_pos height_scale)
open RationalGaugeMinimum (balanceBound)
open RationalImageTransport (integer_scale)
open RationalLocalInversion (scaleMat)
open RationalMatrixAlgebra (matEq matEq_refl matEq_symm matEq_trans matMul_congr_left)
open RationalPositiveDefiniteEquivalence (vecZero_congr_matEq)
open RationalSelectedTests (algMul_assoc)
open RationalSignedInteger (natCode)
open RationalStarAlgebraTraceForm (algMul regRep_congr_matEq)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D C X Y V W k : PTm n} {q : PTm n}

theorem representative_associate (field : Γ ⊢[PRAAx] isRatField E e d)
    (base : Γ ⊢[PRAAx] integerBasis E d) (ie : Γ ⊢[PRAAx] integerRect e d one)
    (cap : Γ ⊢[PRAAx] boundedEntries E d d D) (hd : Γ ⊢[PRAAx] le one d)
    (ix : Γ ⊢[PRAAx] integerRect X d one) (live : Γ ⊢[PRAAx] neg (vecZero X d))
    (iy : Γ ⊢[PRAAx] integerRect Y d one)
    (inv : Γ ⊢[PRAAx] inversePair E e d V W)
    (eq : Γ ⊢[PRAAx] matEq (algMul E d X V) Y d one) :
    Γ ⊢[PRAAx] matEq (representative E e d D X) (representative E e d D Y) d one := by
  have alg := field.andE₁.andE₁
  have ly : Γ ⊢[PRAAx] neg (vecZero Y d) :=
    .impI ((associate_nonzero alg inv live).wk.impE (vecZero_congr_matEq (matEq_symm eq).wk Prf.hyp0))
  ipra_rcases selected_generator field base ie cap hd iy ly as ⟨hu,ir,_,_,sr⟩
  have both := inverse_mul field.andE₁ base inv hu
  let U := generatorUnit E e d D Y
  exact representative_unique field base ie cap hd ix live ir sr both
    (matEq_trans (matEq_symm (algMul_assoc alg X V U))
      (matMul_congr_left U d d one (regRep_congr_matEq (E := E) eq)))

theorem representative_scale (field : Γ ⊢[PRAAx] isRatField E e d)
    (base : Γ ⊢[PRAAx] integerBasis E d) (ie : Γ ⊢[PRAAx] integerRect e d one)
    (cap : Γ ⊢[PRAAx] boundedEntries E d d D) (hd : Γ ⊢[PRAAx] le one d)
    (ix : Γ ⊢[PRAAx] integerRect X d one) (live : Γ ⊢[PRAAx] neg (vecZero X d))
    (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] matEq (representative E e d D (scaleMat (natCode q) X d one))
      (scaleMat (natCode q) (representative E e d D X) d one) d one := by
  have pos := Common.one_le_mul _ _ hq (height_pos live)
  have nz := OrderTactics.ne_zero_of_one_le (le_congr (.eqRefl _) (height_scale q ix).eqSymm pos)
  have ls : Γ ⊢[PRAAx] neg (vecZero (scaleMat (natCode q) X d one) d) :=
    .impI (nz.wk.impE (height_zero Prf.hyp0))
  ipra_rcases selected_generator field base ie cap hd ix live as ⟨hu,ir,_,_,sr⟩
  have ss := (selected_scale_iff D (balanceBound d D e) field.andE₁.andE₁ base ie ir hq).iffMpr sr
  exact representative_unique field base ie cap hd (integer_scale q ix) ls (integer_scale q ir)
    ss hu (product_dilation E (generatorUnit E e d D X) (matEq_refl _ d one))

#print axioms representative_associate
#print axioms representative_scale

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
