import IPRADerivations.Analysis.LinearAlgebra.Local.RationalChosenAssociate
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalSelectionDilation
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalBalancedGenerator

/-! # Selecting a generator of a nonzero integral unit orbit

First balance the input by a unit obtained from bounded descent. Then
minimize over the finite trials of the balanced seed. The product of
the two units takes the original input to the selected representative. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalBlockAlgebraDeterminant (isRatField)
open RationalDeterminantFamily (boundedEntries)
open RationalIntegralBlocks (integerBasis integerRect)
open RationalOrthogonalBasis (vecZero)
open RationalGaugeMinimum (balanceBound subst_balanceBound witnesses subst_witnesses balanced_generator)
open RationalSelectedTests (algMul_assoc)
open RationalStarAlgebraTraceForm (algMul subst_algMul)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D C X Y V W k : PTm n}

def generatorUnit (E e d D X : PTm n) :=
  let u := fstT (witnesses E e d D X)
  let B := algMul E d X u
  algMul E d u (minimumUnit E e d D (balanceBound d D e) B)

def representative (E e d D X : PTm n) := algMul E d X (generatorUnit E e d D X)

ipra_subst generatorUnit [subst_algMul,subst_fstT,subst_witnesses,subst_minimumUnit,subst_balanceBound]
ipra_subst representative [subst_algMul,subst_generatorUnit]

theorem selected_generator (field : Γ ⊢[PRAAx] isRatField E e d)
    (base : Γ ⊢[PRAAx] integerBasis E d) (ie : Γ ⊢[PRAAx] integerRect e d one)
    (cap : Γ ⊢[PRAAx] boundedEntries E d d D) (hd : Γ ⊢[PRAAx] le one d)
    (ix : Γ ⊢[PRAAx] integerRect X d one) (live : Γ ⊢[PRAAx] neg (vecZero X d)) :
    let U := generatorUnit E e d D X
    let Y := representative E e d D X
    Γ ⊢[PRAAx] inversePair E e d U (unitInverse E e d U) ⋏
      integerRect Y d one ⋏ neg (vecZero Y d) ⋏ (norm E d Y ≐ norm E d X) ⋏
      selected E e d D (balanceBound d D e) Y := by
  intro U Y
  let u := fstT (witnesses E e d D X)
  let B := algMul E d X u
  let C := balanceBound d D e
  have alg := field.andE₁.andE₁
  ipra_rcases balanced_generator field base cap ix hd ie live as ⟨inv,ib,lb,_,bb⟩
  have pair := inverse_mul field.andE₁ base inv (minimum_unit D C B alg base ie)
  have hU : Γ ⊢[PRAAx] inversePair E e d U (unitInverse E e d U) :=
    inverse_of_norm base ie pair.andE₁ (norm_of_inverse alg base ie pair)
  have iy := integer_product base ix hU.andE₁
  refine .andI hU (.andI iy (.andI (associate_nonzero alg hU live)
    (.andI (norm_associate alg base ie ix hU) ?_)))
  exact selected_congr alg base ie (minimum_integral D C alg base ie ib) iy
    (algMul_assoc alg X u (minimumUnit E e d D C B))
    (minimum_selected field base ie cap hd ib lb bb)

#print axioms subst_generatorUnit
#print axioms subst_representative
#print axioms selected_generator

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
