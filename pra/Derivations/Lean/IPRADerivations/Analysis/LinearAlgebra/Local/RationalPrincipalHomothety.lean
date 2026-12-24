import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassHomothety
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalMultiplierContainment
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrincipalImage

/-! # Homotheties between principal multiples of a common ideal -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1650000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open RationalAlgebraQuotient (scalar view)
open RationalCosetCode (sameLattice_refl sameLattice_right)
open RationalIntegralBlocks (integerRect)
open RationalMatrixAlgebra (matEq_symm)
open RationalMatrixScaling (scaleMat scaleMat_one)
open RationalOrthogonalBasis (vecZero)
open RationalSignedInteger (natCode)
open RationalStarAlgebraTraceForm (algMul)

theorem multiplied_class {n : ℕ} {Γ : List (Fm PTm n)} {E e d D R γ : PTm n}
    (ord : Γ ⊢[PRAAx] orderData E e d D) (a : Γ ⊢[PRAAx] fullIdeal E R d)
    (iγ : Γ ⊢[PRAAx] integerRect γ d one) (lγ : Γ ⊢[PRAAx] neg (vecZero γ d)) :
    Γ ⊢[PRAAx] classIndex E e d D (multiplied E R d γ) ≐ classIndex E e d D R := by
  have b := multiplied_full ord a iγ lγ
  exact classIndex_eq ord b a (equivalent_of_span ord b a (le_refl one) lγ
    (sameLattice_right (sameLattice_refl _ d) (matEq_symm (scaleMat_one _ d d))))

theorem MemberHomothety.containments {M : PRAModel} {x : M.V} {E e d D R γ γ' f s : PTm 1}
    (h : MemberHomothety M x E d (multiplied E R d γ') (multiplied E R d γ) f s)
    (ord : orderData E e d D ∈ theory M x) (a : fullIdeal E R d ∈ theory M x)
    (iγ : integerRect γ d one ∈ theory M x) (lγ : neg (vecZero γ d) ∈ theory M x)
    (iγ' : integerRect γ' d one ∈ theory M x) (lγ' : neg (vecZero γ' d) ∈ theory M x) :
    MultiplierContainment M x E d R (algMul E d f γ) (scaleMat (natCode s) γ' d one) ∧
    MultiplierContainment M x E d R (scaleMat (natCode s) γ' d one) (algMul E d f γ) := by
  constructor
  · intro Z z
    obtain ⟨Y,y,eq⟩ := h.forward (z.multiplied ord a iγ lγ)
    obtain ⟨_,W,w,hw⟩ := (in_multiplied_iff ord a iγ' lγ').mp y
    refine ⟨W,w,?_⟩
    ipra_derive [ord,eq,hw]
    have c := ord.andE₁.andE₁
    ipra_alg_expr c with [eq,hw]
    linear_combination eq + scalar c (natCode s) * hw
  · intro W w
    obtain ⟨Y,y,eq⟩ := h.back (w.multiplied ord a iγ' lγ')
    obtain ⟨_,Z,z,hz⟩ := (in_multiplied_iff ord a iγ lγ).mp y
    refine ⟨Z,z,?_⟩
    ipra_derive [ord,eq,hz]
    have c := ord.andE₁.andE₁
    ipra_alg_expr c with [eq,hz]
    linear_combination view c f * hz - eq

#print axioms multiplied_class
#print axioms MemberHomothety.containments

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
