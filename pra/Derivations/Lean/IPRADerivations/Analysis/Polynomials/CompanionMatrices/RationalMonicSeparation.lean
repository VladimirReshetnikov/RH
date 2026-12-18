import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicDomain
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicEvaluation
import IPRADerivations.Analysis.Polynomials.RootFinding.Reconstruction.RootProducts.GaussianRationalFiniteRoots

/-! A root detecting every nonzero reduced rational polynomial
certifies the quotient domain property. In particular this applies
to the imaginary unit for the monic quadratic X² + 1. -/

set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 11000

namespace LeanProofs.IPRA.Analysis.RationalMonicDomain

open_ipra
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianPolynomialMonicCompanion (rowShape subst_rowShape)
open GaussianRationalFiniteRoots (product_zero_reflect)
open GaussianRationalHorner (evaluate qzero horner_canonical subst_evaluate subst_qzero)
open RationalMonicEvaluation (evaluation_zero)
open RationalMonicExactEmbeddingCap (polynomial subst_polynomial)
open RationalMonicKernel (zeroAt subst_zeroAt)
open RationalMonicScalarRemainderSpecialization (scalarRows subst_scalarRows)
open RationalMonicSplitProduct (productRemainder subst_productRemainder product_remainder_evaluation)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F G H m y : PTm n}

def separating (m y : PTm n) :=
  Fm.all (evaluate (scalarRows (var 0) (Syn.shift m)) (Syn.shift y) ≐ qzero ⟶
    zeroAt (var 0) (Syn.shift m))

ipra_subst separating [Syn.shift_subst,Syn.subst_shift,subst_evaluate,subst_scalarRows,
  subst_zeroAt,subst_qzero]

theorem zero_of_separating (s : Γ ⊢[PRAAx] separating m y)
    (h : Γ ⊢[PRAAx] evaluate (scalarRows G m) y ≐ qzero) :
    Γ ⊢[PRAAx] zeroAt G m := by
  ipra_elim s at G with [h] using [separating,subst_evaluate,subst_scalarRows,subst_qzero,subst_zeroAt]

theorem factors_of_separating (hm : Γ ⊢[PRAAx] le one m) (len : Γ ⊢[PRAAx] length F ≐ m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero) (root : Γ ⊢[PRAAx] evaluate (polynomial F m) y ≐ qzero)
    (s : Γ ⊢[PRAAx] separating m y)
    (z : Γ ⊢[PRAAx] zeroAt (productRemainder F G H m) m) :
    Γ ⊢[PRAAx] zeroAt G m ⋎ zeroAt H m := by
  have e := (product_remainder_evaluation F G H m y hm len hf root).eqSymm.eqTrans
    (evaluation_zero _ _ y z)
  ipra_cases eq_or_ne (evaluate (scalarRows G m) y) qzero as [a,ne] with [s,e]
  · exact .orI₁ (zero_of_separating s a)
  exact .orI₂ (zero_of_separating s (product_zero_reflect _ _
    (horner_canonical _ _ _) (horner_canonical _ _ _) ne e))

theorem domain_of_separating (hm : Γ ⊢[PRAAx] le one m) (len : Γ ⊢[PRAAx] length F ≐ m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero) (root : Γ ⊢[PRAAx] evaluate (polynomial F m) y ≐ qzero)
    (s : Γ ⊢[PRAAx] separating m y) :
    Γ ⊢[PRAAx] domain F m := by
  unfold domain row
  ipra_enter [_hg,_hh,h] with [hm,len,hf,root,s] using [subst_length,subst_rowShape,
    subst_productRemainder,subst_zeroAt,subst_evaluate,subst_polynomial,subst_qzero,subst_separating]
  exact factors_of_separating hm len hf root s h

#print axioms domain_of_separating

end LeanProofs.IPRA.Analysis.RationalMonicDomain
