import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalStandardPairingCells
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalRoundedProduct
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCoprimeProduct

/-! # Reading the signed coordinates of the Gaussian multiplication error

On integral inputs each residual cell represents a signed integer with
denominator one. This allows the two entry bounds to be added directly. -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2100000

namespace LeanProofs.IPRA.Analysis.RationalRowEvaluation

open_ipra
open ComplexLogarithmRemainder (re im)
open GaussianL1 (norm1)
open GaussianPolynomialDeterminantTerms (cell)
open RationalArithmetic (represents)
open RationalBlockTriangular (matAdd_at)
open RationalDivision (subtract)
open RationalEmbeddedLength (entries entries_at)
open RationalFunctionalPairing (outer form realResidual imagResidual)
open RationalIntegralBlocks (integerBasis integerRect)
open RationalIntegralRepresentation (integer_product)
open RationalMatrixScaling (scaleMat scaleMat_at)
open RationalMatrixTraceAndProjectors (matSub_at)
open RationalNegacyclic (integer_standard)
open RationalRepresentationOrder (represents_of_rationalEq)
open RationalRepresentations (represents_multiply represents_negative scalar_add_same scalar_congr)
open RationalSignedInteger (natCode natCode_represents)
open RationalStarAlgebraTraceForm (stdCol algMul)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E d U V i j Q Δ : PTm n}

private theorem outer_value (iu : Γ ⊢[PRAAx] integerRect U one d)
    (iv : Γ ⊢[PRAAx] integerRect V one d) (hi : Γ ⊢[PRAAx] lt i d) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] represents (cell (outer U V d) i j)
      (value U d (stdCol d i) * value V d (stdCol d j)) one := by
  refine represents_of_rationalEq (standard_outer U V hi hj) ?_
  exact scalar_congr (.eqRefl _) (ZT.derive rfl) (one_mul one)
    (represents_multiply _ _ _ _ _ _ (represents_dot iu (integer_standard hi))
      (represents_dot iv (integer_standard hj)))

private theorem scaled_value (Q : PTm n) (base : Γ ⊢[PRAAx] integerBasis E d)
    (iu : Γ ⊢[PRAAx] integerRect U one d) (hi : Γ ⊢[PRAAx] lt i d) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] represents (cell (scaleMat (natCode Q) (form E d U) d d) i j)
      (ZT.ofNat Q * value U d (algMul E d (stdCol d i) (stdCol d j))) one := by
  have f := represents_of_rationalEq (standard_form E U hi hj)
    (represents_dot iu (integer_product base (integer_standard hi) (integer_standard hj)))
  exact scalar_congr (scaleMat_at _ _ _ _ _ _ hi hj).eqSymm (ZT.derive rfl) (one_mul one)
    (represents_multiply _ _ _ _ _ _ (natCode_represents Q) f)

private theorem difference {a b : PTm n} {u v : ZT n}
    (l : Γ ⊢[PRAAx] represents a u one) (r : Γ ⊢[PRAAx] represents b v one) :
    Γ ⊢[PRAAx] represents (subtract a b) (u + -v) one :=
  scalar_add_same _ _ _ _ one (le_refl one) l (represents_negative _ _ _ r)

theorem real_coordinate (Q : PTm n) (base : Γ ⊢[PRAAx] integerBasis E d)
    (iu : Γ ⊢[PRAAx] integerRect U one d) (iv : Γ ⊢[PRAAx] integerRect V one d)
    (hi : Γ ⊢[PRAAx] lt i d) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] represents (cell (realResidual E d Q U V) i j)
      (re (defect E d Q U V (stdCol d i) (stdCol d j))) one := by
  have cross := difference (outer_value iu iu hi hj) (outer_value iv iv hi hj)
  have right := scalar_congr (matSub_at _ _ _ _ _ _ hi hj).eqSymm (ZT.derive rfl) (.eqRefl _) cross
  refine scalar_congr (matSub_at _ _ _ _ _ _ hi hj).eqSymm (ZT.derive ?_) (.eqRefl _)
    (difference (scaled_value Q base iu hi hj) right)
  simp only [re_defect,ZT.toZ_add,ZT.toZ_neg,ZT.toZ_mul]
  ring

theorem imag_coordinate (Q : PTm n) (base : Γ ⊢[PRAAx] integerBasis E d)
    (iu : Γ ⊢[PRAAx] integerRect U one d) (iv : Γ ⊢[PRAAx] integerRect V one d)
    (hi : Γ ⊢[PRAAx] lt i d) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] represents (cell (imagResidual E d Q U V) i j)
      (im (defect E d Q U V (stdCol d i) (stdCol d j))) one := by
  have cross := scalar_add_same _ _ _ _ one (le_refl one) (outer_value iu iv hi hj)
    (outer_value iv iu hi hj)
  have right := scalar_congr (matAdd_at _ _ _ _ _ _ hi hj).eqSymm (ZT.derive rfl) (.eqRefl _) cross
  refine scalar_congr (matSub_at _ _ _ _ _ _ hi hj).eqSymm (ZT.derive ?_) (.eqRefl _)
    (difference (scaled_value Q base iv hi hj) right)
  simp only [im_defect,ZT.toZ_add,ZT.toZ_neg,ZT.toZ_mul]
  ring

theorem norm_defect (base : Γ ⊢[PRAAx] integerBasis E d)
    (iu : Γ ⊢[PRAAx] integerRect U one d) (iv : Γ ⊢[PRAAx] integerRect V one d)
    (r : Γ ⊢[PRAAx] entries (realResidual E d Q U V) d d Δ)
    (s : Γ ⊢[PRAAx] entries (imagResidual E d Q U V) d d Δ)
    (hi : Γ ⊢[PRAAx] lt i d) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] le (norm1 (defect E d Q U V (stdCol d i) (stdCol d j))) (two*Δ) := by
  refine le_congr (.eqRefl _) ?_ (Common.add_le_add
    ((radius (real_coordinate Q base iu iv hi hj) Δ).iffMp (entries_at r hi hj))
    ((radius (imag_coordinate Q base iu iv hi hj) Δ).iffMp (entries_at s hi hj)))
  ipra_ring

#print axioms real_coordinate
#print axioms imag_coordinate
#print axioms norm_defect

end LeanProofs.IPRA.Analysis.RationalRowEvaluation
