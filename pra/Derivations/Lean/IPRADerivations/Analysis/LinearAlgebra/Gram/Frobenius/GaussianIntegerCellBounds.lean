import IPRADerivations.Analysis.LinearAlgebra.Gram.Frobenius.GaussianSquareReading
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.GaussianIntegerCell

/-! # Squared magnitudes of integer entries in a Gaussian Gram bound -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianIntegerCell

open_ipra
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open GaussianPositiveRealArithmetic (positive)
open GaussianRationalConjugation (point)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (qsub)
open GaussianRationalNaturalScale (naturalPoint)
open GaussianSquareReading (box_of_positive_sub_represents)
open RationalSupMetric (numeratorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem isIntCell_sq {q : PTm n} (hq : Γ ⊢[PRAAx] isIntCell q) :
    Γ ⊢[PRAAx] qmul q q ≐
      naturalPoint (zabs (numeratorOf (fstT q)) * zabs (numeratorOf (fstT q))) :=
  GaussianSquareReading.square_natural (isIntCell_point hq) (isIntCell_represents_native hq)

theorem int_box_of_positive_sub {B d q : PTm n}
    (hi : Γ ⊢[PRAAx] isIntCell q)
    (h : Γ ⊢[PRAAx] positive (qsub (naturalPoint B) (qmul (naturalPoint d) (qmul (point q) q)))) :
    Γ ⊢[PRAAx] le (d * (zabs (numeratorOf (fstT q)) * zabs (numeratorOf (fstT q)))) B := by
  have hBox := box_of_positive_sub_represents (le_refl one) (isIntCell_represents_native hi) h
  exact le_congr (congrMul (.eqRefl d) (RationalGaussianEmbedding.native_square (numeratorOf (fstT q))))
    ((congrMul (.eqRefl B) (one_mul one)).eqTrans (Common.mul_one_right B)) hBox

#print axioms isIntCell_sq
#print axioms int_box_of_positive_sub

end LeanProofs.IPRA.Analysis.GaussianIntegerCell
