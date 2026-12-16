import IPRADerivations.Algebra.FiniteSeries.ScalarJets
import IPRADerivations.Algebra.FiniteSeries.Frobenius
import IPRADerivations.Core.EuclidLemma

/-! # The product of two scalar jets in any packet

In every monic packet with modular scalars, the product of the scalar
images of two number sequences is the scalar image of their natural
convolution (`jet_mul_image`). The right side contains no relation, so the
product is the same jet for every relation. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (packed_vectors_eq_of_entries)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (basis subst_basis)

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

/-- Scaling by zero gives zero. -/
theorem scale_by_zero (q F A : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] coeffScale q F zero A ≐ coeffZero q F :=
  ModularCoefficients.coeff_scale_dvd q F zero A hq
    (dvd_congr_left (Common.pos_of_one_le hq).eqSymm (dvd_zero (pred q)))

variable [MonicCoefficients]

/-- The whole Cauchy sum at index `m` of two scalar images. -/
theorem cauchy_image (q F R S N A B m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hm : Γ ⊢[PRAAx] lt m N) :
    Γ ⊢[PRAAx] cauchy jetEntry jetEntry q F R S (scalarImage q F N A) (scalarImage q F N B) m ≐
      coeffScale q F (ap2 (sumF natCrossBody) (succ m) (pairT (pairT A B) m)) (basis q F zero) :=
  cauchy_image_partial q F R S N A B m (succ m) hq hF hR hm (le_refl _)
    ((scale_scalar_congr q F _ (sum_zero _ _)).eqTrans (scale_by_zero q F _ (le_trans Common.one_le_two hq)))

theorem jet_mul_image_at (q F R S N A B m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hm : Γ ⊢[PRAAx] lt m N) :
    Γ ⊢[PRAAx] entry (jetMul q F R S N (scalarImage q F N A) (scalarImage q F N B)) m ≐
      entry (scalarImage q F N (scalarConv N A B)) m :=
  (jet_mul_at _ _ _ _ _ _ _ _ hm).eqTrans ((cauchy_image q F R S N A B m hq hF hR hm).eqTrans
    ((scale_scalar_congr q F _ (scalar_conv_at N A B m hm).eqSymm).eqTrans (scalar_image_at q F N _ m hm).eqSymm))

/-- The product of two scalar images is the scalar image of the convolution. -/
theorem jet_mul_image (q F R S N A B : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] jetMul q F R S N (scalarImage q F N A) (scalarImage q F N B) ≐
      scalarImage q F N (scalarConv N A B) := by
  refine packed_vectors_eq_of_entries N _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  ipra_enter [hi] with [hq,hF,hR] using [subst_jetMul,subst_scalarImage,subst_scalarConv]
  exact jet_mul_image_at _ _ _ _ _ _ _ (var 0) hq hF hR hi

#print axioms scale_by_zero
#print axioms jet_mul_image

end LeanProofs.IPRA.Algebra.FiniteSeries
