import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalLogarithmRate
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalEmbeddedRadius

/-! # Transfer an absolute logarithm bound between equal rational values -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalLogarithmRate

open_ipra
open LeanProofs.IPRA.IntOrder (zabs)
open GaussianRationalMetric (subst_bounded)
open RationalArgmin (rationalEq)
open RationalGaussianEmbedding (embed_equal bounded_embed_iff)
open RationalPrimeValuation (nonzero_iff_of_rationalEq)
open RationalSupMetric (numeratorOf denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)} {x y D : PTm n} {a : ZT n}

theorem under_rationalEq (eq : Γ ⊢[PRAAx] rationalEq x y)
    (h : Γ ⊢[PRAAx] under (zabs (numeratorOf y)) (denominatorOf y) D a) :
    Γ ⊢[PRAAx] under (zabs (numeratorOf x)) (denominatorOf x) D a := by
  have hx := (nonzero_iff_of_rationalEq eq).iffMpr h.andE₁.andE₁
  refine rational_under x _ _ D a hx ?_ h
  ipra_rw [embed_equal _ _ eq] using [subst_bounded]
  exact (bounded_embed_iff y _ h.andE₁.andE₂).iffMpr (le_refl _)

#print axioms under_rationalEq

end LeanProofs.IPRA.Analysis.RationalLogarithmRate
