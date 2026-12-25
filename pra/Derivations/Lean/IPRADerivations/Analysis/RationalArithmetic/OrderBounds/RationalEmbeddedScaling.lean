import IPRADerivations.Analysis.RationalArithmetic.Embeddings.RationalSignedInteger
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalEmbeddedRadius

/-! # Moving a positive natural factor across an embedded rational bound -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalGaussianEmbedding

open_ipra
open LeanProofs.IPRA.IntOrder (zabs zabs_mul zabs_ofNat)
open GaussianRationalMetric (bounded)
open RationalArithmetic (multiply)
open RationalRepresentations (represents_self represents_multiply)
open RationalSignedInteger (natCode natCode_represents)
open RationalSupMetric (numeratorOf denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)} {x A Q : PTm n}

/-- Clearing the radius denominator works for unreduced rational codes. -/
theorem scale_iff (x A : PTm n) (hQ : Γ ⊢[PRAAx] le one Q) :
    Γ ⊢[PRAAx] Fm.iff (bounded (embed x) A Q)
      (bounded (embed (multiply (natCode Q) x)) A one) := by
  have rep := represents_multiply _ _ _ _ _ _ (natCode_represents (Γ := Γ) Q) (represents_self x)
  have den := Common.one_le_mul _ _ (le_refl one) (RationalArgmin.denominator_positive (Γ := Γ) x)
  have a := bounded_embed_iff x A hQ
  have b := bounded_fraction_iff A den (le_refl one) rep
  have num : Γ ⊢[PRAAx] zabs (ZT.ofNat Q * numeratorOf x) * one ≐ zabs (numeratorOf x) * Q :=
    (Common.mul_one_right _).eqTrans ((zabs_mul _ _).eqTrans
      ((congrMul (zabs_ofNat Q) (.eqRefl _)).eqTrans (mul_comm _ _)))
  have d := congrMul (Prf.eqRefl (Γ := Γ) (Ax := PRAAx) A) (one_mul (denominatorOf x))
  exact .andI
    (.impI (b.wk.iffMpr (le_congr num.wk.eqSymm d.wk.eqSymm (a.wk.iffMp Prf.hyp0))))
    (.impI (a.wk.iffMpr (le_congr num.wk d.wk (b.wk.iffMp Prf.hyp0))))

theorem clear_scale (hQ : Γ ⊢[PRAAx] le one Q) (h : Γ ⊢[PRAAx] bounded (embed x) A Q) :
    Γ ⊢[PRAAx] bounded (embed (multiply (natCode Q) x)) A one :=
  (scale_iff x A hQ).iffMp h

theorem drop_scale (hQ : Γ ⊢[PRAAx] le one Q)
    (h : Γ ⊢[PRAAx] bounded (embed (multiply (natCode Q) x)) A one) :
    Γ ⊢[PRAAx] bounded (embed x) A one := by
  have b := (bounded_embed_iff x A hQ).iffMp ((scale_iff x A hQ).iffMpr h)
  exact (bounded_embed_iff x A (le_refl one)).iffMpr (le_trans (mul_le_mul_left _ hQ) b)

#print axioms scale_iff
#print axioms clear_scale
#print axioms drop_scale

end LeanProofs.IPRA.Analysis.RationalGaussianEmbedding
