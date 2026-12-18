import IPRADerivations.Analysis.RationalArithmetic.Embeddings.GaussianScaledReading
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics

/-! # Reading a natural ratio times a Gaussian embedding

The Gaussian identity can use a positive denominator. Its rational
conclusion is cross-multiplied and needs no division. -/

set_option autoImplicit false
set_option maxHeartbeats 480000

namespace LeanProofs.IPRA.Analysis.RationalGaussianEmbedding

open_ipra
open GaussianExponentialRealPartMajorant (embed_natural)
open GaussianRationalNaturalScale (naturalPoint natScale)
open GaussianRationalHorner (qmul ofGaussian)
open GaussianRationalSyntheticBounds (natCode)
open GaussianRationalSyntheticDivision (qmul_congr)
open RationalArithmetic (multiply multiply_guard)

variable {n : ℕ} {Γ : List (Fm PTm n)} {u v d b : PTm n}

theorem scaled_product (hd : Γ ⊢[PRAAx] le one d)
    (e : Γ ⊢[PRAAx] embed u ≐ natScale b (qmul (ofGaussian ComplexLogarithmRemainder.oneCode d) (embed v))) :
    Γ ⊢[PRAAx] multiply (natCode d) u ≐ multiply (natCode b) v := by
  apply embed_injective (multiply_guard _ _) (multiply_guard _ _)
  refine (embed_multiply _ _).eqTrans ((qmul_congr (embed_natural d) e).eqTrans ?_)
  refine Prf.eqTrans ?_ ((embed_multiply _ _).eqTrans (qmul_congr (embed_natural b) (.eqRefl _))).eqSymm
  unfold naturalPoint
  ipra_gauss_eq with [hd]

#print axioms scaled_product

end LeanProofs.IPRA.Analysis.RationalGaussianEmbedding
