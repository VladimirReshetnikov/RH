import IPRADerivations.Analysis.Exponential.Estimates.Magnitude.GaussianExponentialRealPartMajorant
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.RationalGaussianRealPart

/-! # Natural scaling of projected Gaussian sums

Projecting the computed sum and scaling it gives exactly the embedded
rational product of the scale and the sum of the real coordinates. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianProjectedSum

open_ipra
open GaussianExponentialRealPart (projection)
open GaussianExponentialRealPartMajorant (embed_natural)
open GaussianRationalNaturalScale (natScale natScale_as_product natScale_congr)
open GaussianRationalSyntheticDivision (qmul_congr)
open RationalArithmetic (multiply)
open RationalGaussianEmbedding (embed embed_congr embed_multiply)
open RationalGaussianRealPart (realBody real_sum)
open RationalSignedInteger (natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Natural scaling commutes with the embedding of any rational code. -/
theorem embed_scale (d a : PTm n) :
    Γ ⊢[PRAAx] embed (multiply (natCode d) a) ≐ natScale d (embed a) :=
  (embed_multiply _ _).eqTrans ((qmul_congr (embed_natural d) (.eqRefl _)).eqTrans
    (natScale_as_product _ _).eqSymm)

/-- Read the scaled projection as a rational finite sum, including at N = 0. -/
theorem scaled_sum (f : PTm 2) (d N x : PTm n) :
    Γ ⊢[PRAAx] natScale d (projection (GaussianRationalFiniteSum.sum f N x)) ≐
      embed (multiply (natCode d) (RationalFiniteSum.sum (realBody f) N x)) :=
  (natScale_congr (.eqRefl d) (embed_congr (real_sum f N x))).eqTrans (embed_scale d _).eqSymm

#print axioms embed_scale
#print axioms scaled_sum

end LeanProofs.IPRA.Analysis.GaussianProjectedSum
