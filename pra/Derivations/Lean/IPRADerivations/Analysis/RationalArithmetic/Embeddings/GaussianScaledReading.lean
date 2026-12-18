import IPRADerivations.Analysis.Exponential.Estimates.Magnitude.GaussianExponentialRealPartMajorant

/-! # Exact rational readings of scaled Gaussian identities

Embedding recodes its input. On well-formed inputs one can therefore
recover literal code equality, including after multiplication. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalGaussianEmbedding

open_ipra
open GaussianExponentialRealPartMajorant (embed_natural)
open GaussianRationalNaturalScale (naturalPoint)
open GaussianRationalHorner (qmul)
open GaussianRationalSyntheticBounds (natCode)
open GaussianRationalSyntheticDivision (qmul_congr)
open RationalNormalForm (wellFormed normalize_fixed_point normalize_well_formed)
open RationalArithmetic (multiply multiply_guard)

variable {n : ℕ} {Γ : List (Fm PTm n)} {u v d b : PTm n}

theorem embed_injective (hu : Γ ⊢[PRAAx] wellFormed u) (hv : Γ ⊢[PRAAx] wellFormed v)
    (e : Γ ⊢[PRAAx] embed u ≐ embed v) : Γ ⊢[PRAAx] u ≐ v :=
  (normalize_fixed_point _ hu).eqSymm.eqTrans (((fst_pair _ _).eqSymm.eqTrans
    ((congrFst e).eqTrans (fst_pair _ _))).eqTrans (normalize_fixed_point _ hv))

theorem scaled_reading (e : Γ ⊢[PRAAx] qmul (naturalPoint d) (embed u) ≐ naturalPoint b) :
    Γ ⊢[PRAAx] multiply (natCode d) u ≐ natCode b :=
  embed_injective (multiply_guard _ _) (normalize_well_formed _ _ (le_refl one))
    ((embed_multiply _ _).eqTrans ((qmul_congr (embed_natural d) (.eqRefl _)).eqTrans
      (e.eqTrans (embed_natural b).eqSymm)))

#print axioms embed_injective
#print axioms scaled_reading

end LeanProofs.IPRA.Analysis.RationalGaussianEmbedding
