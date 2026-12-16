import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalProjectedSide
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockRank

/-! # Reading the complementary rank from a cut in trace coordinates

The computed nullity is a multiple of the field degree. Exact division
of the cut width recovers the dimension of the equalizer over the field. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.Side

open_ipra
open RationalBlockAlgebraDeterminant (isRatField isBlockAlgMat isBlockAlgMat_sub)
open RationalIndependentColumns (nullity subst_nullity selectedRank rank_from_nullity)
open RationalOrthogonalBasis (subst_absorbRank)
open RationalMatrixTraceAndProjectors (matSub)
open RationalSymmetricFactorization (symmetric positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {E a k P H U V J O j t e τ T M N f : PTm n}

private theorem complementary_rank {A m i : PTm n}
    (hf : Γ ⊢[PRAAx] le one f)
    (sp : Γ ⊢[PRAAx] symmetric P m) (pp : Γ ⊢[PRAAx] positivePivots P m)
    (ker : Γ ⊢[PRAAx] nullity P A m (k*(two*f)) ≐ two*f*i) :
    Γ ⊢[PRAAx] selectedRank P A m (k*(two*f)) ≐ two*(monus k i*f) := by
  ipra_rw [mul_comm k (two*f)] at ker using [subst_nullity]
  ipra_rw [mul_comm k (two*f)] using [selectedRank,subst_absorbRank]
  exact (rank_from_nullity sp pp (Common.one_le_mul _ _ Common.one_le_two hf) ker).eqTrans
    (by ipra_ring)

theorem trace_rank (x : Side n) (hf : Γ ⊢[PRAAx] le one f)
    (field : Γ ⊢[PRAAx] isRatField E a (two*f))
    (hu : Γ ⊢[PRAAx] isBlockAlgMat E a k k (two*f) U)
    (hv : Γ ⊢[PRAAx] isBlockAlgMat E a k k (two*f) V) :
    let h := two*f
    let b := k*h
    let i := quo x.cut.width h
    let r := monus k i
    (Γ ⊢[PRAAx] symmetric P b) → (Γ ⊢[PRAAx] positivePivots P b) →
    (Γ ⊢[PRAAx] x.valid P H U V J O b j t e τ T M N f) →
    (Γ ⊢[PRAAx] nullity P (matSub U V b b) b b ≐ h*i ⋏
      selectedRank P (matSub U V b b) b b ≐ two*(r*f)) := by
  intro h b i r sp pp left
  have ker := RationalBlockRank.kernel field (isBlockAlgMat_sub hu hv) sp pp
  have width := left.andE₁.andE₂.andE₁.eqSymm.eqTrans ker
  have hh := Common.one_le_mul _ _ Common.one_le_two hf
  have idx := Division.quo_eq_mul (Common.pos_of_one_le hh) width
  have full := ker.eqTrans (congrMul (.eqRefl _) idx.eqSymm)
  exact .andI full (complementary_rank hf sp pp full)

#print axioms trace_rank

end LeanProofs.IPRA.Analysis.PairedDiscriminants.Side
