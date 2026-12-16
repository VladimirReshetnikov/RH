import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalCommonSpan
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalEqualizerRank

/-! # Full exceptional width when the two maps agree

The first two blocks then form a square basis. The common block
is killed by G, so the exceptional columns alone span the image of G.
Surjectivity and the certified test minor give opposite width bounds. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.Cut

open_ipra
open RationalBlockLeftInverse (prefix_inverse)
open RationalExceptionalImage (certificate)
open RationalIndependentColumns (zero_rank_of_equal right_of_equal_width tail_span_of_zero split_width_le)
open RationalMatrixAlgebra
open RationalSymmetricFactorization (symmetric positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {P H U V G b e m τ M f R T : PTm n}

theorem full_width (x : Cut n)
    (sp : Γ ⊢[PRAAx] symmetric P b) (pp : Γ ⊢[PRAAx] positivePivots P b)
    (data : Γ ⊢[PRAAx] x.prepared P H U V G b e m τ M f)
    (h : Γ ⊢[PRAAx] certificate (matMul G x.extra e b x.q) R e x.q)
    (same : Γ ⊢[PRAAx] matEq U V b b)
    (gt : Γ ⊢[PRAAx] matEq (matMul G T e b e) (identityMat e) e e) :
    Γ ⊢[PRAAx] e ≐ x.q := by
  unfold prepared at data
  ipra_rcases data as ⟨size,_,rank,_,kill,inv,_⟩
  have empty := rank.eqSymm.eqTrans (zero_rank_of_equal sp pp same)
  have dim := size.eqTrans ((congrAdd (.eqRefl x.width) empty).eqTrans (add_zero x.width))
  have right := right_of_equal_width dim (prefix_inverse (x.head b) x.last x.inverse b x.width m inv)
  have image := tail_span_of_zero G x.common x.extra _ e b x.p x.q kill right
  refine le_antisymm ?_ (split_width_le (test_inverse h))
  exact split_width_le (matEq_trans (matEq_symm (matMul_assoc _ _ T e x.q b e))
    (matEq_trans (matMul_congr_left T e b e image) gt))

#print axioms full_width

end LeanProofs.IPRA.Analysis.PairedDiscriminants.Cut
