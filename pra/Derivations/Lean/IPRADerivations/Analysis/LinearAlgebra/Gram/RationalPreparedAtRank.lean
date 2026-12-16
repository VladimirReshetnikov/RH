import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPreparedCut
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalCheckedGain

/-! # Transporting a prepared cut to the rank of the difference -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants

open_ipra
open RationalIndependentColumns (selectedRank)
open RationalMatrixTraceAndProjectors (matSub)
open private tail_width from IPRADerivations.Analysis.LinearAlgebra.Gram.RationalCheckedGain

variable {n : ℕ} {Γ : List (Fm PTm n)} {P H U V G b e m m' τ M f : PTm n}

theorem Cut.prepared_at_rank (x : Cut n)
    (data : Γ ⊢[PRAAx] x.prepared P H U V G b e m' τ M f)
    (rank : Γ ⊢[PRAAx] selectedRank P (matSub U V b b) b b ≐ m) :
    Γ ⊢[PRAAx] x.prepared P H U V G b e m τ M f := by
  unfold prepared at data
  ipra_rcases data as ⟨dim,ker,rk,agree,orth,inv,cap⟩
  have size := rk.eqSymm.eqTrans rank
  exact .andI (dim.eqTrans (congrAdd (.eqRefl _) size))
    (.andI ker (.andI rank (.andI agree (.andI orth (tail_width size inv cap)))))

#print axioms Cut.prepared_at_rank

end LeanProofs.IPRA.Analysis.PairedDiscriminants
