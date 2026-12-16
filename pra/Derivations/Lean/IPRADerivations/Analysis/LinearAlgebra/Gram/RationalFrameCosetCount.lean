import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameCosetImage

/-! # An upper bound on coset positions by the size of the member set -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalSplitColumn.CosetTable

open_ipra
open LeanProofs.IPRA.Foundations.FilteredEnumeration
open RationalLatticeBox (rectKey subst_rectKey rectKey_lt)
open RationalMatrixAlgebra (identityMat)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {X M q ctx W G : PTm n} {S : PTm 2}

variable {K : PTm 2}

theorem relative_bounded (K : PTm 2) (X q ctx : PTm n) (hm : Γ ⊢[PRAAx] le one M) :
    Γ ⊢[PRAAx] boundedKeys K relativeProgram (pw (pw M q) q) (pw (pw M q) q)
      (arg X M q ctx) := by
  unfold boundedKeys
  ipra_enter [_hi,_a] with [hm] using [subst_arg,subst_inst2]
  exact lt_congr (relativeProgram_at _ _ _ _ _).eqSymm (.eqRefl _) (rectKey_lt _ _ _ hm)

theorem relative_distinct (K : PTm 2) (ctx : PTm n) (hm : Γ ⊢[PRAAx] le one M)
    (x : Γ ⊢[PRAAx] basisLift W G X q) :
    Γ ⊢[PRAAx] distinctKeys K relativeProgram (pw (pw M q) q) (arg X M q ctx) := by
  unfold distinctKeys
  ipra_enter [hi,_a] with [hm,x] using [subst_arg,subst_basisLift,subst_inst2]
  unfold distinctFrom
  ipra_enter [hj,_b,e] with [hm,x,hi] using [subst_arg,subst_basisLift,subst_inst2]
  refine relativeKey_injective hm x hi hj ?_
  exact (relativeProgram_at _ _ _ _ _).eqSymm.eqTrans (e.eqTrans (relativeProgram_at _ _ _ _ _))

theorem position_lt_count (hm : Γ ⊢[PRAAx] le one M)
    (x : Γ ⊢[PRAAx] basisLift W G X q)
    (unit : Γ ⊢[PRAAx] (canonical S).accepts (identityMat q) M q (parameters M q ctx)) :
    Γ ⊢[PRAAx] lt ((canonical S).position X M q (parameters M q ctx))
      (rank S (pw (pw M q) q) (parameters M q ctx)) := by
  have a := retained hm x (canonical_integral _ _ _ _) unit (canonical_covers _ _ _ _ hm)
  exact lt_of_lt_of_le (rank_lt_size _ (rectKey_lt X q q hm) a)
    (rank_le_of_injection (memberContext_at _ _ _ _) (relative_bounded _ _ _ _ hm)
      (relative_distinct _ _ hm x) (maps_members S X M q ctx _))

#print axioms position_lt_count

end LeanProofs.IPRA.Analysis.RationalSplitColumn.CosetTable
