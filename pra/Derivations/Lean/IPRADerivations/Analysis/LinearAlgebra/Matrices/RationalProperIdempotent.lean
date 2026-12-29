import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalIdempotentBasis
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalIdempotentLoss
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRankZero
import IPRADerivations.Core.OrderTactics

/-! # The rank of a proper rational idempotent

Both the idempotent and its complement have positive rank. Their
traces add to the dimension, giving a strict upper bound even for
an oblique projection. -/

set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 17500

namespace LeanProofs.IPRA.Analysis.RationalIdempotentBasis

open_ipra
open LeanProofs.IPRA.OrderTactics (one_le_of_ne_zero)
open RationalBlockTriangular (zeroMat)
open RationalIdentityMetric (sym pivots)
open RationalIndependentColumns (complement complement_count idempotent zero_of_selected_rank)
open RationalMatrixAlgebra (identityMat matEq matEq_symm)
open RationalMatrixTraceAndProjectors (matEq_of_matSub_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E m : PTm n}

theorem rank_pos (live : Γ ⊢[PRAAx] neg (matEq E (zeroMat m m) m m)) :
    Γ ⊢[PRAAx] le one (rank E m) := by
  apply one_le_of_ne_zero
  ipra_enter [z] with [live]
  exact live.impE (zero_of_selected_rank (sym m) (pivots m) z)

theorem rank_lt (h : Γ ⊢[PRAAx] idempotent E m)
    (proper : Γ ⊢[PRAAx] neg (matEq E (identityMat m) m m)) :
    Γ ⊢[PRAAx] lt (rank E m) m := by
  have pos : Γ ⊢[PRAAx] le one (rank (complement E m) m) := by
    apply rank_pos
    ipra_enter [z] with [proper]
    exact proper.impE (matEq_symm (matEq_of_matSub_zero z))
  have total := complement_count (identityMat m) E m _ (sym m) (pivots m) h (trace h)
  exact le_congr ((succ_add zero _).eqTrans (congrSucc (zero_add _))) total
    (add_le_add_right (rank E m) pos)

theorem proper_rank (h : Γ ⊢[PRAAx] idempotent E m)
    (p : Γ ⊢[PRAAx] neg (matEq E (zeroMat m m) m m) ⋏ neg (matEq E (identityMat m) m m)) :
    Γ ⊢[PRAAx] le one (rank E m) ⋏ lt (rank E m) m :=
  .andI (rank_pos p.andE₁) (rank_lt h p.andE₂)

#print axioms rank_pos
#print axioms rank_lt
#print axioms proper_rank

end LeanProofs.IPRA.Analysis.RationalIdempotentBasis
