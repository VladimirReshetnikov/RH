import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalIdentityMetric
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalIdempotentLoss
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRankRestriction
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSelectedFactorization

/-! # Adding ranks across a zero product

If A W vanishes, the columns of W lie in the kernel of A. The coordinates
of the selected columns of A split off a complementary space, whose
dimension is the rank of A. The two ranks may use different metrics. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 9500

namespace LeanProofs.IPRA.Analysis.RationalIndependentColumns

open_ipra
open RationalBlockTriangular (zeroMat matMul_zero_left matMul_zero_right)
open RationalIdentityMetric (sym pivots)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matMul_sub_left matSub_congr_matEq matSub_zero_right
  matTrace_mul_cyclic matTrace_congr_matEq matTrace_id)
open RationalSymmetricFactorization (symmetric positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G H A W b m k : PTm n}

private theorem split_kernel {J C r : PTm n}
    (hs : Γ ⊢[PRAAx] symmetric H m) (hp : Γ ⊢[PRAAx] positivePivots H m)
    (read : Γ ⊢[PRAAx] matEq (matMul C J r m r) (identityMat r) r r)
    (kill : Γ ⊢[PRAAx] matEq (matMul C W r m k) (zeroMat r k) r k) :
    Γ ⊢[PRAAx] le (r + selectedRank H W m k) m := by
  let E := matMul J C m r m
  have fix := matEq_trans (matMul_assoc J C J m r m r)
    (matEq_trans (matMul_congr_right J m r r read) (matMul_id_right J m r))
  have idem : Γ ⊢[PRAAx] idempotent E m :=
    matEq_trans (matEq_symm (matMul_assoc E J C m m r m)) (matMul_congr_left C m r m fix)
  have tr := (matTrace_mul_cyclic (Γ := Γ) J C m r).eqTrans
    ((matTrace_congr_matEq read).eqTrans (matTrace_id r))
  have eq := complement_count H E m r hs hp idem tr
  have zero := matEq_trans (matMul_assoc J C W m r m k)
    (matEq_trans (matMul_congr_right J m r k kill) (matMul_zero_right m r k J))
  have span := matEq_trans (matMul_sub_left (identityMat m) E W m m k)
    (matEq_trans (matSub_congr_matEq (matMul_id_left W m k) zero) (matSub_zero_right W m k))
  have bound : Γ ⊢[PRAAx] le (selectedRank H W m k) (selectedRank H (complement E m) m m) :=
    rank_of_factor hs hp span
  exact le_congr (add_comm _ _) eq (add_le_add_right r bound)

theorem rank_add_of_zero_product
    (gs : Γ ⊢[PRAAx] symmetric G b) (gp : Γ ⊢[PRAAx] positivePivots G b)
    (hs : Γ ⊢[PRAAx] symmetric H m) (hp : Γ ⊢[PRAAx] positivePivots H m)
    (kill : Γ ⊢[PRAAx] matEq (matMul A W b m k) (zeroMat b k) b k) :
    Γ ⊢[PRAAx] le (selectedRank G A b m + selectedRank H W m k) m := by
  let r := selectedRank G A b m
  let L := reader G A b m r
  let J := columnSelector G A b m r
  have sel := selected_factorization G A b m gs gp
  have read := matEq_trans (matMul_assoc L A J r b m r)
    (matEq_trans (matMul_congr_right L r b r sel.andE₁) sel.andE₂.andE₂)
  exact split_kernel hs hp read (matEq_trans (matMul_assoc L A W r b m k)
    (matEq_trans (matMul_congr_right L r b k kill) (matMul_zero_right r b k L)))

/-- Multiply by a zero matrix on each side to recover the two dimension bounds. -/
theorem rank_dimensions (W k : PTm n)
    (hs : Γ ⊢[PRAAx] symmetric H m) (hp : Γ ⊢[PRAAx] positivePivots H m) :
    Γ ⊢[PRAAx] le (selectedRank H W m k) m ⋏ le (selectedRank H W m k) k :=
  .andI (le_trans (le_add_left _ _) (rank_add_of_zero_product (sym m) (pivots m) hs hp
    (matMul_zero_left m m k W)))
    (le_trans (le_add_right _ _) (rank_add_of_zero_product hs hp (sym k) (pivots k)
      (matMul_zero_right m k k W)))

#print axioms rank_add_of_zero_product
#print axioms rank_dimensions

end LeanProofs.IPRA.Analysis.RationalIndependentColumns
