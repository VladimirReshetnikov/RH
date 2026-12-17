import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSeparatedIndex

/-! # Rank and index of two selections detected by nonsingular minors

The selected columns span the original family over the rationals.
The two tests need only recover independent columns on their own
selections and vanish on the opposite family. -/

set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.Analysis.RationalFrameIndex

open_ipra
open RationalCommonIndex (frameIndex)
open RationalImageIntersection (directSum directSum_product directSum_section)
open RationalIntegralBlocks (integerRect)
open RationalIntegralProjection (rank rank_le)
open RationalMatrixAlgebra
open RationalMetricGraph (columnIndex)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B X Y P R W H L Z b c d m k r s : PTm n}

theorem detected_rank
    (inv : Γ ⊢[PRAAx] matEq (matMul H (matMul A X b m r) r b r) (identityMat r) r r) :
    Γ ⊢[PRAAx] le r (rank A b m) :=
  reader_bound (matEq_refl (matMul H A r b m) r m) (matEq_trans (matMul_assoc H A X r b m r) inv)

theorem separated_full
    (left : Γ ⊢[PRAAx] matEq (matMul H (matMul A X b m r) r b r) (identityMat r) r r)
    (right : Γ ⊢[PRAAx] matEq (matMul L (matMul B Y c k s) s c s) (identityMat s) s s)
    (eq : Γ ⊢[PRAAx] matEq (matMul R P (b+c) d (m+k))
      (directSum A B b c m k) (b+c) (m+k))
    (sel : Γ ⊢[PRAAx] matEq W (matMul P (directSum X Y m k r s) d (m+k) (r+s)) d (r+s)) :
    Γ ⊢[PRAAx] rank W d (r+s) ≐ r+s := by
  let T := directSum X Y m k r s
  let J := directSum H L r s b c
  have test := matEq_trans (matMul_congr_right R _ _ _ sel)
    (matEq_trans (matEq_symm (matMul_assoc R P T (b+c) d (m+k) (r+s)))
      (matEq_trans (matMul_congr_left T _ _ _ eq)
        (directSum_product (matEq_refl _ b r) (matEq_refl _ c s))))
  have inv := matEq_trans (matMul_congr_right J _ _ _ test) (directSum_section left right)
  have split := matEq_trans (matMul_assoc J R W (r+s) (b+c) d (r+s)) inv
  exact rank_of_reader (rank_le (matMul_id_right W d (r+s))) split
    (matMul_id_left (identityMat (r+s)) (r+s) (r+s))

theorem separated_span (ip : Γ ⊢[PRAAx] integerRect P d (m+k))
    (iw : Γ ⊢[PRAAx] integerRect W d (r+s))
    (ix : Γ ⊢[PRAAx] integerRect X m r) (iy : Γ ⊢[PRAAx] integerRect Y k s)
    (left : Γ ⊢[PRAAx] matEq (matMul H (matMul A X b m r) r b r) (identityMat r) r r)
    (right : Γ ⊢[PRAAx] matEq (matMul L (matMul B Y c k s) s c s) (identityMat s) s s)
    (eq : Γ ⊢[PRAAx] matEq (matMul R P (b+c) d (m+k))
      (directSum A B b c m k) (b+c) (m+k))
    (sel : Γ ⊢[PRAAx] matEq W (matMul P (directSum X Y m k r s) d (m+k) (r+s)) d (r+s))
    (span : Γ ⊢[PRAAx] matEq (matMul W Z d (r+s) (m+k)) P d (m+k)) :
    Γ ⊢[PRAAx] rank W d (r+s) ≐ r+s ⋏ frameIndex W d (r+s) ≐
      frameIndex P d (m+k) * (columnIndex A X b m r * columnIndex B Y c k s) := by
  have upper := rank_le span
  have total := le_trans (separated_rank_le eq) upper
  have ra := detected_rank left
  have rb := detected_rank right
  have first := le_antisymm (le_of_add_le_add_right
    (le_trans (add_le_add_left _ rb) total)) ra
  have second := le_antisymm (by ipra_le! with [ra,total]) rb
  have full := separated_full left right eq sel
  exact .andI full (separated_selection ip iw ix iy first second upper eq full sel)

#print axioms detected_rank
#print axioms separated_full
#print axioms separated_span

end LeanProofs.IPRA.Analysis.RationalFrameIndex
