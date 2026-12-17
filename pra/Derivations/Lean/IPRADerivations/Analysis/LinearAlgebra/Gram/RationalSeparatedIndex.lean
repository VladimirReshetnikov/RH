import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalColumnIndexReader
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalImageDirectSum

/-! # The index of two separately detected families

Suppose one rational map sends a generating family to two diagonal
blocks. When the sum of their ranks is an upper bound on the rank
of the family, each selection index is the product of the two
component indices. All three generating families may be redundant. -/

set_option autoImplicit false
set_option maxHeartbeats 980000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.Analysis.RationalFrameIndex

open_ipra
open RationalCommonIndex (frameIndex)
open RationalImageIntersection (directSum directSum_integer directSum_section directSum_product
  directSum_magnitude)
open RationalIntegralBlocks (integerRect integer_mul)
open RationalIntegralProjection (rank sectionOf readMap read)
open RationalMatrixAlgebra
open RationalMetricGraph (columnIndex)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B X Y P R W b c d m k r s : PTm n}

theorem reader_at (size : Γ ⊢[PRAAx] rank A b m ≐ r) :
    Γ ⊢[PRAAx] matEq (matMul (readMap A b m) A r b m)
      (RationalIntegralProjection.map A b m) r m := by
  have eq := read (Γ := Γ) A b m
  dsimp only at eq
  ipra_rw [size] at eq using [subst_matEq,subst_matMul]
  exact eq

theorem read_sum (ra : Γ ⊢[PRAAx] rank A b m ≐ r) (rb : Γ ⊢[PRAAx] rank B c k ≐ s)
    (eq : Γ ⊢[PRAAx] matEq (matMul R P (b+c) d (m+k))
      (directSum A B b c m k) (b+c) (m+k)) :
    let D := directSum (readMap A b m) (readMap B c k) r s b c
    let T := directSum (RationalIntegralProjection.map A b m) (RationalIntegralProjection.map B c k) r s m k
    Γ ⊢[PRAAx] matEq (matMul (matMul D R (r+s) (b+c) d) P (r+s) d (m+k)) T (r+s) (m+k) := by
  intro D T
  exact matEq_trans (matMul_assoc D R P (r+s) (b+c) d (m+k))
    (matEq_trans (matMul_congr_right D _ _ _ eq)
      (directSum_product (reader_at ra) (reader_at rb)))

theorem separated_rank_le
    (eq : Γ ⊢[PRAAx] matEq (matMul R P (b+c) d (m+k))
      (directSum A B b c m k) (b+c) (m+k)) :
    Γ ⊢[PRAAx] le (rank A b m + rank B c k) (rank P d (m+k)) :=
  reader_bound (read_sum (.eqRefl _) (.eqRefl _) eq) (directSum_section
    (RationalIntegralProjection.selected A b m).andE₂.andE₂.andE₁
    (RationalIntegralProjection.selected B c k).andE₂.andE₂.andE₁)

theorem separated_index (ix : Γ ⊢[PRAAx] integerRect X m r) (iy : Γ ⊢[PRAAx] integerRect Y k s)
    (ra : Γ ⊢[PRAAx] rank A b m ≐ r) (rb : Γ ⊢[PRAAx] rank B c k ≐ s)
    (upper : Γ ⊢[PRAAx] le (rank P d (m+k)) (r+s))
    (eq : Γ ⊢[PRAAx] matEq (matMul R P (b+c) d (m+k))
      (directSum A B b c m k) (b+c) (m+k)) :
    Γ ⊢[PRAAx] rank P d (m+k) ≐ r+s ⋏
      columnIndex P (directSum X Y m k r s) d (m+k) (r+s) ≐
        columnIndex A X b m r * columnIndex B Y c k s := by
  have rows := read_sum ra rb eq
  have a := selected_at ra
  have b' := selected_at rb
  have sectionEq := directSum_section a.andE₂.andE₂.andE₁ b'.andE₂.andE₂.andE₁
  have it := directSum_integer a.andE₁ b'.andE₁
  have ih := directSum_integer a.andE₂.andE₁ b'.andE₂.andE₁
  have iq := directSum_integer ix iy
  refine .andI (rank_of_reader upper rows sectionEq)
    ((column_index_read it ih iq upper rows sectionEq).eqTrans ?_)
  exact directSum_magnitude (integer_mul a.andE₁ ix) (integer_mul b'.andE₁ iy)
    (integer_mul it iq) (directSum_product (matEq_refl _ r r) (matEq_refl _ s s))

theorem separated_selection (ip : Γ ⊢[PRAAx] integerRect P d (m+k))
    (iw : Γ ⊢[PRAAx] integerRect W d (r+s))
    (ix : Γ ⊢[PRAAx] integerRect X m r) (iy : Γ ⊢[PRAAx] integerRect Y k s)
    (ra : Γ ⊢[PRAAx] rank A b m ≐ r) (rb : Γ ⊢[PRAAx] rank B c k ≐ s)
    (upper : Γ ⊢[PRAAx] le (rank P d (m+k)) (r+s))
    (eq : Γ ⊢[PRAAx] matEq (matMul R P (b+c) d (m+k))
      (directSum A B b c m k) (b+c) (m+k))
    (full : Γ ⊢[PRAAx] rank W d (r+s) ≐ r+s)
    (sel : Γ ⊢[PRAAx] matEq W (matMul P (directSum X Y m k r s) d (m+k) (r+s)) d (r+s)) :
    Γ ⊢[PRAAx] frameIndex W d (r+s) ≐
      frameIndex P d (m+k) * (columnIndex A X b m r * columnIndex B Y c k s) := by
  ipra_rcases separated_index ix iy ra rb upper eq as ⟨size,idx⟩
  exact (index_of_selection iw full ip (directSum_integer ix iy) size sel).eqTrans
    (congrMul (.eqRefl _) idx)

#print axioms separated_rank_le
#print axioms separated_index
#print axioms separated_selection

end LeanProofs.IPRA.Analysis.RationalFrameIndex
