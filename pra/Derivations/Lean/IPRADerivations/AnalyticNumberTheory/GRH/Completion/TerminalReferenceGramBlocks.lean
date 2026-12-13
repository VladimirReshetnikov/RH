import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalReferenceGramFilled

/-! A null vector on a filled class block is already null on
the original coordinate table when the filling map is injective.
Class tables may have arbitrary encodings. -/

set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalReferenceGram

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianRationalHorner (qzero)
open GaussianRationalRankNullityCriterion (rank full_count_null_zero_at subst_rank)
open GaussianRationalRightMapRank (rightMap right_map_null_iff pullback_at)
open GaussianRationalRowElimination (shape rowDot nullRows null_at subst_shape subst_nullRows subst_dotData dot_body_at)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianTranslatedNonconstant (recode_congr recode_eq)
open RationalRowSpanGaussianEmbedding (matrix matrix_shape subst_matrix)
open TerminalGeneratorFilling (filled subst_filled)
open TerminalSourceShortNorm (stacked_row_at)
open private row_index_lt from IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Families.TerminalSourceShortNorm

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem reflect_null (A Z b N k v : PTm n) (s : Γ ⊢[PRAAx] shape A b N)
    (r : Γ ⊢[PRAAx] rank A b N ≐ N) (h : Γ ⊢[PRAAx] nullRows (rightMap A Z b N k) b k v) :
    Γ ⊢[PRAAx] nullRows Z N k v := by
  have u := (right_map_null_iff _ _ _ _ _ _).iffMp h
  unfold nullRows
  ipra_enter [hj] with [s,r,u] using [subst_shape,subst_rank,subst_nullRows]
  have a := full_count_null_zero_at _ _ _ _ _ s r u hj
  exact (recode_eq _ (GaussianRationalFiniteSum.sum_canonical _ _ _)).eqSymm.eqTrans
    ((recode_congr (pullback_at _ _ _ _ _ hj).eqSymm).eqTrans a)

theorem block_dot (F X c b N k v p i : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (hp : Γ ⊢[PRAAx] lt p c) (hi : Γ ⊢[PRAAx] lt i b) :
    Γ ⊢[PRAAx] rowDot (filled F X c b N k) k v (b*p+i) ≐
      rowDot (rightMap (matrix F b N) (entry X p) b N k) k v i := by
  unfold rowDot
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hj] with [hb,hp,hi] using [subst_dotData,subst_filled]
  exact (dot_body_at _ _ _ _).eqTrans
    ((qmul_congr (stacked_row_at _ _ _ _ _ _ _ _ _ hb hp hi hj) (.eqRefl _)).eqTrans
      (dot_body_at _ _ _ _).eqSymm)

theorem block_null (F X c b N k v p : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (hp : Γ ⊢[PRAAx] lt p c) (r : Γ ⊢[PRAAx] rank (matrix F b N) b N ≐ N)
    (h : Γ ⊢[PRAAx] nullRows (filled F X c b N k) (b*c) k v) :
    Γ ⊢[PRAAx] nullRows (entry X p) N k v := by
  refine reflect_null _ _ _ _ _ _ (matrix_shape _ _ _) r ?_
  unfold nullRows
  ipra_enter [hi] with [h,hb,hp] using [subst_nullRows,subst_filled,subst_matrix]
  exact (block_dot _ _ _ _ _ _ _ _ _ hb hp hi).eqSymm.eqTrans
    (null_at _ _ _ _ _ h (row_index_lt _ _ _ _ hp hi))

#print axioms reflect_null
#print axioms block_dot
#print axioms block_null

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalReferenceGram
