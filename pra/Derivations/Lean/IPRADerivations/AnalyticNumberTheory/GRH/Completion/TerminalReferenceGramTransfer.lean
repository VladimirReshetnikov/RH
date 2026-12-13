import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalReferenceGramBlocks
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalReferenceGramCoordinates

/-! An injective filling preserves the rank of the entire stack.
Rank tests can therefore be performed on the shorter coordinate
list before the same filling is applied to every class. -/

set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalReferenceGram

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianRationalRankKernelComparison (rank_eq_of_same_kernel)
open GaussianRationalRankNullityCriterion (rank subst_rank)
open GaussianRationalRightMapComposition (left_map_preserves_null)
open GaussianRationalRowElimination (rowDot nullRows null_at subst_nullRows)
open RationalRowSpanGaussianEmbedding (matrix subst_matrix)
open TerminalGeneratorFilling (filled subst_filled)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem to_coordinates (F X c b N k v : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (hn : Γ ⊢[PRAAx] le one N) (r : Γ ⊢[PRAAx] rank (matrix F b N) b N ≐ N)
    (h : Γ ⊢[PRAAx] nullRows (filled F X c b N k) (b*c) k v) :
    Γ ⊢[PRAAx] nullRows (coordinates X c N k) (N*c) k v := by
  unfold nullRows
  ipra_enter [ht] with [hb,hn,r,h] using [subst_rank,subst_nullRows,subst_filled,subst_coordinates,subst_matrix]
  ipra_scope t sh Δ
  have pos := Common.pos_of_one_le hn
  have hp := Division.quo_lt_of_lt_mul pos ht
  have hz := block_null _ _ _ _ _ _ _ _ hb hp r h
  exact (coordinate_dot _ _ _ _ _ _ ht).eqTrans (null_at _ _ _ _ _ hz (div_mod_at (x := t) pos).andE₂)

theorem from_coordinates (F X c b N k v : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (hn : Γ ⊢[PRAAx] le one N)
    (h : Γ ⊢[PRAAx] nullRows (coordinates X c N k) (N*c) k v) :
    Γ ⊢[PRAAx] nullRows (filled F X c b N k) (b*c) k v := by
  unfold nullRows
  ipra_enter [ht] with [hb,hn,h] using [subst_nullRows,subst_filled,subst_coordinates]
  ipra_scope t sh Δ shifting [F,X,c,b,N,k,v]
  have pos := Common.pos_of_one_le hb
  have hp := Division.quo_lt_of_lt_mul pos ht
  have qr := div_mod_at (x := t) pos
  have hz := class_null X' c' N' k' v' _ hn hp h
  have mul := left_map_preserves_null (matrix F' b' N') _ b' N' k' v' hz
  ipra_rw [qr.andE₁]
  exact (block_dot F' X' _ _ _ _ _ _ _ hb hp qr.andE₂).eqTrans (null_at _ _ _ _ _ mul qr.andE₂)

theorem filled_rank (F X c b N k : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (hn : Γ ⊢[PRAAx] le one N) (r : Γ ⊢[PRAAx] rank (matrix F b N) b N ≐ N) :
    Γ ⊢[PRAAx] rank (filled F X c b N k) (b*c) k ≐ rank (coordinates X c N k) (N*c) k := by
  refine rank_eq_of_same_kernel _ _ _ _ _ (filled_shape _ _ _ _ _ _) (coordinate_shape _ _ _ _) ?_
  ipra_enter with [hb,hn,r] using [subst_rank,subst_matrix,subst_filled,subst_coordinates]
  exact .andI (.impI (to_coordinates _ _ _ _ _ _ _ hb.wk hn.wk r.wk Prf.hyp0))
    (.impI (from_coordinates _ _ _ _ _ _ _ hb.wk hn.wk Prf.hyp0))

#print axioms to_coordinates
#print axioms from_coordinates
#print axioms filled_rank

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalReferenceGram
