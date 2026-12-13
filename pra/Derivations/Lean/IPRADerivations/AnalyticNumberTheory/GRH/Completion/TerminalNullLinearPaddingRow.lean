import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLinearPaddingBlock
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLinearPaddingActive

/-! Collapse the row selector at each site and height, including padded columns. -/

set_option autoImplicit false
set_option maxHeartbeats 860000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.FiniteSetExponential (pair_fst pair_snd)
open GaussianRationalHorner (qmul qzero subst_qmul)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_left qmul_zero_right)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalHorner (qmul_canonical canonical canonical_congr subst_qzero)
open GaussianRationalFiberVandermonde (delta subst_delta)
open GaussianRationalMatrixFiniteSums (scalarDot subst_scalarDot sum_delta_canonical delta_body_at)
open GaussianRationalRowIndependence (transpose subst_transpose)
open GaussianReciprocalHorner (qmul_associative)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianRationalFiniteSum (sum sum_canonical sum_index_congr)
open GaussianRationalBlockSums (blockBody block_body_at sum_blocks)
open GaussianRationalFiniteProduct (offset_at)
open GaussianRationalMatrixFiniteSums (sum_zero_of_terms sum_split)
open GaussianRationalSyntheticDivision (qadd_congr)
open GaussianReciprocalHorner (qadd_zero_right)
local notation "chunk" => GaussianRationalBlockSums.blockBody
open GaussianRationalBlockSums (blockTotal)
open GaussianRationalHorner (subst_qadd)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem site_row_at (Y G C m N r s h k b a y : PTm n)
    (hh : Γ ⊢[PRAAx] lt h N) (hk : Γ ⊢[PRAAx] lt k h)
    (hb : Γ ⊢[PRAAx] lt b N) (ha : Γ ⊢[PRAAx] lt a m) :
    Γ ⊢[PRAAx] inst2 (chunk siteBody) ((r*N+h)*N+k)
      (pairT N (siteData Y G C m N a (s*N+b) y)) ≐
        qmul (delta r s) (activeValue Y G C N r h k b a y) := by
  refine flat_block_delta _ _ _ _ b _ hb (qmul_canonical _ _) ?_
  ipra_enter [ht] with [hh,hk,hb,ha] using [subst_siteData,subst_activeValue,subst_delta,subst_qmul]
  exact active_term _ _ _ _ _ _ _ _ _ _ _ _ _ hh hk hb ht ha

theorem site_row_outside (Y G C m N r h k a c y : PTm n)
    (hh : Γ ⊢[PRAAx] lt h N) (hk : Γ ⊢[PRAAx] lt k N)
    (ha : Γ ⊢[PRAAx] lt a m) (pad : Γ ⊢[PRAAx] le h k) :
    Γ ⊢[PRAAx] inst2 (chunk siteBody) ((r*N+h)*N+k)
      (pairT N (siteData Y G C m N a c y)) ≐ qzero := by
  refine flat_block_zero _ _ _ _ ?_
  ipra_enter [ht] with [hh,hk,ha,pad] using [subst_siteData]
  exact site_term_padded _ _ _ _ _ _ _ _ _ _ _ _ hh hk ht ha pad

#print axioms site_row_at
#print axioms site_row_outside

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
