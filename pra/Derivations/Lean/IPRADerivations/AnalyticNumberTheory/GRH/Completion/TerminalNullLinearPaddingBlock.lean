import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLinearPaddingZero
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.GaussianRationalBlockSums

/-! Select one entry in a Gaussian block or discard the block if all its entries vanish. -/

set_option autoImplicit false
set_option maxHeartbeats 1040000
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

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem flat_block_at (f : PTm 2) (N i x j : PTm n) :
    Γ ⊢[PRAAx] inst2 (offB f) j (pairT (N*i) x) ≐ inst2 f (i*N+j) x :=
  (offset_at _ _ _ _).eqTrans (congrInst2 _ (congrAdd (mul_comm _ _) (.eqRefl _)) (.eqRefl _))

theorem flat_block_zero (f : PTm 2) (N i x : PTm n)
    (z : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      inst2 f (Syn.shift i * Syn.shift N + var 0) (Syn.shift x) ≐ qzero)) :
    Γ ⊢[PRAAx] inst2 (GaussianRationalBlockSums.blockBody f) i (pairT N x) ≐ qzero := by
  refine (GaussianRationalBlockSums.block_body_at _ _ _ _).eqTrans (sum_zero_of_terms _ _ _ ?_)
  ipra_enter [hj] using [subst_pairT]
  exact (flat_block_at _ _ _ _ _).eqTrans (z.allOpen.wk.impE hj)

theorem flat_block_delta (f : PTm 2) (N i x b v : PTm n)
    (hb : Γ ⊢[PRAAx] lt b N) (hv : Γ ⊢[PRAAx] canonical v)
    (z : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      inst2 f (Syn.shift i * Syn.shift N + var 0) (Syn.shift x) ≐
        qmul (delta (Syn.shift b) (var 0)) (Syn.shift v))) :
    Γ ⊢[PRAAx] inst2 (GaussianRationalBlockSums.blockBody f) i (pairT N x) ≐ v := by
  refine (GaussianRationalBlockSums.block_body_at _ _ _ _).eqTrans (Prf.eqTrans ?_
    (sum_delta_canonical (var 1) N b v hb hv))
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hj] using [subst_pairT]
  exact (flat_block_at _ _ _ _ _).eqTrans
    ((z.allOpen.wk.impE hj).eqTrans (delta_body_at (var 1) _ _ _).eqSymm)

#print axioms flat_block_at
#print axioms flat_block_zero
#print axioms flat_block_delta

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
