import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLinearHomogeneousBlock

/-! The homogeneous sum splits into blocks only through the target degree. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qzero)
open GaussianRationalFiniteProduct (offset_at)
open GaussianRationalBlockSums (sum_blocks)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem homogeneous_truncate (f : PTm 2) (x b N k : PTm n) (hk : Γ ⊢[PRAAx] lt k b) :
    Γ ⊢[PRAAx] homogeneous f x b (succ N) k ≐
      GaussianRationalFiniteSum.sum (GaussianRationalBlockSums.blockBody (homogeneousBody f))
        (succ k) (blockInput x b N k) := by
  let g := GaussianRationalBlockSums.blockBody (homogeneousBody f)
  let y := blockInput x b N k
  have tail : Γ ⊢[PRAAx] GaussianRationalFiniteSum.sum (offB g) (monus b (succ k))
      (pairT (succ k) y) ≐ qzero := by
    refine GaussianRationalMatrixFiniteSums.sum_zero_of_terms _ _ _ ?_
    unfold y
    ipra_enter [hi] with [hk] using [subst_blockInput,subst_pairT]
    ipra_scope i sh Δ
    have h : Δ ⊢[PRAAx] lt (succ (sh k)+i) (sh b) := by
      refine lt_congr (.eqRefl _) (eq_add_of_le hk).eqSymm ?_
      exact le_congr (add_succ _ _) (.eqRefl _) (add_le_add_left _ hi)
    exact (offset_at _ _ _ _).eqTrans (homogeneous_above _ _ _ _ _ _ h (le_add_right _ _))
  refine (GaussianRationalFiniteSum.sum_index_congr _ (pw_succ b N) (.eqRefl _)).eqTrans
    ((sum_blocks _ _ _ _).eqTrans ?_)
  refine (GaussianRationalFiniteSum.sum_index_congr g (eq_add_of_le hk) (.eqRefl y)).eqTrans
    ((GaussianRationalMatrixFiniteSums.sum_split _ _ _ _).eqTrans ?_)
  exact (GaussianRationalSyntheticDivision.qadd_congr (.eqRefl _) tail).eqTrans
    (GaussianReciprocalHorner.qadd_zero_right _ (GaussianRationalFiniteSum.sum_canonical _ _ _))

#print axioms homogeneous_truncate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
