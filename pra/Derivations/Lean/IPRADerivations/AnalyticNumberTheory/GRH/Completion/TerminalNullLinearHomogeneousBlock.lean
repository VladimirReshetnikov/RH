import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLinearHomogeneousDigit

/-! Each digit block is a scalar exponential coefficient times the
homogeneous sum for the preceding variables, or zero above the target. -/

set_option autoImplicit false
set_option maxHeartbeats 1370000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qzero qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalFiniteSum (sum subst_sum)
open GaussianRationalMonicReconstruction (spike subst_spike spike_hit spike_miss)
open TerminalFillingKronecker (totalDegree)
open TerminalFillingTraceLabelCounts (degreeCounts subst_degreeCounts)
open GaussianRationalFiniteProduct (offset_at)
open GaussianRationalFiniteSum (multiplyBody multiply_body_at sum_multiply)
open GaussianRationalBlockSums (blockBody block_body_at sum_blocks)
open GaussianScalarExponentialDiagonal (coefficient)
open LeanProofs.IPRA.Foundations.RuntimeWordAppend (append)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def blockInput (x b N k : PTm n) :=
  pairT (pw b N) (homogeneousData x b (succ N) k)
ipra_subst blockInput [subst_homogeneousData,pw,subst_ap2]

theorem homogeneous_block (f : PTm 2) (x b N k v : PTm n)
    (hk : Γ ⊢[PRAAx] lt k b) (h : Γ ⊢[PRAAx] le v k) :
    Γ ⊢[PRAAx] inst2 (GaussianRationalBlockSums.blockBody (homogeneousBody f)) v (blockInput x b N k) ≐
      qmul (GaussianScalarExponentialDiagonal.coefficient (inst2 f N x) v)
        (homogeneous f x b N (monus k v)) := by
  have hb := le_trans (Common.one_le_succ k) hk
  have hv := lt_of_le_of_lt h hk
  refine (GaussianRationalBlockSums.block_body_at _ _ _ _).eqTrans (Prf.eqTrans ?_ (sum_multiply _ _ _ _))
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [he] with [hb,hv,h] using [subst_homogeneousData,subst_pairT,pw,subst_ap2,
    GaussianScalarExponentialDiagonal.subst_coefficient,subst_inst2]
  refine (homogeneous_offset _ _ _ _ _ _ _).eqTrans ((homogeneous_shift _ _ _ _ _ _ _ hb he hv h).eqTrans ?_)
  exact (qmul_congr (.eqRefl _) (homogeneous_at _ _ _ _ _ _).eqSymm).eqTrans
    (multiply_body_at _ _ _ _).eqSymm

theorem homogeneous_above (f : PTm 2) (x b N k v : PTm n)
    (hv : Γ ⊢[PRAAx] lt v b) (h : Γ ⊢[PRAAx] lt k v) :
    Γ ⊢[PRAAx] inst2 (GaussianRationalBlockSums.blockBody (homogeneousBody f)) v (blockInput x b N k) ≐ qzero := by
  have hb := le_trans (Common.one_le_succ v) hv
  refine (GaussianRationalBlockSums.block_body_at _ _ _ _).eqTrans (GaussianRationalMatrixFiniteSums.sum_zero_of_terms _ _ _ ?_)
  ipra_enter [he] with [hb,hv,h] using [subst_homogeneousData,subst_pairT,pw,subst_ap2]
  refine (homogeneous_offset _ _ _ _ _ _ _).eqTrans (spike_miss _ _ _ (.impI ?_))
  have H := (total_degree_append _ _ _ _ hb he hv).eqSymm
  exact le_lt_absurd _ (le_congr (.eqRefl _) (H.wk.eqTrans Prf.hyp0) (le_add_left _ _)) h.wk

#print axioms homogeneous_block
#print axioms homogeneous_above

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
