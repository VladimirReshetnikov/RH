import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLinearHomogeneousWord

/-! On a fixed final digit, the degree test reduces to the residual degree
on the prefix. The block offset agrees with radix append. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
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

theorem spike_residual (k d v q r : PTm n) (h : Γ ⊢[PRAAx] le v k) :
    Γ ⊢[PRAAx] spike k (qmul q r) (d+v) ≐ qmul r (spike (monus k v) q d) := by
  refine .orE (eq_or_ne d (monus k v)) ?_ ?_
  · have he := (add_comm (Γ := (d ≐ monus k v) :: Γ) d v).eqTrans
      ((congrAdd (.eqRefl _) Prf.hyp0).eqTrans (eq_add_of_le h.wk).eqSymm)
    exact (spike_hit _ _ _ he).eqTrans ((GaussianRationalPowerAlgebra.qmul_commutative _ _).eqTrans
      (qmul_congr (.eqRefl _) (spike_hit _ _ _ Prf.hyp0).eqSymm))
  · have he : neg (d ≐ monus k v) :: Γ ⊢[PRAAx] neg (d+v ≐ k) :=
      .impI (.impE Prf.hyp1 ((add_monus d v).eqSymm.eqTrans (congrMonus Prf.hyp0 (.eqRefl _))))
    exact (spike_miss _ _ _ he).eqTrans ((GaussianRationalSyntheticDivision.qmul_zero_right r).eqSymm.eqTrans
      (qmul_congr (.eqRefl _) (spike_miss _ _ _ Prf.hyp0).eqSymm))

theorem homogeneous_offset (f : PTm 2) (x b N k v e : PTm n) :
    Γ ⊢[PRAAx] inst2 (offB (homogeneousBody f)) e
      (pairT (pw b N*v) (homogeneousData x b (succ N) k)) ≐
      homogeneousTerm f x b (succ N) k (append b N e v) :=
  (offset_at _ _ _ _).eqTrans ((congrInst2 _ (by unfold append; ipra_ring :
    Γ ⊢[PRAAx] pw b N*v+e ≐ append b N e v) (.eqRefl _)).eqTrans
      (homogeneous_at _ _ _ _ _ _))

theorem homogeneous_shift (f : PTm 2) (x b N k v e : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (he : Γ ⊢[PRAAx] lt e (pw b N))
    (hv : Γ ⊢[PRAAx] lt v b) (h : Γ ⊢[PRAAx] le v k) :
    Γ ⊢[PRAAx] homogeneousTerm f x b (succ N) k (append b N e v) ≐
      qmul (GaussianScalarExponentialDiagonal.coefficient (inst2 f N x) v)
        (homogeneousTerm f x b N (monus k v) e) := by
  unfold homogeneousTerm digitTotal
  ipra_rw [total_degree_append _ _ _ _ hb he hv, exponential_word_append f x _ _ _ _ hb he hv]
    using [subst_spike]
  exact spike_residual _ _ _ _ _ h

#print axioms spike_residual
#print axioms homogeneous_offset
#print axioms homogeneous_shift

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
