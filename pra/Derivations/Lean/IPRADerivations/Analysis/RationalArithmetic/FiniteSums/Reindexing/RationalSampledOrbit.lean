import IPRADerivations.Core.EvalTactics
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalMeanCorrelation
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalRetraction
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalKernel

/-! # Restricting a family of permutations and its correlations to a sample -/

set_option autoImplicit false
set_option maxHeartbeats 470000

namespace LeanProofs.IPRA.Analysis.RationalSignedPairing

open_ipra
open LeanProofs.IPRA.Combinatorics.FiniteRetraction (embeds)
open GaussianRationalPermutationSum (range_at inverse_at)
open RationalFiniteSum (sum)
open RationalPermutationSum (permutes subst_permutes of_embeddings)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p q t : PTm 2} {N i z u : PTm n}

def sampleMove (p t : PTm 2) : PTm 2 :=
  let d := sndT (var 1)
  inst2 p (var 0) (pairT (inst2 t (fstT (var 1)) (fstT d)) (sndT d))

theorem sampleMove_at (p t : PTm 2) (g i z u : PTm n) :
    Γ ⊢[PRAAx] inst2 (sampleMove p t) g (pairT i (pairT z u)) ≐
      inst2 p g (pairT (inst2 t i z) u) := by
  change Γ ⊢[PRAAx] Syn.subst ![g,pairT i (pairT z u)] (sampleMove p t) ≐ _
  simp only [sampleMove,subst_inst2,subst_pairT,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_pair_simp using [subst_inst2,subst_pairT]

private theorem sample_embeds (h : Γ ⊢[PRAAx] permutes p q N (pairT (inst2 t i z) u)) :
    Γ ⊢[PRAAx] embeds (sampleMove p t) (sampleMove q t) N N (pairT i (pairT z u)) := by
  unfold embeds
  ipra_enter [hg] with [h] using [subst_permutes,subst_inst2,subst_pairT]
  ipra_scope g sh Δ shifting [i,z,u]
  have e := sampleMove_at (Γ := Δ) p t g i' z' u'
  refine .andI (lt_congr e.eqSymm (.eqRefl _) (range_at _ _ _ _ h.andE₁ hg)) ?_
  exact (sampleMove_at _ _ _ _ _ _).eqTrans ((congrInst2 q e (.eqRefl _)).eqTrans
    (inverse_at _ _ _ _ _ h.andE₂.andE₂.andE₁ hg))

theorem sampleMove_perm (h : Γ ⊢[PRAAx] permutes p q N (pairT (inst2 t i z) u)) :
    Γ ⊢[PRAAx] permutes (sampleMove p t) (sampleMove q t) N (pairT i (pairT z u)) :=
  of_embeddings (sample_embeds h) (sample_embeds
    (.andI h.andE₂.andE₁ (.andI h.andE₁ (.andI h.andE₂.andE₂.andE₂ h.andE₂.andE₂.andE₁))))

theorem sample_correlation (p t f : PTm 2) (N i z u y : PTm n) :
    Γ ⊢[PRAAx] inst2 (correlation (sampleMove p t) f) i (args N (pairT z u) y) ≐
      inst2 (moved t (correlation p f)) i (pairT z (args N u y)) := by
  refine (correlation_at (sampleMove p t) f N (pairT z u) y i).eqTrans (Prf.eqTrans ?_
    ((moved_at t (correlation p f) i z (args N u y)).eqTrans (correlation_at p f N u y _)).eqSymm)
  apply RationalKernel.sum_eq
  ipra_enter [_hg] using [subst_inst2,subst_pairT]
  refine (dot_at _ _ _ _ _).eqTrans (Prf.eqTrans ?_ (dot_at _ _ _ _ _).eqSymm)
  refine RationalAlgebra.multiply_congr (.eqRefl _) ?_
  exact (moved_at _ _ _ _ _).eqTrans ((congrInst2 f (sampleMove_at _ _ _ _ _ _) (.eqRefl _)).eqTrans
    (moved_at _ _ _ _ _).eqSymm)

theorem sample_correlations (p t f : PTm 2) (N K z u y : PTm n) :
    Γ ⊢[PRAAx] correlations (sampleMove p t) f N K (pairT z u) y ≐
      sum (moved t (correlation p f)) K (pairT z (args N u y)) := by
  apply RationalKernel.sum_eq
  ipra_enter [_hi] using [subst_inst2,subst_pairT,subst_args]
  exact sample_correlation _ _ _ _ _ _ _ _

#print axioms sampleMove_at
#print axioms sampleMove_perm
#print axioms sample_correlation
#print axioms sample_correlations

end LeanProofs.IPRA.Analysis.RationalSignedPairing
