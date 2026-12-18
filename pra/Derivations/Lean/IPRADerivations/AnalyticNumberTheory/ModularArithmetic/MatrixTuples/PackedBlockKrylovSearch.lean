import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedSelectorFactor
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedBlockKrylov
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedFrameBounds

/-! # Stopping at the first dependent block of a Krylov sequence -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports
open LeanProofs.IPRA.Search (mu search_found search_minimal)
open LeanProofs.IPRA.Foundations.BoundedReflection (one_ne_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N b A i : PTm n}

def blockIndependent (p N b A i : PTm n) := frameTest p N (b*i) (blockKrylov p N b A i)

private def nextBlock : PTm 2 :=
  let y := fstT (var 1)
  let z := sndT (var 1)
  blockIndependent (fstT y) (sndT y) (fstT z) (sndT z) (succ (var 0))

def blockCount (p N b A : PTm n) := mu nextBlock (succ N) (pairT (pairT p N) (pairT b A))

ipra_subst blockIndependent [subst_frameTest,subst_blockKrylov]
ipra_subst blockCount [mu,subst_ap2]

private theorem nextBlock_at (p N b A i : PTm n) :
    Γ ⊢[PRAAx] inst2 nextBlock i (pairT (pairT p N) (pairT b A)) ≐
      blockIndependent p N b A (succ i) := by
  ipra_eval [nextBlock,subst_blockIndependent]

theorem blockIndependent_first (A : PTm n) (hp : Γ ⊢[PRAAx] le two p) (hb : Γ ⊢[PRAAx] le b N) :
    Γ ⊢[PRAAx] blockIndependent p N b A one ≐ one := by
  unfold blockIndependent
  ipra_rw [Common.mul_one_right _,blockKrylov_one b N A (le_trans Common.one_le_two hp)]
    using [subst_frameTest]
  exact headIn_frame hp (eq_add_of_le hb)

theorem blockIndependent_bound (A : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] blockIndependent p N b A (succ N) ≐ zero := by
  have l := le_congr (IPRA.one_mul _) (.eqRefl _) (mul_le_mul_right (succ N) hb)
  refine .orE (frameTest_cases _ _ _ _) .hyp0 ?_
  exact not_succ_le_self _ _ (le_trans l.wk (width_le_height hp.wk (frameInverse_spec Prf.hyp0).andE₂))

theorem blockCount_spec (A : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hl : Γ ⊢[PRAAx] le one b) (hb : Γ ⊢[PRAAx] le b N) :
    let i := blockCount p N b A
    Γ ⊢[PRAAx] le one i ⋏ blockIndependent p N b A i ≐ one ⋏ blockIndependent p N b A (succ i) ≐ zero := by
  have e := (nextBlock_at p N b A N).eqTrans (blockIndependent_bound A hp hl)
  have h := (nextBlock_at p N b A (blockCount p N b A)).eqSymm.eqTrans
    (search_found e (le_refl _)).andE₂.andE₁
  ipra_cases (zero_or_succ (blockCount p N b A)) as [z,s] with [hp,hb,h]
  · ipra_rw [z] at h using [subst_blockIndependent]
    exact one_ne_zero _ ((blockIndependent_first A hp hb).eqSymm.eqTrans h)
  have r := le_congr s (.eqRefl _) (le_refl _)
  have v := search_minimal (f := nextBlock) (x := pairT (pairT p N) (pairT b A)) r
  refine .andI (le_congr (.eqRefl _) s.eqSymm (Common.one_le_succ _)) (.andI ?_ h)
  ipra_rw [s] using [subst_blockIndependent]
  exact .orE (frameTest_cases _ _ _ _)
    (.botE _ (v.wk.impE ((nextBlock_at _ _ _ _ _).eqTrans .hyp0))) .hyp0

#print axioms blockIndependent_first
#print axioms blockIndependent_bound
#print axioms blockCount_spec

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
