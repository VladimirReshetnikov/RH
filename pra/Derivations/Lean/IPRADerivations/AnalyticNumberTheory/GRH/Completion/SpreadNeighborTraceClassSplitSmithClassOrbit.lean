import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithClassActionCount

/-! The weighted isometry count for any rank is the same common
denominator. Its individual summands are supported at precisely the
rank's class. No freeness assumption on the isometry action is used. -/

set_option autoImplicit false
set_option maxHeartbeats 310000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith

open_ipra exports
open SpreadNeighborSplitChart (halfRank)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p k i : PTm n}

def orbitCell (s e p k i : PTm n) :=
  inst2 weights i (data s e p) * isoCount s e p k p (classRank s e p i)

ipra_subst orbitCell [subst_inst2,subst_data,subst_isoCount,subst_classRank]

def orbitTable : PTm 2 :=
  let u := fstT (var 1)
  let v := sndT (var 1)
  orbitCell (fstT u) (sndT u) (fstT v) (sndT v) (var 0)

def orbitSum (s e p k : PTm n) :=
  ap2 (sumF orbitTable) (classCount s e p) (pairT (pairT s e) (pairT p k))

ipra_subst orbitSum [subst_classCount]

theorem orbit_at (s e p k i : PTm n) :
    Γ ⊢[PRAAx] inst2 orbitTable i (pairT (pairT s e) (pairT p k)) ≐ orbitCell s e p k i := by
  ipra_eval [orbitTable,subst_orbitCell]

variable (s e : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le k (halfRank s e))
include hp hk

theorem orbit_delta (hi : Γ ⊢[PRAAx] lt i (classCount s e p)) :
    Γ ⊢[PRAAx] orbitCell s e p k i ≐ eqb (classIndex s e p k) i * common s e p := by
  have g := (class_kept s e hi).andE₁
  have c := class_criterion s e hp hk g
  have r := class_readback s e hi
  unfold orbitCell
  ipra_cases (lt_or_le zero (isoCount s e p k p (classRank s e p i))) as [h,z]
    with [hp,hk,hi,g,c,r]
  · have d := (c.andE₁.impE h).eqTrans r
    have a := related_symm s e hp hk hp g h
    have u := isoCount_left s e hp g hp hk hp g a
    exact (congrMul (.eqRefl _) u).eqTrans ((weight_exact s e hp hi).eqTrans
      ((congrMul (eqb_of_eq d) (.eqRefl _)).eqTrans (one_mul _)).eqSymm)
  · have a : le (isoCount s e p k p (classRank s e p i)) zero :: Γ ⊢[PRAAx]
        neg (classIndex s e p k ≐ i) := by
      refine .impI ?_
      have d := c.wk.andE₂.impE (Prf.hyp0.eqTrans r.wk.eqSymm)
      exact lt_irrefl zero _ (le_trans d z.wk)
    exact (congrMul (.eqRefl _) (le_antisymm z (zero_le _))).eqTrans
      ((mul_zero _).eqTrans ((congrMul (eqb_of_ne a) (.eqRefl _)).eqTrans (zero_mul _)).eqSymm)

theorem orbit_total : Γ ⊢[PRAAx] orbitSum s e p k ≐ common s e p := by
  have h := sum_delta (var 1) (x := common s e p) (class_complete s e hp hk).andE₁
  rw [show ∀ (i x : PTm n), inst2 (var 1 : PTm 2) i x = x by simp [inst2]] at h
  refine .eqTrans ?_ h
  apply sum_congr_bounded
  ipra_enter [hi] with [hp,hk] using [subst_prime,subst_halfRank,subst_classIndex,
    subst_classCount,subst_common]
  rw [inst2_dB,show ∀ (i x : PTm (n+1)), inst2 (var 1 : PTm 2) i x = x by simp [inst2]]
  ipra_rw [fst_pair,snd_pair]
  exact (orbit_at _ _ _ _ _).eqTrans (orbit_delta _ _ hp hk hi)

#print axioms orbit_at
#print axioms orbit_delta
#print axioms orbit_total

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith
