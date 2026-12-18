import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnBasisRanks
import IPRADerivations.Foundations.SignedIncidence

/-! # Extending a signed group weight by zero to all matrices

Test the independent columns *after* packing. This lets subsequent
finite sums range freely over the remaining digits of each matrix. -/

set_option autoImplicit false
set_option maxHeartbeats 620000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open SpreadSingular hiding initial subst_initial
open LeanProofs.IPRA.Foundations.BoundedReflection (sgB)
open LeanProofs.IPRA.Foundations.SignedIncidence (weighted weighted_at)
open LeanProofs.IPRA.Combinatorics.FiniteRetraction (signed_sum)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N : PTm n}

def pullData (p N x : PTm n) := pairT (pairT p N) x

def pull (f : PTm 2) : PTm 2 :=
  let p := fstT (fstT (var 1))
  let N := sndT (fstT (var 1))
  inst2 f (groupRank p N one (matrix p N (var 0))) (sndT (var 1))

def selected (f : PTm 2) : PTm 2 :=
  inst2 f (asGroup (fstT (fstT (var 1))) (sndT (fstT (var 1))) (var 0)) (sndT (var 1))

def raw (f : ZB) := weighted ⟨pull f.pos,pull f.neg⟩ (sgB keep)
def rawData (p N x : PTm n) := pairT (pullData p N x) (data p N N)

ipra_subst pullData
ipra_subst rawData [subst_pullData,subst_data]

theorem pull_at (f : PTm 2) (p N x t : PTm n) :
    Γ ⊢[PRAAx] inst2 (pull f) t (pullData p N x) ≐
      inst2 f (groupRank p N one (matrix p N t)) x := by
  unfold pullData
  ipra_eval [pull,subst_inst2,subst_groupRank,subst_matrix]
  exact congrInst2 _ (by ipra_rw [fst_pair,fst_pair,snd_pair] using [subst_groupRank,subst_matrix]) (snd_pair _ _)

theorem selected_at (f : PTm 2) (p N x b : PTm n) :
    Γ ⊢[PRAAx] inst2 (selected f) b (pullData p N x) ≐ inst2 f (asGroup p N b) x := by
  unfold pullData
  ipra_eval [selected,subst_inst2,subst_asGroup]
  exact congrInst2 _ (by ipra_rw [fst_pair,fst_pair,snd_pair] using [subst_asGroup]) (snd_pair _ _)

theorem raw_at (f : ZB) (p N x t : PTm n) :
    ZT.toZ Γ ((raw f).val t (rawData p N x)) =
    ZT.toZ Γ (f.val (groupRank p N one (matrix p N t)) x) *
      ZT.toZ Γ (ZT.ofNat (inst2 (sgB keep) t (data p N N))) := by
  unfold raw rawData
  rw [weighted_at]
  simp only [ZB.toZ_val]
  rw [natEq (pull_at _ _ _ _ _),natEq (pull_at _ _ _ _ _)]

theorem selected_sum (f : PTm 2) (x : PTm n) (hf : Γ ⊢[PRAAx] field p N) :
    Γ ⊢[PRAAx] ap2 (sumF (selected f)) (survivors p N one) (pullData p N x) ≐
      frameSum (pull f) p N N (pullData p N x) := by
  refine (congrAp2 _ (survivors_eq_count hf.andE₂.andE₂ hf.andE₂.andE₁) (.eqRefl _)).eqTrans
    (frameSum_selected ?_)
  unfold indexed
  ipra_enter [_hb] using [subst_pullData,subst_count]
  exact (selected_at _ _ _ _ _).eqTrans (pull_at _ _ _ _ _).eqSymm

theorem group_sum (f : ZB) (x : PTm n) (hf : Γ ⊢[PRAAx] field p N) :
    Γ ⊢[PRAAx] ZT.eq (f.sum (survivors p N one) x)
      ((raw f).sum (pw (pw p N) N) (rawData p N x)) := by
  have h : Γ ⊢[PRAAx] ZT.eq ((ZB.mk (selected f.pos) (selected f.neg)).sum
      (survivors p N one) (pullData p N x)) (f.sum (survivors p N one) x) := by
    refine signed_sum (group_embedding hf) ?_
    ipra_enter [_hb] using [subst_pullData]
    apply ZT.derive
    simp only [ZB.toZ_val]
    rw [natEq (selected_at _ _ _ _ _),natEq (selected_at _ _ _ _ _),
      natEq (congrInst2 f.pos (groupAt_at _ _ _) (.eqRefl _)),
      natEq (congrInst2 f.neg (groupAt_at _ _ _) (.eqRefl _))]
  apply ZT.derive
  rw [← ZT.toZ_eq h]
  simp only [ZB.toZ_sum]
  rw [natEq (selected_sum f.pos x hf),natEq (selected_sum f.neg x hf)]
  rfl

#print axioms raw_at
#print axioms group_sum

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames
