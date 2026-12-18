import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnInitial
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSingularReindex
import IPRADerivations.Combinatorics.SignedReindex

/-! # Reindexing the survivor list by packed bases

The two enumerations have the same length. Reading the packed code of
a group word gives a left inverse to the change of index. -/

set_option autoImplicit false
set_option maxHeartbeats 620000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open SpreadSingular hiding initial subst_initial
open LeanProofs.IPRA.Foundations.FilteredEnumeration (rank sel_spec)
open LeanProofs.IPRA.Combinatorics.FiniteRetraction (embeds)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N b : PTm n}

def asGroup (p N b : PTm n) := groupRank p N one (basis p N b)
def asBasis (p N a : PTm n) := rank keep (code p N (groupWord p N one a)) (data p N N)

def groupAt : PTm 2 := asGroup (fstT (var 1)) (sndT (var 1)) (var 0)
def basisAtRank : PTm 2 := asBasis (fstT (var 1)) (sndT (var 1)) (var 0)

ipra_subst asGroup [subst_groupRank,subst_basis]
ipra_subst asBasis [rank,subst_code,subst_groupWord,subst_data]

theorem groupAt_at (p N b : PTm n) :
    Γ ⊢[PRAAx] inst2 groupAt b (pairT p N) ≐ asGroup p N b := by
  ipra_eval [groupAt,subst_asGroup]

theorem basisAtRank_at (p N a : PTm n) :
    Γ ⊢[PRAAx] inst2 basisAtRank a (pairT p N) ≐ asBasis p N a := by
  ipra_eval [basisAtRank,subst_asBasis]

theorem asGroup_spec (hf : Γ ⊢[PRAAx] field p N)
    (hb : Γ ⊢[PRAAx] lt b (survivors p N one)) :
    Γ ⊢[PRAAx] lt (asGroup p N b) (survivors p N one) ⋏
      groupWord p N one (asGroup p N b) ≐ basis p N b :=
  word_rank _ _ _ _ hf (basis_belongs hf hb)

theorem asBasis_asGroup (hf : Γ ⊢[PRAAx] field p N)
    (hb : Γ ⊢[PRAAx] lt b (survivors p N one)) :
    Γ ⊢[PRAAx] asBasis p N (asGroup p N b) ≐ b := by
  have hi := lt_congr (.eqRefl _) (survivors_eq_count hf.andE₂.andE₂ hf.andE₂.andE₁) hb
  have e := code_matrix hf.andE₁ hf.andE₂.andE₁ (frame_spec hi).andE₁
  unfold asBasis
  ipra_rw [(asGroup_spec hf hb).andE₂] using [rank,subst_code]
  exact (congrAp2 _ e (.eqRefl _)).eqTrans (sel_spec keep hi).andE₂.andE₂

theorem group_embedding (hf : Γ ⊢[PRAAx] field p N) :
    Γ ⊢[PRAAx] embeds groupAt basisAtRank (survivors p N one)
      (survivors p N one) (pairT p N) := by
  unfold embeds
  ipra_enter [hb] with [hf] using [subst_field,subst_survivors]
  ipra_rw [groupAt_at,basisAtRank_at]
  exact .andI (asGroup_spec hf hb).andE₁ (asBasis_asGroup hf hb)

#print axioms group_embedding

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames
