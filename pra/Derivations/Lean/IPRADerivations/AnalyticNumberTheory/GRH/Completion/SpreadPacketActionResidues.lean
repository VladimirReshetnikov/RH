import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPacketActionAmbient
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSingularReindex

/-! Implement class translation and left division on the actual residual matrix group. The row addresses are the ranks in the survivor enumeration normalized to put the identity at zero. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketAction

open_ipra
open LeanProofs.IPRA.Analysis
open SpreadSingular (field survivors groupWord groupRank product reciprocal subst_groupWord
  subst_groupRank subst_product subst_reciprocal word_belongs product_belongs inverse_belongs
  word_rank rank_word first_word rank_congr product_congr product_assoc right_inverse
  left_identity right_identity)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def times (p N s i j : PTm n) :=
  groupRank p N s (product p N s (groupWord p N s i) (groupWord p N s j))

def divide (p N s g h : PTm n) :=
  groupRank p N s (product p N s (reciprocal p N s (groupWord p N s g)) (groupWord p N s h))

ipra_subst times
ipra_subst divide

theorem times_read (p N s i j : PTm n) (f : Γ ⊢[PRAAx] field p N)
    (hi : Γ ⊢[PRAAx] lt i (survivors p N s)) (hj : Γ ⊢[PRAAx] lt j (survivors p N s)) :
    Γ ⊢[PRAAx] lt (times p N s i j) (survivors p N s) ⋏
      groupWord p N s (times p N s i j) ≐ product p N s (groupWord p N s i) (groupWord p N s j) :=
  word_rank _ _ _ _ f (product_belongs _ _ _ _ _ f (word_belongs _ _ _ _ f hi) (word_belongs _ _ _ _ f hj))

theorem zero_right (p N s i : PTm n) (f : Γ ⊢[PRAAx] field p N)
    (hi : Γ ⊢[PRAAx] lt i (survivors p N s)) :
    Γ ⊢[PRAAx] times p N s i zero ≐ i := by
  have e := right_identity _ _ _ _ f.andE₁ f.andE₂.andE₁ (word_belongs _ _ _ _ f hi).andE₁
  exact (rank_congr _ _ _ ((product_congr _ _ _ (.eqRefl _) (first_word _ _ _ f)).eqTrans e)).eqTrans
    (rank_word _ _ _ _ f hi)

theorem divide_read (p N s g h : PTm n) (f : Γ ⊢[PRAAx] field p N)
    (hg : Γ ⊢[PRAAx] lt g (survivors p N s)) (hh : Γ ⊢[PRAAx] lt h (survivors p N s)) :
    Γ ⊢[PRAAx] lt (divide p N s g h) (survivors p N s) ⋏
      product p N s (groupWord p N s g) (groupWord p N s (divide p N s g h)) ≐ groupWord p N s h := by
  have a := word_belongs _ _ _ _ f hg
  have b := word_belongs _ _ _ _ f hh
  have e := word_rank _ _ _ _ f (product_belongs _ _ _ _ _ f (inverse_belongs _ _ _ _ f a) b)
  have u := right_inverse _ _ _ _ f.andE₁ f.andE₂.andE₁ a.andE₂
  refine .andI e.andE₁ ((product_congr _ _ _ (.eqRefl _) e.andE₂).eqTrans ?_)
  exact (product_assoc _ _ _ _ _ _ f.andE₁ f.andE₂.andE₁).eqSymm.eqTrans
    ((product_congr _ _ _ u (.eqRefl _)).eqTrans
      (left_identity _ _ _ _ f.andE₁ f.andE₂.andE₁ b.andE₁))

theorem divide_left (p N s g h : PTm n) (f : Γ ⊢[PRAAx] field p N)
    (hg : Γ ⊢[PRAAx] lt g (survivors p N s)) (hh : Γ ⊢[PRAAx] lt h (survivors p N s)) :
    Γ ⊢[PRAAx] times p N s g (divide p N s g h) ≐ h :=
  (rank_congr _ _ _ (divide_read _ _ _ _ _ f hg hh).andE₂).eqTrans (rank_word _ _ _ _ f hh)

theorem divide_translate (p N s i g h : PTm n) (f : Γ ⊢[PRAAx] field p N)
    (hi : Γ ⊢[PRAAx] lt i (survivors p N s))
    (hg : Γ ⊢[PRAAx] lt g (survivors p N s)) (hh : Γ ⊢[PRAAx] lt h (survivors p N s)) :
    Γ ⊢[PRAAx] times p N s (times p N s i g) (divide p N s g h) ≐ times p N s i h :=
  rank_congr _ _ _ ((product_congr _ _ _ (times_read _ _ _ _ _ f hi hg).andE₂ (.eqRefl _)).eqTrans
    ((product_assoc _ _ _ _ _ _ f.andE₁ f.andE₂.andE₁).eqTrans
      (product_congr _ _ _ (.eqRefl _) (divide_read _ _ _ _ _ f hg hh).andE₂)))

#print axioms times_read
#print axioms zero_right
#print axioms divide_read
#print axioms divide_left
#print axioms divide_translate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketAction
