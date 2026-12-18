import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSingularChange

/-! The first survivor in the raw radix order need not be the
identity. Translate the entire list on the right by its inverse
so that the first row of a level projection is the identity row. -/

set_option autoImplicit false
set_option maxHeartbeats 430000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular

open_ipra exports
open SpreadKrylov hiding digit
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open LeanProofs.IPRA.Foundations.BoundedReflection (allB exB wit all_elim all_intro all_cases ex_elim ex_intro ex_least ex_cases one_ne_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def initial (p N s : PTm n) := survivor p N s zero

def groupWord (p N s i : PTm n) :=
  product p N s (survivor p N s i) (reciprocal p N s (initial p N s))

def groupRank (p N s a : PTm n) := index p N s (product p N s a (initial p N s))

ipra_subst initial
ipra_subst groupWord
ipra_subst groupRank

theorem index_congr (p N s : PTm n) {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] index p N s a ≐ index p N s b := by
  ipra_rw [h] using [subst_index]

theorem survivor_belongs (p N s i : PTm n) (f : Γ ⊢[PRAAx] field p N)
    (hi : Γ ⊢[PRAAx] lt i (survivors p N s)) :
    Γ ⊢[PRAAx] belongs p N s (survivor p N s i) := by
  have h := enumerate _ _ _ _ f.andE₁ f.andE₂.andE₂ hi
  exact .andI h.andE₁ h.andE₂.andE₁

theorem initial_belongs (p N s : PTm n) (f : Γ ⊢[PRAAx] field p N) :
    Γ ⊢[PRAAx] belongs p N s (initial p N s) :=
  survivor_belongs _ _ _ zero f (nonempty _ _ _ f)

theorem first_word (p N s : PTm n) (f : Γ ⊢[PRAAx] field p N) :
    Γ ⊢[PRAAx] groupWord p N s zero ≐ identity p N s :=
  right_inverse p N s (initial p N s) f.andE₁ f.andE₂.andE₁ (initial_belongs _ _ _ f).andE₂

theorem word_belongs (p N s i : PTm n) (f : Γ ⊢[PRAAx] field p N)
    (hi : Γ ⊢[PRAAx] lt i (survivors p N s)) :
    Γ ⊢[PRAAx] belongs p N s (groupWord p N s i) :=
  product_belongs _ _ _ _ _ f (survivor_belongs _ _ _ _ f hi)
    (inverse_belongs _ _ _ _ f (initial_belongs _ _ _ f))

theorem rank_word (p N s i : PTm n) (f : Γ ⊢[PRAAx] field p N)
    (hi : Γ ⊢[PRAAx] lt i (survivors p N s)) :
    Γ ⊢[PRAAx] groupRank p N s (groupWord p N s i) ≐ i := by
  have hp := f.andE₁
  have hn := f.andE₂.andE₁
  have h := initial_belongs p N s f
  have u := left_inverse _ _ _ _ hp hn h.andE₁ h.andE₂
  have w := enumerate p N s i hp f.andE₂.andE₂ hi
  refine (index_congr p N s ?_).eqTrans w.andE₂.andE₂
  exact (product_assoc _ _ _ _ _ _ hp hn).eqTrans
    ((product_congr _ _ _ (.eqRefl _) u).eqTrans (right_identity _ _ _ _ hp hn w.andE₁))

theorem word_rank (p N s a : PTm n) (f : Γ ⊢[PRAAx] field p N)
    (ha : Γ ⊢[PRAAx] belongs p N s a) :
    let i := groupRank p N s a
    Γ ⊢[PRAAx] lt i (survivors p N s) ⋏ groupWord p N s i ≐ a := by
  have hp := f.andE₁
  have hn := f.andE₂.andE₁
  have h := initial_belongs p N s f
  have u := right_inverse _ _ _ _ hp hn h.andE₂
  have w := product_belongs _ _ _ _ _ f ha h
  have v := locate_tuple _ _ _ _ hp w.andE₁ w.andE₂
  refine .andI v.andE₁ ((product_congr _ _ _ v.andE₂ (.eqRefl _)).eqTrans ?_)
  exact (product_assoc _ _ _ _ _ _ hp hn).eqTrans
    ((product_congr _ _ _ (.eqRefl _) u).eqTrans (right_identity _ _ _ _ hp hn ha.andE₁))

#print axioms first_word
#print axioms word_belongs
#print axioms rank_word
#print axioms word_rank

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular
