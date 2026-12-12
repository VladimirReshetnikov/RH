import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitViewChange

/-! The three matrix identities for a common source word.
Only the two bases need be invertible. The source matrix
may even be singular at every place. -/

set_option autoImplicit false
set_option maxHeartbeats 330000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit

open_ipra exports
open SpreadSingular
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum
  (contract subst_contract boundedRange inverseLaw subst_boundedRange subst_inverseLaw)
open SpreadDualVolume (dimension support subst_dimension subst_support)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace ChainList

def transform (p N s a x : PTm n) := twoSided p N s (reciprocal p N s a) a x

ipra_subst transform

theorem undo_right (p N s a x : PTm n) (f : Γ ⊢[PRAAx] field p N)
    (ha : Γ ⊢[PRAAx] belongs p N s a) (hx : Γ ⊢[PRAAx] lt x (volume p N s)) :
    Γ ⊢[PRAAx] product p N s (product p N s x a) (reciprocal p N s a) ≐ x := by
  have hp := f.andE₁
  have hn := f.andE₂.andE₁
  exact (product_assoc _ _ _ _ _ _ hp hn).eqTrans
    ((product_congr _ _ _ (.eqRefl _) (right_inverse _ _ _ _ hp hn ha.andE₂)).eqTrans
      (right_identity _ _ _ _ hp hn hx))

theorem transform_action (p N s a x : PTm n) (f : Γ ⊢[PRAAx] field p N)
    (ha : Γ ⊢[PRAAx] belongs p N s a) :
    Γ ⊢[PRAAx] product p N s (reciprocal p N s a) x ≐
      product p N s (transform p N s a x) (reciprocal p N s a) :=
  (undo_right _ _ _ _ _ f ha (product_lt _ _ _ _ _ f.andE₁ f.andE₂.andE₁)).eqSymm

theorem relative_action (p N s a b x : PTm n) (f : Γ ⊢[PRAAx] field p N)
    (ha : Γ ⊢[PRAAx] belongs p N s a) (hb : Γ ⊢[PRAAx] belongs p N s b) :
    Γ ⊢[PRAAx] product p N s (relative p N s a b) (transform p N s b x) ≐
      product p N s (transform p N s a x) (relative p N s a b) := by
  have hp := f.andE₁
  have hn := f.andE₂.andE₁
  let u := reciprocal p N s a
  let v := reciprocal p N s b
  let w := relative p N s a b
  have e : Γ ⊢[PRAAx] product p N s w v ≐ u :=
    undo_right _ _ _ _ _ f hb (reciprocal_lt _ _ _ _ hp hn)
  have left := (product_assoc p N s w (product p N s v x) b hp hn).eqSymm.eqTrans
    (product_congr p N s ((product_assoc _ _ _ _ _ _ hp hn).eqSymm.eqTrans
      (product_congr p N s e (.eqRefl _))) (.eqRefl _))
  have right := (product_assoc p N s (product p N s u x) a w hp hn).eqTrans
    (product_congr p N s (.eqRefl _) (back_to_base p N s a b f ha hb))
  exact left.eqTrans right.eqSymm

#print axioms undo_right
#print axioms transform_action
#print axioms relative_action

end ChainList

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
