import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitLocalProduct

/-! For a fixed reference b, the relative matrix a⁻¹ b at a
single place determines a at that place. Only the original
tuples and their relative products need to be invertible. -/

set_option autoImplicit false
set_option maxHeartbeats 440000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit

open_ipra exports
open SpreadSingular
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum
  (contract subst_contract boundedRange inverseLaw subst_boundedRange subst_inverseLaw)
open SpreadDualVolume (dimension support subst_dimension subst_support)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace ChainList

theorem cancel_right (p N s l a c b : PTm n)
    (f : Γ ⊢[PRAAx] field p N) (hl : Γ ⊢[PRAAx] lt l s)
    (ha : Γ ⊢[PRAAx] belongs p N s a) (hc : Γ ⊢[PRAAx] belongs p N s c)
    (hb : Γ ⊢[PRAAx] belongs p N s b)
    (e : Γ ⊢[PRAAx] slice p N l (product p N s a b) ≐ slice p N l (product p N s c b)) :
    Γ ⊢[PRAAx] slice p N l a ≐ slice p N l c := by
  have hp := f.andE₁
  have hn := f.andE₂.andE₁
  have inv := right_inverse p N s b hp hn hb.andE₂
  have undo (x : PTm n) (hx : Γ ⊢[PRAAx] belongs p N s x) :=
    (product_assoc p N s x b (reciprocal p N s b) hp hn).eqTrans
      ((product_congr p N s (.eqRefl _) inv).eqTrans (right_identity _ _ _ _ hp hn hx.andE₁))
  have same := product_slice p N s l hp hn hl e (.eqRefl (slice p N l (reciprocal p N s b)))
  ipra_rw [undo a ha,undo c hc] at same using [subst_slice]
  exact same

def relative (p N s a b : PTm n) := product p N s (reciprocal p N s a) b

ipra_subst relative

theorem back_to_base (p N s a b : PTm n)
    (f : Γ ⊢[PRAAx] field p N) (ha : Γ ⊢[PRAAx] belongs p N s a)
    (hb : Γ ⊢[PRAAx] belongs p N s b) :
    Γ ⊢[PRAAx] product p N s a (relative p N s a b) ≐ b := by
  have hp := f.andE₁
  have hn := f.andE₂.andE₁
  have inv := right_inverse p N s a hp hn ha.andE₂
  exact (product_assoc _ _ _ _ _ _ hp hn).eqSymm.eqTrans
    ((product_congr p N s inv (.eqRefl _)).eqTrans (left_identity _ _ _ _ hp hn hb.andE₁))

theorem recover_slice (p N s l a c b : PTm n)
    (f : Γ ⊢[PRAAx] field p N) (hl : Γ ⊢[PRAAx] lt l s)
    (ha : Γ ⊢[PRAAx] belongs p N s a) (hc : Γ ⊢[PRAAx] belongs p N s c)
    (hb : Γ ⊢[PRAAx] belongs p N s b)
    (e : Γ ⊢[PRAAx] slice p N l (relative p N s a b) ≐ slice p N l (relative p N s c b)) :
    Γ ⊢[PRAAx] slice p N l a ≐ slice p N l c := by
  have hr := product_belongs _ _ _ _ _ f (inverse_belongs _ _ _ _ f ha) hb
  refine cancel_right p N s l a c (relative p N s a b) f hl ha hc hr ?_
  have eq := product_slice p N s l f.andE₁ f.andE₂.andE₁ hl (.eqRefl (slice p N l c)) e
  refine Prf.eqTrans ?_ eq.eqSymm
  ipra_rw [back_to_base p N s a b f ha hb,back_to_base p N s c b f hc hb] using [subst_slice]

#print axioms cancel_right
#print axioms back_to_base
#print axioms recover_slice

end ChainList

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
