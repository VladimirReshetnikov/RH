import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnStable
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSplitConjugation
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSingularReindex

/-! # Intertwining on the initial columns of a basis

For a stable coordinate subspace, the equation G U = U S on a
frame U can be tested on a completion B of U. Changing coordinates
then prescribes exactly the first columns of B⁻¹ G B. -/

set_option autoImplicit false
set_option maxHeartbeats 670000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open SpreadSingular hiding initial subst_initial
open SpreadSplit.ChainList (transform back_to_base)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N A B G S i b : PTm n}

def intertwines (p N G S i t : PTm n) :=
  eqb (initial p N (product p N one G (matrix p N t)) i)
    (initial p N (product p N one (matrix p N t) S) i)

ipra_subst intertwines [subst_initial,subst_product,subst_matrix]

theorem intertwines_truncated (G : PTm n) (hf : Γ ⊢[PRAAx] field p N)
    (hi : Γ ⊢[PRAAx] le i N) (hb : Γ ⊢[PRAAx] lt B (volume p N one))
    (hs : Γ ⊢[PRAAx] stable p N S i) :
    Γ ⊢[PRAAx] intertwines p N G S i (initial p N B i) ≐
      eqb (initial p N (product p N one G B) i) (initial p N (product p N one B S) i) :=
  Common.congrEqb (initial_mul_left _ hf.andE₁ hi (initial_truncated _ hf.andE₁ hi))
    (initial_stable_product hf hi hb hs)

theorem initial_cancel_left (hf : Γ ⊢[PRAAx] field p N) (hi : Γ ⊢[PRAAx] le i N)
    (hb : Γ ⊢[PRAAx] belongs p N one B)
    (h : Γ ⊢[PRAAx] initial p N (product p N one B A) i ≐ initial p N (product p N one B S) i) :
    Γ ⊢[PRAAx] initial p N A i ≐ initial p N S i := by
  refine initial_ext hf.andE₁ hi ?_
  ipra_enter [hj] with [hf,hi,hb,h] using [subst_field,subst_belongs,subst_initial,subst_product,subst_column]
  ipra_scope j sh Δ shifting [p,N,A,B,S]
  have hm := lt_of_lt_of_le hj hi
  have a := agree_at hf.andE₁ hi h hj
  have e := (product_column _ _ _ B' A' _ _ hf.andE₁ (le_refl one) hm).eqSymm.eqTrans
    (a.eqTrans (product_column _ _ _ B' S' _ _ hf.andE₁ (le_refl one) hm))
  exact (inverse_on_image hf hb (le_refl one) (column_lt p' N' A' zero j hf.andE₁)).eqSymm.eqTrans
    ((image_congr p' N' (reciprocal p' N' one B') zero e).eqTrans
      (inverse_on_image hf hb (le_refl one) (column_lt p' N' S' zero j hf.andE₁)))

theorem basis_change (hf : Γ ⊢[PRAAx] field p N)
    (hg : Γ ⊢[PRAAx] belongs p N one G) (hb : Γ ⊢[PRAAx] belongs p N one B) :
    Γ ⊢[PRAAx] product p N one B (transform p N one B G) ≐ product p N one G B :=
  (product_congr p N one (.eqRefl B) (product_assoc p N one (reciprocal p N one B) G B
      hf.andE₁ hf.andE₂.andE₁)).eqTrans
    (back_to_base _ _ _ _ _ hf hb (product_belongs _ _ _ _ _ hf hg hb))

theorem intertwines_basis (hf : Γ ⊢[PRAAx] field p N) (hi : Γ ⊢[PRAAx] le i N)
    (hb : Γ ⊢[PRAAx] lt b (survivors p N one)) (hg : Γ ⊢[PRAAx] belongs p N one G)
    (hs : Γ ⊢[PRAAx] stable p N S i) :
    Γ ⊢[PRAAx] intertwines p N G S i (basisPrefix p N i b) ≐
      eqb (initial p N (transform p N one (basis p N b) G) i) (initial p N S i) := by
  have h := basis_belongs hf hb
  have e := initial_congr p N i (basis_change hf hg h)
  ipra_rw [basis_prefix i hf hb] using [subst_intertwines]
  refine (intertwines_truncated G hf hi h.andE₁ hs).eqTrans (Permutation.eqb_swap ?_ ?_)
  · exact .impI (.impI (Prf.hyp1.impE (e.wk.wk.eqSymm.eqTrans
      (initial_mul_left (basis p N b) hf.andE₁.wk.wk hi.wk.wk .hyp0))))
  exact .impI (initial_cancel_left hf.wk hi.wk h.wk (e.wk.eqTrans .hyp0))

#print axioms initial_cancel_left
#print axioms intertwines_basis

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames
