import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnIntertwining

/-! # The unique row selected by a full basis

For a basis B and source matrix S, the equation G B = B S singles
out the rank of B S B⁻¹ in the group enumeration starting at identity. -/

set_option autoImplicit false
set_option maxHeartbeats 670000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open SpreadSingular hiding initial subst_initial
open SpreadSplit.ChainList (transform)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N G S B a b : PTm n}

def conjugated (p N B S : PTm n) := twoSided p N one B (reciprocal p N one B) S

def conjugateRank (p N B S : PTm n) := groupRank p N one (conjugated p N B S)

ipra_subst conjugated [subst_twoSided,subst_reciprocal]
ipra_subst conjugateRank [subst_groupRank,subst_conjugated]

theorem conjugate_rank_spec (hf : Γ ⊢[PRAAx] field p N)
    (hb : Γ ⊢[PRAAx] belongs p N one B) (hs : Γ ⊢[PRAAx] belongs p N one S) :
    Γ ⊢[PRAAx] lt (conjugateRank p N B S) (survivors p N one) ⋏
      groupWord p N one (conjugateRank p N B S) ≐ conjugated p N B S :=
  word_rank _ _ _ _ hf (change_belongs _ _ _ _ _ _ hf hb (inverse_belongs _ _ _ _ hf hb) hs)

theorem conjugate_transform (hf : Γ ⊢[PRAAx] field p N)
    (hb : Γ ⊢[PRAAx] belongs p N one B) (hg : Γ ⊢[PRAAx] belongs p N one G) :
    Γ ⊢[PRAAx] conjugated p N B (transform p N one B G) ≐ G := by
  have h := right_inverse _ _ _ _ hf.andE₁ hf.andE₂.andE₁ hb.andE₂
  exact cancel_pair _ _ _ _ _ _ _ _ hf hg h h

theorem transform_conjugate (hf : Γ ⊢[PRAAx] field p N)
    (hb : Γ ⊢[PRAAx] belongs p N one B) (hs : Γ ⊢[PRAAx] belongs p N one S) :
    Γ ⊢[PRAAx] transform p N one B (conjugated p N B S) ≐ S := by
  have h := left_inverse _ _ _ _ hf.andE₁ hf.andE₂.andE₁ hb.andE₁ hb.andE₂
  exact cancel_pair _ _ _ _ _ _ _ _ hf hs h h

private theorem solution (hf : Γ ⊢[PRAAx] field p N)
    (hb : Γ ⊢[PRAAx] belongs p N one B) (hs : Γ ⊢[PRAAx] belongs p N one S)
    (e : Γ ⊢[PRAAx] conjugateRank p N B S ≐ a) :
    Γ ⊢[PRAAx] initial p N (transform p N one B (groupWord p N one a)) N ≐ initial p N S N := by
  have w : Γ ⊢[PRAAx] groupWord p N one a ≐ conjugated p N B S := by
    ipra_rw [e.eqSymm] using [subst_groupWord]
    exact (conjugate_rank_spec hf hb hs).andE₂
  exact initial_congr _ _ _ ((change_congr _ _ _ (.eqRefl _) (.eqRefl _) w).eqTrans
    (transform_conjugate hf hb hs))

private theorem unique (hf : Γ ⊢[PRAAx] field p N)
    (hb : Γ ⊢[PRAAx] belongs p N one B) (hs : Γ ⊢[PRAAx] belongs p N one S)
    (ha : Γ ⊢[PRAAx] lt a (survivors p N one))
    (e : Γ ⊢[PRAAx] initial p N (transform p N one B (groupWord p N one a)) N ≐ initial p N S N) :
    Γ ⊢[PRAAx] conjugateRank p N B S ≐ a := by
  have hg := word_belongs _ _ _ _ hf ha
  have ht := change_belongs _ _ _ _ _ _ hf (inverse_belongs _ _ _ _ hf hb) hb hg
  have h := initial_full hf ht.andE₁ hs.andE₁ e
  exact (rank_congr _ _ _ ((change_congr _ _ _ (.eqRefl _) (.eqRefl _) h.eqSymm).eqTrans
    (conjugate_transform hf hb hg))).eqTrans (rank_word _ _ _ _ hf ha)

theorem intertwines_full (hf : Γ ⊢[PRAAx] field p N)
    (hb : Γ ⊢[PRAAx] lt b (survivors p N one)) (hs : Γ ⊢[PRAAx] belongs p N one S)
    (ha : Γ ⊢[PRAAx] lt a (survivors p N one)) :
    Γ ⊢[PRAAx] intertwines p N (groupWord p N one a) S N (basisPrefix p N N b) ≐
      eqb (conjugateRank p N (basis p N b) S) a := by
  have h := basis_belongs hf hb
  refine (intertwines_basis hf (le_refl _) hb (word_belongs _ _ _ _ hf ha)
    (stable_full _ _ hf.andE₁)).eqTrans (Permutation.eqb_swap ?_ ?_)
  · exact .impI (.impI (Prf.hyp1.impE (solution hf.wk.wk h.wk.wk hs.wk.wk .hyp0)))
  exact .impI (unique hf.wk h.wk hs.wk ha.wk .hyp0)

#print axioms conjugate_rank_spec
#print axioms intertwines_full

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames
