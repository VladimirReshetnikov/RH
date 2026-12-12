import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitImageSearch

/-! Rank the distinct projections and choose a retained global
representative for every rank. Equal projected words in the
list necessarily have the same index. -/

set_option autoImplicit false
set_option maxHeartbeats 290000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit

open_ipra exports
open SpreadSingular
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum
  (contract subst_contract boundedRange inverseLaw subst_boundedRange subst_inverseLaw)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open LeanProofs.IPRA.Foundations.BoundedReflection (exB allB wit ex_intro sgB)
open LeanProofs.IPRA.Foundations.FilteredEnumeration (sel sel_spec sel_rank rank_lt_size)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace LocalImages

def sizes (K : PTm 2) : PTm 2 :=
  size (imageBit K) (width (var 1)) (pairT (var 0) (var 1))

def locate (K : PTm 2) (z l g : PTm n) :=
  size (imageBit K) (projection z l g) (pairT l z)

def matrix (K : PTm 2) (z l i : PTm n) :=
  sel (imageBit K) i (width z) (pairT l z)

def representative (K : PTm 2) (z l i : PTm n) :=
  wit (matchAt K) (groupSize z) (pairT (matrix K z l i) (pairT l z))

ipra_subst locate
ipra_subst matrix [sel,wit]
ipra_subst representative [wit]

theorem sizes_at (K : PTm 2) (z l : PTm n) :
    inst2 (sizes K) l z = size (imageBit K) (width z) (pairT l z) := by
  simp only [inst2,sizes,subst_size,subst_width,subst_pairT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]

theorem covers (K : PTm 2) (z l g : PTm n)
    (pos : Γ ⊢[PRAAx] le one (width z)) (h : Γ ⊢[PRAAx] live K z g) :
    Γ ⊢[PRAAx] lt (locate K z l g) (inst2 (sizes K) l z) ⋏
      matrix K z l (locate K z l g) ≐ projection z l g := by
  rw [sizes_at]
  have fit : Γ ⊢[PRAAx] lt (projection z l g) (width z) :=
    (div_mod_at (Common.pos_of_one_le pos)).andE₂
  have bit := occurs K z l g h
  exact .andI (rank_lt_size _ fit bit) (sel_rank _ fit bit)

theorem selected_image (K : PTm 2) (z l i : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (inst2 (sizes K) l z)) :
    let g := representative K z l i
    Γ ⊢[PRAAx] live K z g ⋏ projection z l g ≐ matrix K z l i ⋏ locate K z l g ≐ i := by
  intro g
  rw [sizes_at] at hi
  have choice := sel_spec (imageBit K) hi
  have kept := choice.andE₂.andE₁
  ipra_rw [image_at] at kept using [exB,allB,neg]
  ipra_obtain ⟨small,hit⟩ := found (matchAt K) kept
  have nz : Γ ⊢[PRAAx] neg (eqb (projection z l g) (matrix K z l i) * inst2 K g z ≐ zero) :=
    .impI (hit.wk.impE ((match_at _ _ _ _ _).eqTrans .hyp0))
  have pass : Γ ⊢[PRAAx] neg (inst2 K g z ≐ zero) :=
    .impI (nz.wk.impE (mul_eq_zero_of_right .hyp0))
  have e : Γ ⊢[PRAAx] projection z l g ≐ matrix K z l i :=
    eq_of_eqb_ne (.impI (nz.wk.impE ((congrMul .hyp0 (.eqRefl _)).eqTrans (zero_mul _))))
  exact .andI (.andI small pass) (.andI e
    ((congrAp2 (sumF (sgB (imageBit K))) e (.eqRefl _)).eqTrans choice.andE₂.andE₂))

#print axioms covers
#print axioms selected_image

end LocalImages

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
