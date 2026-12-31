import IPRADerivations.Analysis.LinearAlgebra.Gram.QuadraticGramBox
import IPRADerivations.Analysis.LinearAlgebra.Gram.QuadraticRowAgreement

/-! # Agreement of the two arrays recovers the original image blocks

The conclusion compares rational vectors. It is independent of the
codes used for their signed integral coordinates. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 42000

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy

open_ipra
open LeanProofs.IPRA.QBody (agrees subst_agrees agreesRow subst_agreesRow
  row_vector_agrees agrees_row_of_vector)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)}

def equalBlocksAt (Y V : PTm 2) (H U h x i j k : PTm n) :=
  matEq (referenceBlock Y H U h x i k) (referenceBlock Y H U h x j k) h one ⋏
  matEq (shiftedBlock Y V H U h x i k) (shiftedBlock Y V H U h x j k) h one

ipra_subst equalBlocksAt [subst_matEq,subst_referenceBlock,subst_shiftedBlock]

def equalBlocks (Y V : PTm 2) (H U h x i j : PTm n) :=
  let s := fun t : PTm n => Syn.shift t
  Fm.all (lt (var 0) (s U*s U) ⟶ equalBlocksAt Y V (s H) (s U) (s h) (s x) (s i) (s j) (var 0))

ipra_subst equalBlocks [subst_equalBlocksAt]


theorem gram_agreement_iff (Y V : PTm 2) (H U f E x i j : PTm n)
    (hf : Γ ⊢[PRAAx] le one f)
    (l : Γ ⊢[PRAAx] shortFrame Y V H U (two*f) E x i)
    (r : Γ ⊢[PRAAx] shortFrame Y V H U (two*f) E x j) :
    let u := frameArgs H U (two*f) x
    Γ ⊢[PRAAx] Fm.iff
      (agrees (gramArray Y) (gramArray Y) (U*U) f (pairT i u) (pairT j u) ⋏
       agrees (translatedArray Y V) (translatedArray Y V) (U*U) f (pairT i u) (pairT j u))
      (equalBlocks Y V H U (two*f) x i j) := by
  dsimp only
  refine .iffI ?_ ?_
  · unfold equalBlocks
    ipra_enter [h,hk] with [hf,l,r] using [subst_agrees,subst_pairT,subst_frameArgs,
      subst_shortFrame,subst_equalBlocksAt]
    have a := gram_arrays_at Y V _ _ _ _ _ _ _ l hf hk
    have b := gram_arrays_at Y V _ _ _ _ _ _ _ r hf hk
    have g := row_vector_agrees _ _ _ _ _ _ _ h.andE₁ hk
    have v := row_vector_agrees _ _ _ _ _ _ _ h.andE₂ hk
    exact .andI (matEq_trans (matEq_symm a.andE₁) (matEq_trans g b.andE₁))
      (matEq_trans (matEq_symm a.andE₂) (matEq_trans v b.andE₂))
  ipra_enter [h] with [hf,l,r]
  have rows := h.allImpOpen
  simp only [List.map_cons,Fm.shift,Syn.shift,subst_equalBlocks,PTm.subst_mul,
    two,one,PTm.subst_succ,PTm.subst_zero] at rows
  unfold agrees
  refine .andI ?_ ?_
  all_goals
    ipra_enter [hk] with [hf,l,r] using [subst_pairT,subst_frameArgs,subst_shortFrame,subst_agreesRow]
    have a := gram_arrays_at Y V _ _ _ _ _ _ _ l hf hk
    have b := gram_arrays_at Y V _ _ _ _ _ _ _ r hf hk
  · exact agrees_row_of_vector _ _ _ _ _ _
      (matEq_trans a.andE₁ (matEq_trans rows.andE₁ (matEq_symm b.andE₁)))
  · exact agrees_row_of_vector _ _ _ _ _ _
      (matEq_trans a.andE₂ (matEq_trans rows.andE₂ (matEq_symm b.andE₂)))

#print axioms gram_agreement_iff

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy
