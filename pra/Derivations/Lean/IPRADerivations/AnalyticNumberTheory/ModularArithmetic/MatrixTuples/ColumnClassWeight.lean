import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnConjugate
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSplitPermutations
import IPRADerivations.Combinatorics.SignedReindex

/-! # Conjugation of signed weights on the one-place group -/

set_option autoImplicit false
set_option maxHeartbeats 680000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open SpreadSingular hiding initial subst_initial
open SpreadSplit (conjugate reverseConjugate parameters subst_parameters run reverse_program
  conjugation_perm word_congr)
open SpreadSplit.ChainList (transform subst_transform)
open LeanProofs.IPRA.Combinatorics.FiniteRetraction (embeds)
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum (range_at inverse_at)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N B S a x : PTm n} {f : ZB}

def conjugationInput (p N B : PTm n) :=
  pairT (groupRank p N one B) (pairT (parameters p N one) zero)

def classAt (f : ZB) (p N x B : PTm n) :=
  Fm.all (lt (var 0) (survivors (Syn.shift p) (Syn.shift N) one) ⟶
    ZT.eq (f.val (transportIndex (Syn.shift p) (Syn.shift N) one
        (reciprocal (Syn.shift p) (Syn.shift N) one (Syn.shift B)) (Syn.shift B) (var 0)) (Syn.shift x))
      (f.val (var 0) (Syn.shift x)))

def classWeight (f : ZB) (p N x : PTm n) :=
  Fm.all (belongs (Syn.shift p) (Syn.shift N) one (var 0) ⟶
    classAt f (Syn.shift p) (Syn.shift N) (Syn.shift x) (var 0))

ipra_subst conjugationInput [subst_groupRank,subst_parameters]
ipra_subst classAt [Syn.shift_subst,Syn.subst_shift,ZT.subst_eq,ZB.subst_val,subst_survivors,
  subst_transportIndex,subst_reciprocal]
ipra_subst classWeight [Syn.shift_subst,Syn.subst_shift,subst_belongs,subst_classAt]

theorem class_at (h : Γ ⊢[PRAAx] classWeight f p N x) (hb : Γ ⊢[PRAAx] belongs p N one B)
    (ha : Γ ⊢[PRAAx] lt a (survivors p N one)) :
    Γ ⊢[PRAAx] ZT.eq (f.val (transportIndex p N one (reciprocal p N one B) B a) x) (f.val a x) := by
  have e : Γ ⊢[PRAAx] classAt f p N x B := by
    unfold classWeight at h
    ipra_elim h at B with [hb] using [subst_belongs,subst_classAt]
  unfold classAt at e
  ipra_elim e at a with [ha] using [ZT.subst_eq,ZB.subst_val,subst_survivors,
    subst_transportIndex,subst_reciprocal]

theorem class_conjugate (hf : Γ ⊢[PRAAx] field p N)
    (hb : Γ ⊢[PRAAx] belongs p N one B) (hs : Γ ⊢[PRAAx] belongs p N one S)
    (h : Γ ⊢[PRAAx] classWeight f p N x) :
    Γ ⊢[PRAAx] ZT.eq (f.val (conjugateRank p N B S) x) (f.val (groupRank p N one S) x) := by
  have c := conjugate_rank_spec hf hb hs
  have e := class_at h hb c.andE₁
  have r : Γ ⊢[PRAAx] transportIndex p N one (reciprocal p N one B) B (conjugateRank p N B S) ≐
      groupRank p N one S :=
    rank_congr _ _ _ ((change_congr _ _ _ (.eqRefl _) (.eqRefl _) c.andE₂).eqTrans
      (transform_conjugate hf hb hs))
  ipra_rw [r] at e using [ZB.subst_val,ZT.subst_eq]
  exact ZT.derive (ZT.toZ_eq e).symm

theorem conjugation_embeds (hf : Γ ⊢[PRAAx] field p N) (hb : Γ ⊢[PRAAx] belongs p N one B) :
    Γ ⊢[PRAAx] embeds reverseConjugate conjugate (survivors p N one) (survivors p N one)
      (conjugationInput p N B) := by
  have e := conjugation_perm p N one _ zero hf (word_rank _ _ _ _ hf hb).andE₁
  unfold embeds
  exact .allI (.impI (.andI (e.andE₂.andE₁.allOpen.wk.impE .hyp0)
    (e.andE₂.andE₂.andE₂.allOpen.wk.impE .hyp0)))

theorem reindex_at (a : PTm n) (hf : Γ ⊢[PRAAx] field p N)
    (hb : Γ ⊢[PRAAx] belongs p N one B) :
    Γ ⊢[PRAAx] inst2 reverseConjugate a (conjugationInput p N B) ≐
      transportIndex p N one (reciprocal p N one B) B a := by
  refine (run _ _ _ _ _ _ _ _ (reverse_program p N one (groupRank p N one B) zero)).eqTrans ?_
  ipra_rw [(word_rank _ _ _ _ hf hb).andE₂] using [subst_transportIndex,subst_reciprocal]

theorem reindex_word (hf : Γ ⊢[PRAAx] field p N) (hb : Γ ⊢[PRAAx] belongs p N one B)
    (ha : Γ ⊢[PRAAx] lt a (survivors p N one)) :
    Γ ⊢[PRAAx] groupWord p N one (inst2 reverseConjugate a (conjugationInput p N B)) ≐
      transform p N one B (groupWord p N one a) :=
  (word_congr _ _ _ (reindex_at _ hf hb)).eqTrans
    (transport_read _ _ _ _ _ _ hf (inverse_belongs _ _ _ _ hf hb) hb ha).andE₂

theorem reindex_weight (hf : Γ ⊢[PRAAx] field p N) (hb : Γ ⊢[PRAAx] belongs p N one B)
    (ha : Γ ⊢[PRAAx] lt a (survivors p N one)) (h : Γ ⊢[PRAAx] classWeight f p N x) :
    Γ ⊢[PRAAx] ZT.eq (f.val (inst2 reverseConjugate a (conjugationInput p N B)) x) (f.val a x) := by
  ipra_rw [reindex_at _ hf hb] using [ZT.subst_eq,ZB.subst_val]
  exact class_at h hb ha

#print axioms class_conjugate
#print axioms conjugation_embeds
#print axioms reindex_word
#print axioms reindex_weight

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames
