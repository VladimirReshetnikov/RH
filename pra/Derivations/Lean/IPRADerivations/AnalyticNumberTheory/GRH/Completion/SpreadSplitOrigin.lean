import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitLevel

/-! The conjugation program fixes index zero. An input table on
tuple words therefore supplies a level matrix at the identity
and a translated matrix at every conjugated index. -/

set_option autoImplicit false
set_option maxHeartbeats 440000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit

open_ipra exports
open SpreadSingular
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum
  (contract subst_contract boundedRange inverseLaw subst_boundedRange subst_inverseLaw)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def onWords (T : PTm 2) : PTm 2 :=
  let x := fstT (var 1)
  let a := groupWord (fstT (fstT x)) (sndT (fstT x)) (sndT x) (var 0)
  inst2 T a (sndT (var 1))

theorem onWords_at (T : PTm 2) (p N s i u : PTm n) :
    Γ ⊢[PRAAx] inst2 (onWords T) i (input p N s u) ≐ inst2 T (groupWord p N s i) u := by
  unfold input parameters
  ipra_eval [onWords,subst_inst2,subst_groupWord]
  refine congrInst2 T ?_ (snd_pair _ _)
  ipra_pair_simp using [subst_groupWord]

theorem at_identity (T : PTm 2) (p N s u : PTm n) (f : Γ ⊢[PRAAx] field p N) :
    Γ ⊢[PRAAx] inst2 (onWords T) zero (input p N s u) ≐ inst2 T (identity p N s) u :=
  (onWords_at _ _ _ _ _ _).eqTrans (congrInst2 _ (first_word _ _ _ f) (.eqRefl _))

theorem fixes_zero (p N s g x d u : PTm n) (f : Γ ⊢[PRAAx] field p N)
    (hg : Γ ⊢[PRAAx] lt g (survivors p N s)) :
    let y := pairT d (input p N s u)
    Γ ⊢[PRAAx] inst2 (forLevel conjugate) zero (pairT g (pairT x y)) ≐ zero := by
  intro y
  have h := word_belongs _ _ _ _ f hg
  have hp := f.andE₁
  have hn := f.andE₂.andE₁
  have e := (product_congr _ _ s (.eqRefl _) (first_word _ _ _ f)).eqTrans
    (right_identity _ _ _ _ hp hn h.andE₁)
  have q := (product_congr _ _ s e (.eqRefl _)).eqTrans (right_inverse _ _ _ _ hp hn h.andE₂)
  refine (level_at _ _ _ _ _ _ _ _ _).eqTrans
    ((run _ _ _ _ _ _ _ _ (conjugate_program _ _ _ _ _)).eqTrans ?_)
  exact (rank_congr _ _ _ (q.eqTrans (first_word _ _ _ f).eqSymm)).eqTrans
    (rank_word _ _ _ zero f (nonempty _ _ _ f))

theorem conjugated (T : PTm 2) (p N s g i x d u : PTm n) (f : Γ ⊢[PRAAx] field p N)
    (hg : Γ ⊢[PRAAx] lt g (survivors p N s)) (hi : Γ ⊢[PRAAx] lt i (survivors p N s)) :
    let a := groupWord p N s g
    let y := pairT d (input p N s u)
    let j := inst2 (forLevel conjugate) i (pairT g (pairT x y))
    Γ ⊢[PRAAx] inst2 (onWords T) j (input p N s u) ≐
      inst2 T (twoSided p N s a (reciprocal p N s a) (groupWord p N s i)) u := by
  intro a y j
  have h := word_belongs _ _ _ _ f hg
  have e := (level_at (Γ := Γ) conjugate p N s g i x d u).eqTrans
    (run _ _ _ _ _ _ _ _ (conjugate_program _ _ _ _ _))
  have q := transport_read _ _ _ _ _ _ f h (inverse_belongs _ _ _ _ f h) hi
  exact (onWords_at _ _ _ _ _ _).eqTrans
    (congrInst2 T ((word_congr _ _ _ e).eqTrans q.andE₂) (.eqRefl _))

#print axioms at_identity
#print axioms fixes_zero
#print axioms conjugated

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
