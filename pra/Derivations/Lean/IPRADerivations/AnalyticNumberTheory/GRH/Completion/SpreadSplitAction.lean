import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadClassAction
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSplitPermutations

/-! Conjugating first by g and then by j gives conjugation by jg.
Right translation therefore supplies the permutation required
in the class-mean calculation. -/

set_option autoImplicit false
set_option maxHeartbeats 480000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit

open_ipra exports
open SpreadSingular
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum
  (contract subst_contract boundedRange inverseLaw subst_boundedRange subst_inverseLaw)
open SpreadClassMass (move subst_move key subst_key compose subst_compose translates subst_translates
  action invariant_of_action)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem reciprocal_congr (p N s : PTm n) {a b : PTm n} (e : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] reciprocal p N s a ≐ reciprocal p N s b := by
  ipra_rw [e] using [subst_reciprocal]

theorem compose_at (p N s g i y j : PTm n) (f : Γ ⊢[PRAAx] field p N)
    (hg : Γ ⊢[PRAAx] lt g (survivors p N s)) (hi : Γ ⊢[PRAAx] lt i (survivors p N s))
    (hj : Γ ⊢[PRAAx] lt j (survivors p N s)) :
    let x := parameters p N s
    Γ ⊢[PRAAx] move conjugate j (move conjugate g i x y) x y ≐
      move conjugate (inst2 translate j (key g i x y)) i x y := by
  intro x
  have a := word_belongs _ _ _ _ f hg
  have b := word_belongs _ _ _ _ f hj
  have e := translate_read p N s g i y j f hg hj
  have v := (reciprocal_congr _ _ _ e).eqTrans (reciprocal_product _ _ _ _ _ f b a)
  have inner := run _ _ _ _ _ _ _ i (conjugate_program (Γ := Γ) p N s g y)
  refine (congrInst2 conjugate inner (.eqRefl _)).eqTrans ?_
  refine (run _ _ _ _ _ _ _ _ (conjugate_program p N s j y)).eqTrans ?_
  refine (transport_combine _ _ _ _ _ _ _ _ f a (inverse_belongs _ _ _ _ f a) hi).eqTrans ?_
  refine Prf.eqSymm ((run _ _ _ _ _ _ _ _ (conjugate_program p N s _ y)).eqTrans ?_)
  exact rank_congr _ _ _ (change_congr _ _ _ e v (.eqRefl _))

theorem translates_at (p N s g y : PTm n) (f : Γ ⊢[PRAAx] field p N)
    (hg : Γ ⊢[PRAAx] lt g (survivors p N s)) :
    let G := survivors p N s
    Γ ⊢[PRAAx] translates conjugate translate reverseTranslate G g G (parameters p N s) y := by
  intro G
  unfold G translates
  ipra_enter [hi] with [f,hg] using
    [subst_field,subst_survivors,subst_parameters,subst_contract,subst_key,subst_compose]
  refine .andI (translation_perm _ _ _ _ _ _ f hg) ?_
  unfold compose
  ipra_enter [hj] with [f,hg,hi] using
    [subst_field,subst_survivors,subst_parameters,subst_key,subst_move]
  exact compose_at _ _ _ _ _ _ _ f hg hi hj

theorem conjugation_action (p N s y : PTm n) (f : Γ ⊢[PRAAx] field p N) :
    let G := survivors p N s
    Γ ⊢[PRAAx] action conjugate reverseConjugate translate reverseTranslate G G (parameters p N s) y := by
  intro G
  unfold G action
  ipra_enter [hg] with [f] using
    [subst_field,subst_survivors,subst_parameters,subst_contract,subst_translates]
  exact .andI (conjugation_perm _ _ _ _ _ f hg) (translates_at _ _ _ _ _ f hg)

theorem invariant_mean (Y : PTm 2) (p N s y : PTm n) (f : Γ ⊢[PRAAx] field p N) :
    let G := survivors p N s
    Γ ⊢[PRAAx] SpreadClassMass.invariant Y conjugate reverseConjugate G G (parameters p N s) y :=
  invariant_of_action _ _ _ _ _ _ _ _ _ (conjugation_action _ _ _ _ f)

#print axioms compose_at
#print axioms conjugation_action
#print axioms invariant_mean

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
