import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitContract

/-! Use the parameter layout of the class action. The conjugation
program reads the group parameters from x, leaving y available
for the character. Right translation ignores the extra row index. -/

set_option autoImplicit false
set_option maxHeartbeats 440000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit

open_ipra exports
open SpreadSingular
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum
  (contract subst_contract boundedRange inverseLaw subst_boundedRange subst_inverseLaw)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def parameters (p N s : PTm n) := pairT (pairT p N) s

ipra_subst parameters

private def program (x : PTm 2) (f : PTm 2 → PTm 2 → PTm 2 → PTm 2 → PTm 2 → PTm 2) :=
  let p := fstT (fstT x)
  let N := sndT (fstT x)
  let s := sndT x
  let a := groupWord p N s (fstT (var 1))
  f p N s a (reciprocal p N s a)

def conjugate : PTm 2 :=
  program (fstT (sndT (var 1))) fun p N s a b => transportIndex p N s a b (var 0)

def reverseConjugate : PTm 2 :=
  program (fstT (sndT (var 1))) fun p N s a b => transportIndex p N s b a (var 0)

def translate : PTm 2 :=
  program (fstT (sndT (sndT (var 1)))) fun p N s a _ =>
    transportIndex p N s (identity p N s) a (var 0)

def reverseTranslate : PTm 2 :=
  program (fstT (sndT (sndT (var 1)))) fun p N s _ b =>
    transportIndex p N s (identity p N s) b (var 0)

theorem conjugate_program (p N s g y : PTm n) :
    let a := groupWord p N s g
    Γ ⊢[PRAAx] realizes conjugate p N s a (reciprocal p N s a) (pairT g (pairT (parameters p N s) y)) := by
  intro a
  unfold a realizes parameters
  ipra_enter [] using [subst_transportIndex,subst_reciprocal,subst_groupWord]
  ipra_eval [conjugate,program,subst_transportIndex,subst_groupWord,subst_reciprocal]

theorem reverse_program (p N s g y : PTm n) :
    let a := groupWord p N s g
    Γ ⊢[PRAAx] realizes reverseConjugate p N s (reciprocal p N s a) a (pairT g (pairT (parameters p N s) y)) := by
  intro a
  unfold a realizes parameters
  ipra_enter [] using [subst_transportIndex,subst_reciprocal,subst_groupWord]
  ipra_eval [reverseConjugate,program,subst_transportIndex,subst_groupWord,subst_reciprocal]

theorem translate_program (p N s g i y : PTm n) :
    Γ ⊢[PRAAx] realizes translate p N s (identity p N s) (groupWord p N s g)
      (SpreadClassMass.key g i (parameters p N s) y) := by
  unfold realizes SpreadClassMass.key parameters
  ipra_enter [] using [subst_transportIndex,subst_identity,subst_groupWord]
  ipra_eval [translate,program,subst_transportIndex,subst_groupWord,subst_identity]

theorem undo_program (p N s g i y : PTm n) :
    Γ ⊢[PRAAx] realizes reverseTranslate p N s (identity p N s) (reciprocal p N s (groupWord p N s g))
      (SpreadClassMass.key g i (parameters p N s) y) := by
  unfold realizes SpreadClassMass.key parameters
  ipra_enter [] using [subst_transportIndex,subst_identity,subst_groupWord,subst_reciprocal]
  ipra_eval [reverseTranslate,program,subst_transportIndex,subst_groupWord,subst_identity,subst_reciprocal]

#print axioms conjugate_program
#print axioms reverse_program
#print axioms translate_program
#print axioms undo_program

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
