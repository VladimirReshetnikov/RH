import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitCoordinateAction

/-! Iterate a matrix on a packed vector by primitive recursion.
A can read rows or columns. In either case the coordinates of
one step are dot products reduced modulo the prime. -/

set_option autoImplicit false
set_option maxHeartbeats 460000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit

open_ipra exports
open SpreadSingular
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum
  (contract subst_contract boundedRange inverseLaw subst_boundedRange subst_inverseLaw)
open SpreadDualVolume (dimension support subst_dimension subst_support)
open SpreadKrylov (word rows subst_word placeKey firstWord subst_placeKey sameMatrix subst_sameMatrix
  equalMod subst_equalMod word_congr separatesAt subst_distinctPair)
open SpreadKrylov (dot subst_dot mixed_at row_at col_at fixedLast subst_fixedLast subst_args)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (subst_digit)
open SpreadKrylov (args read_word columns reverseRows starts lastDual subst_starts subst_lastDual
  subst_columns subst_reverseRows subst_firstWord)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace ChainList

def stepBody (A : PTm 2) : PTm 2 :=
  let z := sndT (var 1)
  dot A vectorDigit (sndT (fstT z)) (pairT (var 0) z) (pairT (fstT (fstT z)) (fstT (var 1)))

def advance (A : PTm 2) (u z : PTm n) :=
  word (stepBody A) (fstT (fstT z)) (sndT (fstT z)) (pairT u z)

def walk (A : PTm 2) (B : PTm 1) (t z : PTm n) :=
  ap2 (rec2 B (advance A (var 1) (var 2))) t z

ipra_subst advance
ipra_subst walk

theorem walk_zero (A : PTm 2) (B : PTm 1) (z : PTm n) :
    Γ ⊢[PRAAx] walk A B zero z ≐ inst1 B z :=
  rec2_zero _ _ _

theorem walk_succ (A : PTm 2) (B : PTm 1) (t z : PTm n) :
    Γ ⊢[PRAAx] walk A B (succ t) z ≐ advance A (walk A B t z) z := by
  refine (rec2_succ _ _ _ _).eqTrans ?_
  simp only [subst_advance,Syn.subst_var,Matrix.cons_val_one,Matrix.cons_val_two]
  exact .eqRefl _

theorem step_at (A : PTm 2) (p N L x u i : PTm n) :
    let z := args p N L x
    Γ ⊢[PRAAx] inst2 (stepBody A) i (pairT u z) ≐
      dot A vectorDigit N (pairT i z) (pairT p u) := by
  unfold args
  ipra_eval [stepBody,subst_dot]

theorem advance_at (A : PTm 2) (p N L x u i : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hi : Γ ⊢[PRAAx] lt i N) :
    let z := args p N L x
    Γ ⊢[PRAAx] digit p (advance A u z) i ≐
      rem (dot A vectorDigit N (pairT i z) (pairT p u)) p := by
  intro z
  have e : Γ ⊢[PRAAx] advance A u z ≐ word (stepBody A) p N (pairT u z) := by
    unfold advance z args
    ipra_pair_simp using [subst_word]
  ipra_rw [e] using [subst_digit]
  exact (read_word _ _ _ _ _ hp hi).eqTrans (congrAp2 remF (step_at _ _ _ _ _ _ _) (.eqRefl _))

#print axioms walk_succ
#print axioms advance_at

end ChainList

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
