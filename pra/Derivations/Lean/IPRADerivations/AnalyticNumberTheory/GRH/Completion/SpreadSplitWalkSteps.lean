import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitWalk

/-! The forward clock starts at zero. The reverse clock starts
at the last chain index. Both use the same primitive recursion
and the same digit readback law. -/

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

def index (back : Bool) (L t : PTm n) := if back then monus L t else t

theorem subst_index {m : ℕ} (σ : Fin n → PTm m) (back : Bool) (L t : PTm n) :
    Syn.subst σ (index back L t) = index back (Syn.subst σ L) (Syn.subst σ t) := by
  cases back <;> simp only [index,PTm.subst_monus,Bool.false_eq_true,ite_true,ite_false]

def path (A : PTm 2) (B : PTm 1) (back : Bool) : PTm 2 :=
  let z := sndT (var 1)
  let t := index back (fstT (sndT z)) (fstT (var 1))
  digit (fstT (fstT z)) (walk A B t z) (var 0)

theorem path_at (A : PTm 2) (B : PTm 1) (back : Bool) (p N L x t i : PTm n) :
    let z := args p N L x
    Γ ⊢[PRAAx] inst2 (path A B back) i (pairT t z) ≐ digit p (walk A B (index back L t) z) i := by
  unfold args
  ipra_eval [path,subst_digit,subst_walk,subst_index]

theorem path_dot (A : PTm 2) (B : PTm 1) (back : Bool) (p N L x t i : PTm n) :
    let z := args p N L x
    Γ ⊢[PRAAx] dot A (path A B back) N (pairT i z) (pairT t z) ≐
      dot A vectorDigit N (pairT i z) (pairT p (walk A B (index back L t) z)) := by
  dsimp only [dot]
  refine sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [_hj] using [subst_args,subst_walk,subst_index]
  ipra_rw [mixed_at,mixed_at,path_at,coordinates_at] using [subst_inst2,subst_digit]

theorem path_step (A : PTm 2) (B : PTm 1) (back : Bool) (p N L x t u i : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hi : Γ ⊢[PRAAx] lt i N)
    (e : Γ ⊢[PRAAx] index back L u ≐ succ (index back L t)) :
    let z := args p N L x
    Γ ⊢[PRAAx] rem (inst2 (path A B back) i (pairT u z)) p ≐
      rem (dot A (path A B back) N (pairT i z) (pairT t z)) p := by
  intro z
  have a := path_at (Γ := Γ) A B back p N L x u i
  ipra_rw [e,walk_succ] at a using [subst_digit,subst_walk]
  have b := (a.eqTrans (advance_at A p N L x _ i hp hi)).eqTrans
    (congrAp2 remF (path_dot A B back p N L x t i).eqSymm (.eqRefl _))
  exact (congrAp2 remF b (.eqRefl _)).eqTrans
    (Division.div_mod_of_lt (Common.pos_of_two_le hp) (Euler.rem_lt hp _)).andE₂

#print axioms path_at
#print axioms path_dot
#print axioms path_step

end ChainList

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
