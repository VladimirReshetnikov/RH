import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitWordMotion

/-! Place the digits of one support word into a tuple of matrices.
A single address program selects a digit for each place, row
and column. Addresses beyond the word length read as zero. -/

set_option autoImplicit false
set_option maxHeartbeats 225000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit

open_ipra exports
open SpreadSingular
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum
  (contract subst_contract boundedRange inverseLaw subst_boundedRange subst_inverseLaw)
open SpreadKrylov hiding digit
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def pickDigit (D : PTm 3) : PTm 2 :=
  let t := sndT (var 1)
  let a := fstT (sndT t)
  let d := inst3 D (var 0) (fstT (var 1)) (pairT (sndT (sndT t)) (sndT a))
  digit (fstT (fstT t)) (fstT a) d

def pickColumn (D : PTm 3) : PTm 2 :=
  word (pickDigit D) (fstT (fstT (var 1))) (sndT (fstT (var 1))) (pairT (var 0) (var 1))

def layout (D : PTm 3) (p N s u z : PTm n) := build (pickColumn D) p N s (pairT u z)

ipra_subst layout

theorem pick_digit (D : PTm 3) (p N u z l i j : PTm n) :
    Γ ⊢[PRAAx] inst2 (pickDigit D) i (pairT j (args p N (pairT u z) l)) ≐
      digit p u (inst3 D i j (pairT l z)) := by
  change Γ ⊢[PRAAx] Syn.subst ![i,pairT j (args p N (pairT u z) l)] (pickDigit D) ≐ _
  simp only [pickDigit,subst_digit,subst_inst3,subst_fstT,subst_sndT,subst_pairT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_pair_simp using [args,subst_digit,subst_inst3]

theorem pick_column (D : PTm 3) (p N u z l j : PTm n) :
    Γ ⊢[PRAAx] inst2 (pickColumn D) j (args p N (pairT u z) l) ≐
      word (pickDigit D) p N (pairT j (args p N (pairT u z) l)) := by
  unfold args
  ipra_eval [pickColumn,subst_word]

theorem layout_lt (D : PTm 3) (p N s u z : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hn : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] lt (layout D p N s u z) (volume p N s) :=
  build_lt _ _ _ _ _ hp hn

theorem layout_cell (D : PTm 3) (p N s u z l i j : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hl : Γ ⊢[PRAAx] lt l s) (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] cell p N (layout D p N s u z) l i j ≐ digit p u (inst3 D i j (pairT l z)) := by
  refine (build_cell _ _ _ _ _ _ _ _ hp hl hi hj).eqTrans ?_
  ipra_rw [pick_column] using [subst_digit,subst_word]
  refine (read_word _ _ _ _ _ hp hi).eqTrans ?_
  refine (congrAp2 remF (pick_digit _ _ _ _ _ _ _ _) (.eqRefl _)).eqTrans ?_
  exact Euler.rem_small hp (Euler.rem_lt hp _)

#print axioms layout_lt
#print axioms layout_cell

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
