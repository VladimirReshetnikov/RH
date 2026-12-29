import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedLinePowers

/-! # Nonempty words of line operators

The factors can vary along a path. Read indices from 0 through k,
multiplying each new factor on the left. A final right translation
can act arbitrarily on the distinguished line. -/

set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p m t V F B D W x y i k a : PTm n} {A U : PTm 2}

private def wordStep (A : PTm 2) : PTm 3 :=
  let p := fstT (fstT (var 2))
  let m := sndT (fstT (var 2))
  mul p m m m (inst2 A (succ (var 0)) (sndT (var 2))) (var 1)

def matrixWord (A : PTm 2) (p m x k : PTm n) :=
  ap2 (rec2 (inst2 A zero (sndT (var 0))) (wordStep A)) k (pairT (pairT p m) x)

ipra_subst matrixWord

theorem matrixWord_zero (A : PTm 2) (p m x : PTm n) :
    Γ ⊢[PRAAx] matrixWord A p m x zero ≐ inst2 A zero x := by
  ipra_eval! [matrixWord,subst_inst2]

theorem matrixWord_succ (A : PTm 2) (p m x i : PTm n) :
    Γ ⊢[PRAAx] matrixWord A p m x (succ i) ≐
      mul p m m m (inst2 A (succ i) x) (matrixWord A p m x i) := by
  ipra_eval! [matrixWord,wordStep,subst_mul,subst_inst2]

def lineSteps (A U : PTm 2) (p m t V F x y k : PTm n) :=
  Fm.all (le (var 0) (Syn.shift k) ⟶
    lineFlag (Syn.shift p) (Syn.shift m) (Syn.shift t) (Syn.shift V) (Syn.shift F)
      (inst2 A (var 0) (Syn.shift x)) zero (inst2 U (var 0) (Syn.shift y)))

ipra_subst lineSteps [Syn.shift_subst,Syn.subst_shift,subst_lineFlag,subst_inst2]

theorem lineSteps_at (steps : Γ ⊢[PRAAx] lineSteps A U p m t V F x y k)
    (hi : Γ ⊢[PRAAx] le i k) :
    Γ ⊢[PRAAx] lineFlag p m t V F (inst2 A i x) zero (inst2 U i y) := by
  ipra_elim steps at i with [hi] using [lineSteps,subst_lineFlag,subst_inst2]

theorem lineFlag_word (hp : Γ ⊢[PRAAx] le two p)
    (steps : Γ ⊢[PRAAx] lineSteps A U p m t V F x y k) :
    Γ ⊢[PRAAx] lineFlag p m t V F (matrixWord A p m x k) zero (matrixWord U p t y k) := by
  ipra_induct_upto k using [subst_lineFlag,subst_matrixWord]
  · ipra_rw* [matrixWord_zero] using [subst_lineFlag]
    exact lineSteps_at steps (zero_le _)
  ipra_step [ih,hi] with [hp,steps] using [subst_lineFlag,subst_lineSteps,subst_matrixWord]
  ipra_rw* [matrixWord_succ] using [subst_lineFlag]
  exact lineFlag_zero_left hp (lineSteps_at steps hi) ih

theorem translated_word_shift_power_ne_zero (j : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hv : Γ ⊢[PRAAx] lt V (size p m one)) (v : Γ ⊢[PRAAx] neg (V ≐ zero))
    (hf : Γ ⊢[PRAAx] lt F (size p t m)) (f : Γ ⊢[PRAAx] neg (F ≐ zero))
    (steps : Γ ⊢[PRAAx] lineSteps A U p m t V F x y k)
    (b : Γ ⊢[PRAAx] lineFlag p m t V F B D W) (ha : Γ ⊢[PRAAx] lt a p) :
    let C := mul p m m m (matrixWord A p m x k) B
    Γ ⊢[PRAAx] neg (matrixPower p m (add p m m C (scalarMatrix p m a)) j ≐ zero) :=
  lineFlag_shift_power_ne_zero j hp hv v hf f
    (lineFlag_zero_left hp.andE₁ (lineFlag_word hp.andE₁ steps) b)
    (mul_lt _ _ _ _ _ (le_trans Common.one_le_two hp.andE₁)) ha

#print axioms matrixWord_zero
#print axioms matrixWord_succ
#print axioms lineSteps_at
#print axioms lineFlag_word
#print axioms translated_word_shift_power_ne_zero

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
