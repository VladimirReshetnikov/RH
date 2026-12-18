import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedTranslations
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedCorrection

/-! # Counting lifts in the upper-right block

At stage j the candidate list has B Q^j entries. Each entry names
three rectangular matrices, giving the equation A + X V = C.
The second program computes the required correction for this same
list entry. -/

set_option autoImplicit false
set_option maxHeartbeats 620000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)}

def result (solve : Bool) (p m d t X A V C : PTm n) :=
  if solve then correction p m t d X V A C else eqb (add p m d A (mul p m t d X V)) C

theorem subst_result {k : ℕ} (σ : Fin n → PTm k) (solve : Bool) (p m d t X A V C : PTm n) :
    Syn.subst σ (result solve p m d t X A V C) =
      result solve (Syn.subst σ p) (Syn.subst σ m) (Syn.subst σ d) (Syn.subst σ t)
        (Syn.subst σ X) (Syn.subst σ A) (Syn.subst σ V) (Syn.subst σ C) := by
  cases solve <;> simp only [result,Bool.false_eq_true,if_false,if_true,
    subst_correction,subst_eqb,subst_add,subst_mul]

def trial (solve : Bool) (A V C : PTm 2) : PTm 2 :=
  let a := fstT (var 1)
  let X := fstT (sndT (var 1))
  let y := sndT (sndT (var 1))
  result solve (fstT (fstT a)) (sndT (fstT a)) (fstT (sndT a)) (sndT (sndT a)) X
    (inst2 A (var 0) y) (inst2 V (var 0) y) (inst2 C (var 0) y)

def liftData (p m d t Q y : PTm n) := dims p m d t (pairT Q y)

def lifts (A V C : PTm 2) : PTm 2 :=
  let j := fstT (var 1)
  let a := fstT (sndT (var 1))
  let Q := fstT (sndT (sndT (var 1)))
  let y := sndT (sndT (sndT (var 1)))
  let B := size (fstT (fstT a)) (sndT (fstT a)) (fstT (sndT a))
  ap2 (sumF (trial false A V C)) (B * pw Q j) (pairT a (pairT (var 0) (pairT j y)))

ipra_subst liftData [subst_dims]

theorem trial_at (solve : Bool) (A V C : PTm 2) (p m d t X i y : PTm n) :
    Γ ⊢[PRAAx] inst2 (trial solve A V C) i (dims p m d t (pairT X y)) ≐
      result solve p m d t X (inst2 A i y) (inst2 V i y) (inst2 C i y) := by
  unfold dims
  change Γ ⊢[PRAAx] Syn.subst ![i,pairT (pairT (pairT p m) (pairT d t)) (pairT X y)]
    (trial solve A V C) ≐ _
  simp only [trial,subst_result,subst_inst2,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_rw [fst_pair,snd_pair,fst_pair,snd_pair,fst_pair,snd_pair,fst_pair,snd_pair,fst_pair,snd_pair]
    using [subst_result,subst_inst2]

theorem lifts_at (A V C : PTm 2) (p m d t Q j X y : PTm n) :
    Γ ⊢[PRAAx] inst2 (lifts A V C) X (pairT j (liftData p m d t Q y)) ≐
      ap2 (sumF (trial false A V C)) (size p m d * pw Q j)
        (dims p m d t (pairT X (pairT j y))) := by
  unfold liftData dims
  ipra_eval [lifts,subst_size]

#print axioms trial_at
#print axioms lifts_at

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
