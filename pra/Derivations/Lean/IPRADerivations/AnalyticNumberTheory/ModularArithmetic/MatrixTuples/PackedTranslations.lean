import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedPerturbation

/-! # The permutation of X induced by X ↦ X + Z R

The program R may read a different matrix at each stage j.
No condition on R is needed for the change of variables. -/

set_option autoImplicit false
set_option maxHeartbeats 490000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports
open LeanProofs.IPRA.Algebra.WordTranslations (translate translate_at translations)
open LeanProofs.IPRA.Combinatorics.PermutationAverage (moves subst_moves)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p : PTm n}

def dims (p m d t w : PTm n) := pairT (pairT (pairT p m) (pairT d t)) w

def inc (R : PTm 2) : PTm 2 :=
  let a := fstT (sndT (var 1))
  let j := fstT (var 1)
  let w := sndT (sndT (var 1))
  mul (fstT (fstT a)) (sndT (fstT a)) (fstT (sndT a)) (sndT (sndT a))
    (var 0) (inst2 R j w)

def move (R : PTm 2) (rev : Bool) := translate rev (inc R)
def moveData (p m d t w : PTm n) := Algebra.WordTranslations.args p (t*m) (dims p m d t w)

ipra_subst dims
ipra_subst moveData [Algebra.WordTranslations.subst_args,subst_dims]

theorem inc_at (R : PTm 2) (p m d t w j Z : PTm n) :
    Γ ⊢[PRAAx] inst2 (inc R) Z (pairT j (dims p m d t w)) ≐
      mul p m d t Z (inst2 R j w) := by
  unfold dims
  change Γ ⊢[PRAAx] Syn.subst ![Z,pairT j (pairT (pairT (pairT p m) (pairT d t)) w)] (inc R) ≐ _
  simp only [inc,subst_mul,subst_inst2,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_rw [fst_pair,snd_pair,fst_pair,snd_pair,fst_pair,snd_pair,fst_pair,snd_pair,fst_pair,snd_pair]
    using [subst_inst2,subst_mul]

theorem move_at (R : PTm 2) (p m d t w j Z X : PTm n) :
    Γ ⊢[PRAAx] inst2 (move R false) X (pairT Z (pairT j (moveData p m d t w))) ≐
      perturb p m d t X Z (inst2 R j w) :=
  (translate_at false (inc R) p (t*m) j (dims p m d t w) Z X).eqTrans
    (add_eq p m t (.eqRefl X) (inc_at R p m d t w j Z))

theorem move_permutations (R : PTm 2) (m d t w j : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] moves (move R false) (move R true) (size p m t) (size p m d)
      (pairT j (moveData p m d t w)) := by
  ipra_rw [size_eq p m t] using [subst_moves]
  exact translations (inc R) (t*m) (size p m d) j (dims p m d t w) hp

#print axioms move_at
#print axioms move_permutations

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
