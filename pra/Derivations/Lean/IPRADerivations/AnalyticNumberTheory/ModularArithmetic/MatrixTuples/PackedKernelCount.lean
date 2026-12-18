import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedLiftCount

/-! # A candidate family fixed by every perturbation

When R annihilates each V, every individual equation A + X V = C
has the same truth value after replacing X by X + Z R. -/

set_option autoImplicit false
set_option maxHeartbeats 620000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {p m d t Q j y w i : PTm n} {V R : PTm 2}

def annihilates (V R : PTm 2) (p m d t Q j y w : PTm n) :=
  Fm.all (lt (var 0) (size (Syn.shift p) (Syn.shift m) (Syn.shift d) * pw (Syn.shift Q) (Syn.shift j)) ⟶
    mul (Syn.shift p) (Syn.shift d) (Syn.shift t) (Syn.shift d)
      (inst2 R (Syn.shift j) (Syn.shift w)) (inst2 V (var 0) (pairT (Syn.shift j) (Syn.shift y))) ≐ zero)

ipra_subst annihilates [Syn.shift_subst,Syn.subst_shift,subst_inst2,subst_mul,subst_size]

theorem annihilates_at (h : Γ ⊢[PRAAx] annihilates V R p m d t Q j y w)
    (hi : Γ ⊢[PRAAx] lt i (size p m d * pw Q j)) :
    Γ ⊢[PRAAx] mul p d t d (inst2 R j w) (inst2 V i (pairT j y)) ≐ zero := by
  unfold annihilates at h
  ipra_elim h at i with [hi] using [subst_inst2,subst_mul,subst_size]

theorem trial_fixed (A C : PTm 2) (X Z : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (h : Γ ⊢[PRAAx] annihilates V R p m d t Q j y w) (hi : Γ ⊢[PRAAx] lt i (size p m d * pw Q j)) :
    Γ ⊢[PRAAx] inst2 (trial false A V C) i
      (dims p m d t (pairT (perturb p m d t X Z (inst2 R j w)) (pairT j y))) ≐
      inst2 (trial false A V C) i (dims p m d t (pairT X (pairT j y))) := by
  refine (trial_at false A V C _ _ _ _ _ _ _).eqTrans
    (Prf.eqTrans ?_ (trial_at false A V C _ _ _ _ _ _ _).eqSymm)
  have e := perturb_fixed m X Z hp (annihilates_at h hi)
  exact Common.congrEqb (add_eq p m d (.eqRefl (inst2 A i (pairT j y))) e)
    (.eqRefl (inst2 C i (pairT j y)))

theorem lifts_fixed (A C : PTm 2) (X Z : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (h : Γ ⊢[PRAAx] annihilates V R p m d t Q j y w) :
    Γ ⊢[PRAAx] inst2 (lifts A V C)
      (inst2 (move R false) X (pairT Z (pairT j (moveData p m d t w))))
      (pairT j (liftData p m d t Q y)) ≐
      inst2 (lifts A V C) X (pairT j (liftData p m d t Q y)) := by
  refine (congrInst2 _ (move_at _ _ _ _ _ _ _ _ _) (.eqRefl _)).eqTrans
    ((lifts_at _ _ _ _ _ _ _ _ _ _ _).eqTrans (Prf.eqTrans ?_ (lifts_at _ _ _ _ _ _ _ _ _ _ _).eqSymm))
  refine sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hi] with [hp,h] using [subst_annihilates,subst_dims,subst_size,subst_perturb,subst_inst2]
  exact trial_fixed A C _ _ hp h hi

#print axioms lifts_fixed

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
