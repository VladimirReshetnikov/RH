import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedFrameShearSplit

/-! # Block Krylov matrices for a coordinate subspace -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N b A i : PTm n}

private def blockStep : PTm 3 :=
  let y := fstT (var 2)
  let p := fstT y
  let N := sndT y
  let b := fstT (sndT (var 2))
  let A := sndT (sndT (var 2))
  horizontal p N b (headIn p b (monus N b)) (mul p N N (b*var 0) A (var 1))

/-- Concatenate E, A E, …, A^(i−1) E, where E selects the first b coordinates. -/
def blockKrylov (p N b A i : PTm n) :=
  ap2 (rec2 zero blockStep) i (pairT (pairT p N) (pairT b A))

ipra_subst blockKrylov

theorem blockKrylov_zero (p N b A : PTm n) :
    Γ ⊢[PRAAx] blockKrylov p N b A zero ≐ zero := by
  ipra_eval [blockKrylov]

theorem blockKrylov_succ (p N b A i : PTm n) :
    Γ ⊢[PRAAx] blockKrylov p N b A (succ i) ≐
      horizontal p N b (headIn p b (monus N b)) (mul p N N (b*i) A (blockKrylov p N b A i)) := by
  unfold blockKrylov
  refine (rec2_succ _ _ _ _).eqTrans ?_
  ipra_eval [blockStep,subst_horizontal,subst_headIn,subst_mul]

theorem blockKrylov_one (b N A : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] blockKrylov p N b A one ≐ headIn p b (monus N b) := by
  refine (blockKrylov_succ p N b A zero).eqTrans ((horizontal_eq _ _ _ (.eqRefl _)
    ((mul_eq _ _ _ _ (.eqRefl _) (blockKrylov_zero _ _ _ _)).eqTrans (mul_zero _ _ _ _ hp))).eqTrans ?_)
  exact (congrAdd (.eqRefl _) (IPRA.zero_mul _)).eqTrans (IPRA.add_zero _)

theorem block_width_succ (b i : PTm n) : Γ ⊢[PRAAx] b * succ i ≐ b + b*i :=
  (IPRA.mul_succ _ _).eqTrans (IPRA.add_comm _ _)

theorem blockKrylov_lt (A i : PTm n) (hp : Γ ⊢[PRAAx] le one p) (hb : Γ ⊢[PRAAx] le b N) :
    Γ ⊢[PRAAx] lt (blockKrylov p N b A i) (size p N (b*i)) := by
  ipra_cases (zero_or_succ i) as [z,s] with [hp,hb]
  · ipra_rw [z] using [subst_blockKrylov,subst_size]
    exact lt_congr (blockKrylov_zero _ _ _ _).eqSymm (.eqRefl _) (zero_lt _ _ hp)
  ipra_rw [s] using [subst_blockKrylov,subst_size]
  exact lt_congr (blockKrylov_succ _ _ _ _ _).eqSymm (.eqRefl _)
    (horizontal_lt (block_width_succ _ _) (headIn_lt hp (eq_add_of_le hb)) (mul_lt _ _ _ _ _ hp))

theorem blockKrylov_first (A i : PTm n) (hp : Γ ⊢[PRAAx] le two p) (hb : Γ ⊢[PRAAx] le b N) :
    Γ ⊢[PRAAx] mul p N (b*succ i) b (blockKrylov p N b A (succ i)) (headIn p b (b*i)) ≐
      headIn p b (monus N b) :=
  (mul_eq _ _ _ _ (blockKrylov_succ _ _ _ _ _) (.eqRefl _)).eqTrans
    (horizontal_first _ hp (block_width_succ _ _) (headIn_lt (le_trans Common.one_le_two hp) (eq_add_of_le hb)))

#print axioms blockKrylov_succ
#print axioms blockKrylov_one
#print axioms blockKrylov_lt
#print axioms blockKrylov_first

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
