import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedBlockKrylov

/-! # The last block and prefix identities for packed Krylov matrices -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N b k l A i : PTm n}

theorem horizontal_assoc (p N X Y Z : PTm n) (h : Γ ⊢[PRAAx] l ≐ k+b) :
    Γ ⊢[PRAAx] horizontal p N b X (horizontal p N k Y Z) ≐
      horizontal p N l (horizontal p N b X Y) Z := by
  have e := (congrAp2 powF h (.eqRefl (pw p N))).eqTrans (pw_add _ _ _)
  exact (congrAdd (.eqRefl _) (IPRA.add_mul _ _ _)).eqTrans
    ((IPRA.add_assoc _ _ _).eqSymm.eqTrans
      (congrAdd (.eqRefl _) ((IPRA.mul_assoc _ _ _).eqTrans (congrMul (.eqRefl _) e.eqSymm))))

private def lastStep : PTm 3 :=
  let z := fstT (var 2)
  let y := fstT z
  let p := fstT y
  let N := sndT y
  let b := fstT (sndT z)
  let A := sndT (sndT z)
  mul p N N b A (var 1)

def lastBlock (p N b A i : PTm n) :=
  ap2 (rec2 (sndT (var 0)) lastStep) i
    (pairT (pairT (pairT p N) (pairT b A)) (headIn p b (monus N b)))

ipra_subst lastBlock [subst_headIn]

theorem lastBlock_zero (p N b A : PTm n) :
    Γ ⊢[PRAAx] lastBlock p N b A zero ≐ headIn p b (monus N b) := by
  ipra_eval [lastBlock,subst_headIn]

theorem lastBlock_succ (p N b A i : PTm n) :
    Γ ⊢[PRAAx] lastBlock p N b A (succ i) ≐ mul p N N b A (lastBlock p N b A i) := by
  unfold lastBlock
  refine (rec2_succ _ _ _ _).eqTrans ?_
  ipra_eval [lastStep,subst_mul,subst_headIn]

theorem lastBlock_lt (A i : PTm n) (hp : Γ ⊢[PRAAx] le one p) (hb : Γ ⊢[PRAAx] le b N) :
    Γ ⊢[PRAAx] lt (lastBlock p N b A i) (size p N b) := by
  ipra_cases (zero_or_succ i) as [z,s] with [hp,hb]
  · ipra_rw [z] using [subst_lastBlock]
    exact lt_congr (lastBlock_zero _ _ _ _).eqSymm (.eqRefl _) (headIn_lt hp (eq_add_of_le hb))
  ipra_rw [s] using [subst_lastBlock]
  exact lt_congr (lastBlock_succ _ _ _ _ _).eqSymm (.eqRefl _) (mul_lt _ _ _ _ _ hp)

theorem blockKrylov_append (A i : PTm n) (hp : Γ ⊢[PRAAx] le two p) (hb : Γ ⊢[PRAAx] le b N) :
    Γ ⊢[PRAAx] blockKrylov p N b A (succ i) ≐
      horizontal p N (b*i) (blockKrylov p N b A i) (lastBlock p N b A i) := by
  ipra_induct i using [subst_blockKrylov,subst_lastBlock]
  · have u := le_trans Common.one_le_two hp
    refine (blockKrylov_one _ _ _ u).eqTrans (Prf.eqSymm ?_)
    refine (horizontal_eq _ _ _ (blockKrylov_zero _ _ _ _) (lastBlock_zero _ _ _ _)).eqTrans ?_
    exact (IPRA.zero_add _).eqTrans ((congrMul (.eqRefl _)
      ((congrAp2 powF (IPRA.mul_zero _ ) (.eqRefl _)).eqTrans (pw_zero _))).eqTrans (Common.mul_one_right _))
  ipra_step [ih] with [hp,hb] using [subst_blockKrylov,subst_lastBlock]
  have u := le_trans Common.one_le_two hp
  refine (blockKrylov_succ _ _ _ _ _).eqTrans
    ((horizontal_eq _ _ _ (.eqRefl _) ((mul_eq _ _ _ _ (.eqRefl _) ih).eqTrans
      (mul_horizontal _ _ hp (IPRA.mul_succ _ _) (blockKrylov_lt _ _ u hb) (lastBlock_lt _ _ u hb)))).eqTrans ?_)
  exact (horizontal_assoc _ _ _ _ _ (IPRA.mul_succ _ _)).eqTrans
    (horizontal_eq _ _ _ (blockKrylov_succ _ _ _ _ _).eqSymm (lastBlock_succ _ _ _ _ _).eqSymm)

theorem blockKrylov_prefix (A i : PTm n) (hp : Γ ⊢[PRAAx] le two p) (hb : Γ ⊢[PRAAx] le b N) :
    Γ ⊢[PRAAx] mul p N (b*succ i) (b*i) (blockKrylov p N b A (succ i)) (headIn p (b*i) b) ≐
      blockKrylov p N b A i :=
  (mul_eq _ _ _ _ (blockKrylov_append _ _ hp hb) (.eqRefl _)).eqTrans
    (horizontal_first _ hp (IPRA.mul_succ _ _) (blockKrylov_lt _ _ (le_trans Common.one_le_two hp) hb))

#print axioms horizontal_assoc
#print axioms blockKrylov_append
#print axioms blockKrylov_prefix

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
