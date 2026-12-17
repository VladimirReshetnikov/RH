import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalPermutationSum

/-! # Reindex rational sums by value

The individual encodings may use different denominators on the
two sides. Normalization of the sums gives literal equality. -/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.Analysis.RationalPermutationSum

open_ipra
open RationalArgmin (rationalEq subst_rationalEq)
open RationalFiniteSum (sum sum_ext termwiseEq term)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {f g p q : PTm 2} {N x y z : PTm n}

def byValue (f g p : PTm 2) (N x y z : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    rationalEq (inst2 f (inst2 p (var 0) (Syn.shift z)) (Syn.shift x))
      (inst2 g (var 0) (Syn.shift y)))

ipra_subst byValue [Syn.shift_subst,Syn.subst_shift,subst_inst2,subst_rationalEq]

private def pull (p f : PTm 2) : PTm 2 :=
  inst2 f (inst2 p (var 0) (fstT (var 1))) (sndT (var 1))

private theorem pull_at (p f : PTm 2) (i z x : PTm n) :
    Γ ⊢[PRAAx] inst2 (pull p f) i (pairT z x) ≐ inst2 f (inst2 p i z) x := by
  change Γ ⊢[PRAAx] Syn.subst ![i,pairT z x] (pull p f) ≐ _
  simp only [pull,subst_inst2,subst_fstT,subst_sndT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  exact congrInst2 f (congrInst2 p (.eqRefl _) (fst_pair _ _)) (snd_pair _ _)

theorem sum_by_value (perm : Γ ⊢[PRAAx] permutes p q N z)
    (h : Γ ⊢[PRAAx] byValue f g p N x y z) :
    Γ ⊢[PRAAx] sum f N x ≐ sum g N y := by
  have code : Γ ⊢[PRAAx] reindexes f (pull p f) p N x (pairT z x) z := by
    unfold reindexes
    ipra_enter [_hi] using [subst_inst2,subst_pairT]
    exact (pull_at _ _ _ _ _).eqSymm
  refine (sum_eq perm code).eqTrans (sum_ext _ _ _ _ _ ?_)
  unfold termwiseEq term
  ipra_enter [hi] using [subst_inst2,subst_pairT,subst_rationalEq]
  ipra_rw [pull_at p f _ _ _] using [subst_rationalEq]
  exact h.allOpen.wk.impE hi

#print axioms sum_by_value

end LeanProofs.IPRA.Analysis.RationalPermutationSum
