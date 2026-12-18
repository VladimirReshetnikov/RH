import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedProduct

/-! # The two inner sums in a rectangular triple product -/

set_option autoImplicit false
set_option maxHeartbeats 530000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports
open LeanProofs.IPRA.Foundations.NaturalGram (row_at col_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def tripleData (p m l r A B C i j : PTm n) :=
  pairT (pairT (pairT p m) (pairT l r)) (pairT (pairT A B) (pairT C (pairT i j)))

def triple : PTm 3 :=
  let u := fstT (var 2)
  let v := sndT (var 2)
  let p := fstT (fstT u)
  let m := sndT (fstT u)
  let l := fstT (sndT u)
  let r := sndT (sndT u)
  let A := fstT (fstT v)
  let B := sndT (fstT v)
  let C := fstT (sndT v)
  let i := fstT (sndT (sndT v))
  let j := sndT (sndT (sndT v))
  entry p m A i (var 0) * entry p l B (var 0) (var 1) * entry p r C (var 1) j

ipra_subst tripleData

theorem triple_at (p m l r A B C i j a b : PTm n) :
    Γ ⊢[PRAAx] inst3 triple a b (tripleData p m l r A B C i j) ≐
      entry p m A i a * entry p l B a b * entry p r C b j := by
  unfold tripleData
  ipra_eval [triple,subst_entry]

theorem triple_row (p m l r A B C i j a : PTm n) :
    Γ ⊢[PRAAx] inst2 (oB triple) a (pairT r (tripleData p m l r A B C i j)) ≐
      entry p m A i a * dot p l r B C a j := by
  unfold dot
  refine (oB_at _ _ _ _).eqTrans (sum_scale_bounded _ _ _ _ _ _ ?_)
  ipra_enter [_hb] using [subst_tripleData,subst_entry,subst_args]
  refine (row_at _ _ _ _).eqTrans ((triple_at _ _ _ _ _ _ _ _ _ _ _).eqTrans ?_)
  exact (mul_assoc _ _ _).eqTrans (congrMul (.eqRefl _) (factor_at _ _ _ _ _ _ _ _).eqSymm)

theorem triple_col (p m l r A B C i j b : PTm n) :
    Γ ⊢[PRAAx] inst2 (pB triple) b (pairT l (tripleData p m l r A B C i j)) ≐
      dot p m l A B i b * entry p r C b j := by
  unfold dot
  refine (pB_at _ _ _ _).eqTrans (Prf.eqTrans (sum_scale_bounded _ _ _ _ _ _ ?_) (mul_comm _ _))
  ipra_enter [_ha] using [subst_tripleData,subst_entry,subst_args]
  refine (col_at _ _ _ _).eqTrans ((triple_at _ _ _ _ _ _ _ _ _ _ _).eqTrans ?_)
  exact (mul_comm _ _).eqTrans (congrMul (.eqRefl _) (factor_at _ _ _ _ _ _ _ _).eqSymm)

#print axioms triple_row
#print axioms triple_col

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
