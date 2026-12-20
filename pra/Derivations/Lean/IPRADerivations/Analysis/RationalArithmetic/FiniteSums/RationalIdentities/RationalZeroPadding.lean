import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalSumSegments
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.ZeroTerms

/-! # Dropping zero terms at either end of a rational sum

Splitting at the boundary gives literal equality of the canonical sums.
The boundary may be either endpoint. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalSumZero

open_ipra
open GaussianRationalFiniteProduct (offset_at)
open RationalAlgebra (add_commutative add_congr)
open RationalDivision (rationalEq_of_eq)
open RationalFiniteSum (sum sum_well_formed sum_ext termwiseEq subst_term)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open RationalSumSegments (sum_congr split)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def zeroTail (f : PTm 2) (m N x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ le (Syn.shift m) (var 0) ⟶
    inst2 f (var 0) (Syn.shift x) ≐ scalarZero)

ipra_subst zeroTail [subst_inst2,subst_scalarZero,Syn.subst_shift,Syn.shift_subst]

private theorem tail_at {f : PTm 2} {m N x j : PTm n} (hz : Γ ⊢[PRAAx] zeroTail f m N x)
    (hj : Γ ⊢[PRAAx] lt j N) (hm : Γ ⊢[PRAAx] le m j) : Γ ⊢[PRAAx] inst2 f j x ≐ scalarZero := by
  ipra_elim hz at j with [hj,hm] using [zeroTail,subst_inst2,subst_scalarZero]

theorem drop_tail (f : PTm 2) (m N x : PTm n) (hm : Γ ⊢[PRAAx] le m N)
    (hz : Γ ⊢[PRAAx] zeroTail f m N x) : Γ ⊢[PRAAx] sum f N x ≐ sum f m x := by
  refine (sum_congr f (eq_add_of_le hm) (.eqRefl _)).eqTrans ((split f m (monus N m) x).eqTrans ?_)
  refine (add_congr (.eqRefl _) (sum_of_zero _ _ _ ?_)).eqTrans
    (add_zero_right _ (sum_well_formed _ _ _))
  ipra_enter [hi] with [hz,hm] using [subst_zeroTail,subst_inst2,subst_scalarZero]
  exact (offset_at _ _ _ _).eqTrans (tail_at hz
    (le_congr (add_succ _ _) (eq_add_of_le hm).eqSymm (add_le_add_left _ hi)) (le_add_right _ _))

theorem drop_prefix (f g : PTm 2) (u v x y : PTm n)
    (hz : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift u) ⟶ inst2 f (var 0) (Syn.shift x) ≐ scalarZero))
    (ht : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift v) ⟶
      inst2 f (Syn.shift u + var 0) (Syn.shift x) ≐ inst2 g (var 0) (Syn.shift y))) :
    Γ ⊢[PRAAx] sum f (u + v) x ≐ sum g v y := by
  refine (split f u v x).eqTrans ?_
  refine (add_congr (sum_of_zero _ _ _ hz) (sum_ext _ g v _ y ?_)).eqTrans
    ((add_commutative _ _).eqTrans (add_zero_right _ (sum_well_formed _ _ _)))
  unfold termwiseEq
  ipra_enter [hi] using [subst_term,RationalArgmin.subst_rationalEq]
  exact rationalEq_of_eq ((offset_at _ _ _ _).eqTrans (ht.allOpen.wk.impE hi))

#print axioms drop_tail
#print axioms drop_prefix

end LeanProofs.IPRA.Analysis.RationalSumZero
