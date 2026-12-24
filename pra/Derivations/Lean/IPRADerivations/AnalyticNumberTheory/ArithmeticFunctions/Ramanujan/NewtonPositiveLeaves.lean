import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalFourPositive
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.NewtonLeafProducts
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.NewtonPositiveStep
import IPRADerivations.Combinatorics.SplitDegrees
import IPRADerivations.Foundations.BoundedInduction

/-! # Positive tests on the signed monomials

The test family needs only two bounded indices. Moving a skew
factor or a monomial to the testing vector lowers the required
degree, without introducing a list of coefficients or factors. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 15000

namespace LeanProofs.IPRA.AnalyticNumberTheory.NewtonNormalized

open_ipra
open LeanProofs.IPRA.Algebra.FiniteAlgebra
open LeanProofs.IPRA.Combinatorics.SplitDegrees (bounds shift split)
open LeanProofs.IPRA.Analysis
open RationalOrderLaws (positive_congr positive_of_four_eq_add)
open RationalSignedInteger (natCode)
open CyclicRing (times subst_times coord_move coord_swap)
open CyclicBinomial (coord_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N A m i r j b s : PTm n}

def leafRow (N m A i : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift m) ⟶
    one + two * Syn.shift i + var 0 ≐ Syn.shift m ⟶
    test (Syn.shift N) (Syn.shift A) (leaf (Syn.shift N) (Syn.shift i) (var 0)))
ipra_subst leafRow [Syn.subst_shift,Syn.shift_subst,subst_test,subst_leaf]

def leaves (N m A : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift m) ⟶ leafRow (Syn.shift N) (Syn.shift m) (Syn.shift A) (var 0))
ipra_subst leaves [Syn.subst_shift,Syn.shift_subst,subst_leafRow]

theorem leaves_at (h : Γ ⊢[PRAAx] leaves N m A) (deg : Γ ⊢[PRAAx] one + two*i + r ≐ m) :
    Γ ⊢[PRAAx] test N A (leaf N i r) := by
  have hi := (bounds deg).andE₁
  have hr := (bounds deg).andE₂
  have row : Γ ⊢[PRAAx] leafRow N m A i := by
    ipra_elim h at i with [hi] using [leaves,subst_leafRow]
  ipra_elim row at r with [hr,deg] using [leafRow,subst_test,subst_leaf]

theorem leaves_initial (hn : Γ ⊢[PRAAx] le two N) (h : Γ ⊢[PRAAx] leaves N one A) :
    Γ ⊢[PRAAx] test N A (projected N one) := by
  have hit : Γ ⊢[PRAAx] one + two*zero + zero ≐ one := by ipra_ring
  exact positive_congr (coord_congr (.eqRefl A) (leaf_initial hn).eqSymm) (leaves_at h hit)

theorem leaves_shift (hn : Γ ⊢[PRAAx] le two N) (h : Γ ⊢[PRAAx] leaves N (succ m) A) :
    Γ ⊢[PRAAx] leaves N m (times N A (skew N)) := by
  unfold leaves leafRow
  ipra_bind i _hi, r _hr with [hn,h] shifting [N,A,m] using
    [subst_leaves,subst_times,subst_skew,subst_leaf,subst_test]
  refine .impI ?_
  ipra_branch deg with [h,hn]
  refine positive_congr ?_ (leaves_at h (shift deg))
  refine (coord_congr (.eqRefl A') (leaf_shift N' i r).eqSymm).eqTrans ?_
  have h1 := le_trans Common.one_le_two hn
  exact (coord_move _ _ _ (c := zero) h1).eqTrans (coord_swap _ _ _ h1)

theorem leaves_pair (hn : Γ ⊢[PRAAx] le two N) (h : Γ ⊢[PRAAx] leaves N (succ m) A)
    (hj : Γ ⊢[PRAAx] lt j m) (deg : Γ ⊢[PRAAx] one + two*i + r ≐ j)
    (deg' : Γ ⊢[PRAAx] one + two*b + s ≐ monus m j) :
    Γ ⊢[PRAAx] test N (times N A (leaf N i r)) (leaf N b s) := by
  have both := split deg deg' hj
  have h1 := le_trans Common.one_le_two hn
  refine positive_congr ((coord_move A (leaf N i r) (leaf N b s) (c := zero) h1).eqTrans
    (coord_swap _ _ _ h1)) ?_
  refine positive_of_four_eq_add ?_ (leaves_at h both.andE₁) (leaves_at h both.andE₂)
  exact ipra_chain [
    ← rational_coordinate_scale_right (cyclicTensor N) N (natCode (num 4)) A _ zero,
    coord_congr (.eqRefl A) (leaf_product i b r s hn), rational_coordinate_add_right _ _ _ _ _ _]

#print axioms leaves_at
#print axioms leaves_initial
#print axioms leaves_shift
#print axioms leaves_pair

end LeanProofs.IPRA.AnalyticNumberTheory.NewtonNormalized
