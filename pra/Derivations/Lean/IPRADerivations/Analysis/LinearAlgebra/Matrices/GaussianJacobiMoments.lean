import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianJacobiPivot

/-! # Localizing the change in a sum of column moments

The same argument works for the sum of squared column lengths and
for the potential, the sum of their squares. Only the two selected
columns can contribute to either change. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.Analysis.GaussianJacobi

open_ipra
open GaussianMatrixEnergy (column columnBody column_at entry_at total)
open GaussianRationalProductWitness (qnormSq_congr)
open RationalAlgebra (add_congr multiply_congr)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalArithmetic (add)
open RationalDivision (subtract subtract_congr rationalEq_of_eq rationalEq_trans)
open RationalFiniteSum (sum_ext termwiseEq subst_term subst_sum)
open RationalJacobi (cosine sine subst_sq)
open RationalTwoColumnSum (away difference)

variable {n : ℕ} {Γ : List (Fm PTm n)} {T m k i j x a b : PTm n}

theorem turn_column_other (T m c s : PTm n) (hx : Γ ⊢[PRAAx] lt x k)
    (hix : Γ ⊢[PRAAx] neg (i ≐ x)) (hjx : Γ ⊢[PRAAx] neg (j ≐ x)) :
    Γ ⊢[PRAAx] column (turn T m k i j c s) m x ≐ column T m x := by
  apply sum_ext
  unfold termwiseEq
  ipra_enter [hr] with [hx,hix,hjx] using [subst_rationalEq,subst_term,subst_turn]
  exact rationalEq_of_eq (ipra_chain [entry_at _ _ _,qnormSq_congr (turn_other _ _ _ hr hx hix hjx),
    (entry_at _ _ _).eqSymm])

theorem rotate_column_other (T m : PTm n) (hx : Γ ⊢[PRAAx] lt x k)
    (hix : Γ ⊢[PRAAx] neg (i ≐ x)) (hjx : Γ ⊢[PRAAx] neg (j ≐ x)) :
    Γ ⊢[PRAAx] column (rotate T m k i j) m x ≐ column T m x := by
  let U := orient T m k i j
  let h := subtract (column U m i) (column U m j)
  let p := cross U m i j
  exact (turn_column_other U m (cosine h p) (sine h p) hx hix hjx).eqTrans (orient_column _ _ _ _ hx)

def moment (fourth : Bool) (a : PTm n) := if fourth then RationalJacobi.sq a else a

def momentSum (fourth : Bool) (T m k : PTm n) :=
  RationalFiniteSum.sum (moment fourth columnBody) k (pairT T m)

def potential (T m k : PTm n) := momentSum true T m k

ipra_subst momentSum [subst_sum]
ipra_subst potential [subst_momentSum]

theorem moment_congr (fourth : Bool) (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] moment fourth a ≐ moment fourth b := by
  cases fourth
  · exact h
  · exact multiply_congr h h

theorem moment_at (fourth : Bool) (T m x : PTm n) :
    Γ ⊢[PRAAx] inst2 (moment fourth columnBody) x (pairT T m) ≐ moment fourth (column T m x) := by
  cases fourth
  · exact column_at T m x
  · change Γ ⊢[PRAAx] Syn.subst ![x,pairT T m] (RationalJacobi.sq columnBody) ≐ _
    rw [subst_sq]
    exact moment_congr true (column_at T m x)

theorem moments_away (fourth : Bool) (T m k i j : PTm n) :
    Γ ⊢[PRAAx] away (moment fourth columnBody) k i j (pairT T m) (pairT (rotate T m k i j) m) := by
  unfold away
  ipra_enter [hx,hix,hjx] using [subst_rationalEq,subst_inst2,subst_rotate]
  exact rationalEq_of_eq (ipra_chain [moment_at _ _ _ _,moment_congr fourth
    (rotate_column_other _ _ hx hix hjx).eqSymm,(moment_at _ _ _ _).eqSymm])

theorem moment_difference (fourth : Bool) (T m : PTm n)
    (hi : Γ ⊢[PRAAx] lt i k) (hj : Γ ⊢[PRAAx] lt j k) (hne : Γ ⊢[PRAAx] neg (i ≐ j)) :
    let V := rotate T m k i j
    Γ ⊢[PRAAx] rationalEq (subtract (momentSum fourth V m k) (momentSum fourth T m k))
      (subtract (add (moment fourth (column V m i)) (moment fourth (column V m j)))
        (add (moment fourth (column T m i)) (moment fourth (column T m j)))) := by
  intro V
  refine rationalEq_trans (difference hi hj hne (moments_away fourth T m k i j)) (rationalEq_of_eq ?_)
  exact subtract_congr (add_congr (moment_at fourth V m i) (moment_at fourth V m j))
    (add_congr (moment_at fourth T m i) (moment_at fourth T m j))

theorem total_difference (T m : PTm n)
    (hi : Γ ⊢[PRAAx] lt i k) (hj : Γ ⊢[PRAAx] lt j k) (hne : Γ ⊢[PRAAx] neg (i ≐ j)) :
    let V := rotate T m k i j
    Γ ⊢[PRAAx] rationalEq (subtract (total V m k) (total T m k))
      (subtract (add (column V m i) (column V m j)) (add (column T m i) (column T m j))) :=
  moment_difference false T m hi hj hne

theorem potential_difference (T m : PTm n)
    (hi : Γ ⊢[PRAAx] lt i k) (hj : Γ ⊢[PRAAx] lt j k) (hne : Γ ⊢[PRAAx] neg (i ≐ j)) :
    let V := rotate T m k i j
    Γ ⊢[PRAAx] rationalEq (subtract (potential V m k) (potential T m k))
      (subtract (pairSpread V m i j) (pairSpread T m i j)) :=
  moment_difference true T m hi hj hne

#print axioms subst_momentSum
#print axioms subst_potential
#print axioms turn_column_other
#print axioms rotate_column_other
#print axioms moment_congr
#print axioms moment_at
#print axioms moments_away
#print axioms moment_difference
#print axioms total_difference
#print axioms potential_difference

end LeanProofs.IPRA.Analysis.GaussianJacobi
