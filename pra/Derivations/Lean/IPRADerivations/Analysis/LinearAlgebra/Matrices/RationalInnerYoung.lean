import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalInnerBound

/-! # Young's inequality for rectangular matrices with rational metrics

Split X as Y + (X − Y). Twice the inner product of Y with t(X − Y)
is at most the sum of their squared norms. This keeps the inequality
free of division even when t is zero. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 6400

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy

open_ipra
open GaussianRationalSyntheticBounds (natCode natCode_add natCode_multiply add_monotone)
open RationalArgmin (rationalLE rationalLE_congr reflexive)
open RationalArithmetic (add multiply)
open RationalAlgebra (add_congr add_associative add_commutative multiply_congr multiply_add
  multiply_associative multiply_commutative)
open RationalDivision (add_recode_right multiply_one_right)
open RationalMatrixAlgebra (matEq_refl matEq_symm)
open RationalLocalInversion (scaleMat)
open RationalMatrixTraceAndProjectors (matSub matAdd_sub_cancel)
open RationalMetricTraceInequalities (hsInner hsNormSq hsInner_symm hsInner_congr_matEq
  hsInner_add_left hsInner_add_right hsInner_scale_left hsInner_scale_right)
open RationalSymmetricFactorization (symmetric positivePivots symmetric_positive_nonzero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem increase (t u : PTm n) :
    Γ ⊢[PRAAx] multiply (natCode (t+one)) u ≐ add (multiply (natCode t) u) u := by
  refine (multiply_commutative _ _).eqTrans ?_
  refine (multiply_congr (.eqRefl u) (natCode_add t one).eqSymm).eqTrans ?_
  exact (multiply_add _ _ _).eqTrans
    ((add_congr (multiply_commutative _ _) (multiply_one_right u)).eqTrans (add_recode_right _ _))

private theorem collect (a b c d : PTm n) :
    Γ ⊢[PRAAx] add (add a b) (add c d) ≐ add (add a (add b c)) d :=
  (add_associative _ _ _).eqSymm.eqTrans (add_congr (add_associative _ _ _) (.eqRefl _))

private theorem weighted_sum (t u v w : PTm n)
    (bound : Γ ⊢[PRAAx] rationalLE (add (multiply (natCode t) w) (multiply (natCode t) w))
      (add u (multiply (natCode t) (multiply (natCode t) v)))) :
    Γ ⊢[PRAAx] rationalLE (multiply (natCode t) (add (add u w) (add w v)))
      (add (multiply (natCode (t+one)) u) (multiply (natCode (t*(t+one))) v)) := by
  let T := natCode t
  have lhs := (multiply_add (Γ := Γ) T (add u w) (add w v)).eqTrans
    ((add_congr (multiply_add _ _ _) (multiply_add _ _ _)).eqTrans (collect _ _ _ _))
  have coeff := (natCode_multiply (Γ := Γ) t (t+one)).eqSymm.eqTrans (multiply_commutative _ _)
  have rhs := (multiply_congr coeff (.eqRefl v)).eqTrans
    ((multiply_associative _ _ _).eqTrans (increase t (multiply T v)))
  exact rationalLE_congr lhs.eqSymm
    ((collect _ _ _ _).eqSymm.eqTrans (add_congr (increase t u).eqSymm rhs.eqSymm))
    (add_monotone _ _ _ _ (add_monotone _ _ _ _ (reflexive _) bound) (reflexive _))

theorem hs_young (X Y t : PTm n) {G H m s : PTm n}
    (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (hs : Γ ⊢[PRAAx] symmetric H s) (hp : Γ ⊢[PRAAx] positivePivots H s) :
    Γ ⊢[PRAAx] rationalLE (multiply (natCode t) (hsNormSq G H X m s))
      (add (multiply (natCode (t+one)) (hsNormSq G H Y m s))
        (multiply (natCode (t*(t+one))) (hsNormSq G H (matSub X Y m s) m s))) := by
  let D := matSub X Y m s
  let T := natCode t
  let B (U V : PTm n) := hsInner G H U V m s
  have decomp := matEq_symm (matAdd_sub_cancel (Γ := Γ) X Y m s)
  have sym := hsInner_symm G H D Y m s gs hs (symmetric_positive_nonzero H s hs hp)
  have right (U : PTm n) : Γ ⊢[PRAAx] B U X ≐ add (B U D) (B U Y) :=
    (hsInner_congr_matEq (matEq_refl _ _ _) decomp).eqTrans (hsInner_add_right _ _ _ _ _ _ _)
  have sq : Γ ⊢[PRAAx] B X X ≐ add (add (B Y Y) (B Y D)) (add (B Y D) (B D D)) := by
    refine (hsInner_congr_matEq decomp (matEq_refl _ _ _)).eqTrans ?_
    refine (hsInner_add_left _ _ _ _ _ _ _).eqTrans ?_
    refine (add_congr ((right D).eqTrans (add_congr (.eqRefl _) sym)) (right Y)).eqTrans ?_
    exact (add_commutative _ _).eqTrans
      (add_congr (add_commutative _ _) (add_commutative _ _))
  refine rationalLE_congr (multiply_congr (.eqRefl T) sq.eqSymm) (.eqRefl _) ?_
  apply weighted_sum
  have cross := hsInner_scale_right (Γ := Γ) G H T Y D m s
  have diagonal := (hsInner_scale_left (Γ := Γ) G H T D (scaleMat T D m s) m s).eqTrans
    (multiply_congr (.eqRefl T) (hsInner_scale_right _ _ _ _ _ _ _))
  exact rationalLE_congr (add_congr cross cross) (add_congr (.eqRefl _) diagonal)
    (twice_inner gs gp hs hp)

#print axioms hs_young

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy
