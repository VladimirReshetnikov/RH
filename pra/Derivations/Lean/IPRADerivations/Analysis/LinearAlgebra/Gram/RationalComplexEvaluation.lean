import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalStandardPairingCells

/-! # Complex evaluation of products of basis vectors

Read a pair of rational rows as the two components of a complex
functional. Its values on products use the actual multiplication
table, including all reductions in the chosen basis. -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1500000

namespace LeanProofs.IPRA.Analysis.RationalFunctionalPairing

open_ipra
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalHorner (qmul)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalArithmetic (multiply)
open RationalBlockTriangular (matAdd_at)
open RationalDivision (subtract subtract_rationalEq_congr add_rationalEq_congr
  rationalEq_multiply_congr rationalEq_symm rationalEq_trans rationalEq_of_eq)
open RationalMatrixTraceAndProjectors (matSub_at)
open RationalRowEvaluation (dot subst_dot standard_dot standard_form standard_outer)
open RationalStarAlgebraTraceForm (algMul subst_algMul stdCol subst_stdCol)

variable {n : ℕ} {Γ : List (Fm PTm n)} {d R S i j a b : PTm n}

def atPoint (R S i a : PTm n) :=
  rationalEq (cell R zero i) (fstT a) ⋏ rationalEq (cell S zero i) (sndT a)

def productValue (E d R S i j : PTm n) :=
  let v := algMul E d (stdCol d i) (stdCol d j)
  pairT (dot R d v) (dot S d v)

ipra_subst atPoint [subst_rationalEq,subst_cell,subst_fstT,subst_sndT]
ipra_subst productValue [subst_pairT,subst_dot,subst_algMul,subst_stdCol]

private theorem outer_point {X Y u v : PTm n}
    (hi : Γ ⊢[PRAAx] lt i d) (hj : Γ ⊢[PRAAx] lt j d)
    (x : Γ ⊢[PRAAx] rationalEq (cell X zero i) u) (y : Γ ⊢[PRAAx] rationalEq (cell Y zero j) v) :
    Γ ⊢[PRAAx] rationalEq (cell (outer X Y d) i j) (multiply u v) :=
  rationalEq_trans (standard_outer X Y hi hj) (rationalEq_multiply_congr
    (rationalEq_trans (rationalEq_symm (standard_dot X hi)) x)
    (rationalEq_trans (rationalEq_symm (standard_dot Y hj)) y))

theorem real_cell (E : PTm n) (hi : Γ ⊢[PRAAx] lt i d) (hj : Γ ⊢[PRAAx] lt j d)
    (x : Γ ⊢[PRAAx] atPoint R S i a) (y : Γ ⊢[PRAAx] atPoint R S j b) :
    Γ ⊢[PRAAx] cell (realError E d R S) i j ≐
      subtract (fstT (productValue E d R S i j)) (fstT (qmul a b)) := by
  refine (matSub_at _ _ _ _ _ _ hi hj).eqTrans (subtract_rationalEq_congr
    (rationalEq_trans (standard_form E R hi hj) (rationalEq_of_eq (fst_pair _ _).eqSymm)) ?_)
  exact rationalEq_of_eq ((matSub_at _ _ _ _ _ _ hi hj).eqTrans
    ((subtract_rationalEq_congr (outer_point hi hj x.andE₁ y.andE₁)
      (outer_point hi hj x.andE₂ y.andE₂)).eqTrans (fst_pair _ _).eqSymm))

theorem imag_cell (E : PTm n) (hi : Γ ⊢[PRAAx] lt i d) (hj : Γ ⊢[PRAAx] lt j d)
    (x : Γ ⊢[PRAAx] atPoint R S i a) (y : Γ ⊢[PRAAx] atPoint R S j b) :
    Γ ⊢[PRAAx] cell (imagError E d R S) i j ≐
      subtract (sndT (productValue E d R S i j)) (sndT (qmul a b)) := by
  refine (matSub_at _ _ _ _ _ _ hi hj).eqTrans (subtract_rationalEq_congr
    (rationalEq_trans (standard_form E S hi hj) (rationalEq_of_eq (snd_pair _ _).eqSymm)) ?_)
  exact rationalEq_of_eq ((matAdd_at _ _ _ _ _ _ hi hj).eqTrans
    ((add_rationalEq_congr (outer_point hi hj x.andE₁ y.andE₂)
      (outer_point hi hj x.andE₂ y.andE₁)).eqTrans (snd_pair _ _).eqSymm))

#print axioms real_cell
#print axioms imag_cell

end LeanProofs.IPRA.Analysis.RationalFunctionalPairing
