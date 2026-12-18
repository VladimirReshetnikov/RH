import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrbitLift
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrbitSupport

/-! # Lifting seeds gives coefficients supported on a single factor

Each column of a tensor with the identity is supported in the
corresponding fiber of the other factor. The complement of the
two-sided orbit therefore has its first row supported where the
other component is the identity. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 18500

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open Simultaneous (total args subst_total subst_args factor factor_at permutes_product
  toProduct_at leftRank_lt rightRank_lt)
open GaussianPolynomialDeterminantTerms (subst_cell)
open RationalAlgebra (multiply_congr)
open RationalArgmin (subst_rationalEq)
open RationalDivision (rationalEq_of_eq rationalEq_trans multiply_zero_right multiply_zero_left)
open RationalFiberProjector (fibers rowSupport)
open RationalGaussianEmbedding (subst_scalarZero)
open RationalKroneckerProduct (liftPair_at kron_quo_lt lt_factor_right)
open RationalMatrixAlgebra (identityMat identityMat_off)
open RationalMatrixFamilies (supportedOn)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q p : PTm n}

namespace Regular

private theorem rem_at (i k : PTm n) :
    Γ ⊢[PRAAx] inst2 (rem (var 0) (var 1)) i k ≐ rem i k := by
  ipra_eval [rem]

private theorem quo_at (i k : PTm n) :
    Γ ⊢[PRAAx] inst2 (quo (var 0) (var 1)) i k ≐ quo i k := by
  ipra_eval [quo]

theorem liftLeft_fibers (A k d f : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p) :
    let R := Tuple.total p d f
    Γ ⊢[PRAAx] fibers (factor true) (rem (var 0) (var 1)) (liftLeft q p d f A k)
      (total q p d f) (k*R) (args q p d f) R := by
  dsimp only [fibers,rowSupport]
  ipra_enter [hi,hj,miss] with [hq,hp] using [subst_total,Simultaneous.subst_args,Tuple.subst_total,
    subst_liftLeft,subst_inst2,subst_rationalEq,subst_cell,subst_scalarZero]
  ipra_scope [i,j] sh Δ shifting [d,f,q,p]
  have e := factor_at (Γ := Δ) true q' p' d' f' i
  have bound := rightRank_lt hp hi
  have off := identityMat_off _ _ _ bound (div_mod_at (x := j) (lt_factor_right hj)).andE₂
    (.impI (miss.wk.impE (e.wk.eqTrans (Prf.hyp0.eqTrans (rem_at _ _).eqSymm))))
  refine rationalEq_trans (liftPair_at _ _ _ (permutes_product d' f' hq hp)
    (toProduct_at _ _ _ _ _) hi hj (leftRank_lt hq hi) bound) (rationalEq_of_eq ?_)
  exact (multiply_congr (.eqRefl _) off).eqTrans (multiply_zero_right _)

theorem liftRight_fibers (B k d f : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p) :
    let L := Tuple.total q d f
    Γ ⊢[PRAAx] fibers (factor false) (quo (var 0) (var 1)) (liftRight q p d f B k)
      (total q p d f) (L*k) (args q p d f) k := by
  dsimp only [fibers,rowSupport]
  ipra_enter [hi,hj,miss] with [hq,hp] using [subst_total,Simultaneous.subst_args,Tuple.subst_total,
    subst_liftRight,subst_inst2,subst_rationalEq,subst_cell,subst_scalarZero]
  ipra_scope [i,j] sh Δ shifting [d,f,q,p]
  have e := factor_at (Γ := Δ) false q' p' d' f' i
  have bound := leftRank_lt hq hi
  have off := identityMat_off _ _ _ bound (kron_quo_lt hj)
    (.impI (miss.wk.impE (e.wk.eqTrans (Prf.hyp0.eqTrans (quo_at _ _).eqSymm))))
  refine rationalEq_trans (liftPair_at _ _ _ (permutes_product d' f' hq hp)
    (toProduct_at _ _ _ _ _) hi hj bound (rightRank_lt hp hi)) (rationalEq_of_eq ?_)
  exact (multiply_congr off (.eqRefl _)).eqTrans (multiply_zero_left _)

end Regular

namespace ProjectionData

open Regular (liftLeft liftRight liftLeft_fibers liftRight_fibers ideal_complement_support)

theorem support_left (D : ProjectionData n) (A k d f : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p) :
    let N := total q p d f
    let u := args q p d f
    let K := D.fromSeeds (liftLeft q p d f A k) (k*Tuple.total p d f) N u
    Γ ⊢[PRAAx] supportedOn K.coeff (factor true) N K.coeffArg u zero :=
  ideal_complement_support true hq hp (liftLeft_fibers A k d f hq hp)

theorem support_right (D : ProjectionData n) (B k d f : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p) :
    let N := total q p d f
    let u := args q p d f
    let K := D.fromSeeds (liftRight q p d f B k) (Tuple.total q d f*k) N u
    Γ ⊢[PRAAx] supportedOn K.coeff (factor false) N K.coeffArg u zero :=
  ideal_complement_support false hq hp (liftRight_fibers B k d f hq hp)

#print axioms support_left
#print axioms support_right

end ProjectionData

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy
