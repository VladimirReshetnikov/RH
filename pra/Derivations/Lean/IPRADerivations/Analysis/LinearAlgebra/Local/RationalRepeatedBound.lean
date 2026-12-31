import IPRADerivations.Core.SignedShift
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalTensorValuation
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalStarAlgebraTraceForm

/-! # Valuation bounds on repeated and partitioned matrices

The valuation of a rectangle is bounded below precisely when every
square block satisfies the same bound. Repeating two factors on the
diagonal preserves a bound on their product.
-/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 19000

namespace LeanProofs.IPRA.Analysis.RationalMatrixValuation

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.InductTactics (ztShift ztShift_subst_up ztShift_subst_inst)
open GaussianPolynomialDeterminantTerms (subst_cell)
open RationalBlockSchur (blk blk_at subst_blk)
open RationalDivision (rationalEq_of_eq)
open RationalKroneckerProduct (kron_quo_lt matMul_matKron)
open RationalMatrixAlgebra
open RationalPrimeSumFloor (subst_atLeast floor_of_equal)
open RationalStarAlgebraTraceForm (blockMetric)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p X U V h i j T A : PTm n} {s : ZT n}

def blockBounds (p X U V h : PTm n) (s : ZT n) :=
  let t := fun a : PTm n => Syn.shift (Syn.shift a)
  Fm.all (lt (var 0) (Syn.shift U) ⟶ Fm.all (lt (var 0) (t V) ⟶
    bound (t p) (blk (t X) (var 1) (var 0) (t h)) (t h) (t h) (ztShift (ztShift s))))

ipra_subst blockBounds [subst_bound,subst_blk,ztShift_subst_up,subst_up_shift]

theorem blockBounds_at (blocks : Γ ⊢[PRAAx] blockBounds p X U V h s)
    (hi : Γ ⊢[PRAAx] lt i U) (hj : Γ ⊢[PRAAx] lt j V) :
    Γ ⊢[PRAAx] bound p (blk X i j h) h h s := by
  ipra_elim blocks at i with [hi] using
    [blockBounds,subst_bound,subst_blk,ztShift_subst_up,ztShift_subst_inst,subst_up_shift]
    at j with [hj] using [subst_bound,subst_blk,ztShift_subst_inst]

theorem blockBounds_of_bound (hp : Γ ⊢[PRAAx] prime p)
    (b : Γ ⊢[PRAAx] bound p X (U*h) (V*h) s) : Γ ⊢[PRAAx] blockBounds p X U V h s := by
  unfold blockBounds
  ipra_enter [hi,hj] with [hp,b] using [subst_prime,subst_bound,subst_blk,ztShift_subst_up]
  exact block_bound hp b hi hj

theorem recover_block_bound (hp : Γ ⊢[PRAAx] prime p) (hh : Γ ⊢[PRAAx] le one h)
    (blocks : Γ ⊢[PRAAx] blockBounds p X U V h s) :
    Γ ⊢[PRAAx] bound p X (U*h) (V*h) s := by
  unfold bound boundRow
  ipra_enter [hr,hc] with [hp,hh,blocks] using [subst_prime,subst_blockBounds,subst_atLeast,subst_cell]
  ipra_scope [r,c] _ _ shifting [X]
  have part := blockBounds_at blocks (kron_quo_lt hr) (kron_quo_lt hc)
  have dr := div_mod_at (x := r) (Common.pos_of_one_le hh)
  have dc := div_mod_at (x := c) (Common.pos_of_one_le hh)
  have ri := dr.andE₁.eqTrans (congrAdd (mul_comm _ _) (.eqRefl _))
  have cj := dc.andE₁.eqTrans (congrAdd (mul_comm _ _) (.eqRefl _))
  refine floor_of_equal _ _ _ _ hp ?_ (cell_bound part dr.andE₂ dc.andE₂)
  exact rationalEq_of_eq ((cell_congr (.eqRefl X') ri cj).eqTrans
    (blk_at _ _ _ _ _ _ dr.andE₂ dc.andE₂).eqSymm)

theorem repeated_bound (U : PTm n) (hp : Γ ⊢[PRAAx] prime p) (_hh : Γ ⊢[PRAAx] le one h)
    (b : Γ ⊢[PRAAx] bound p (matMul T A h h h) h h s) :
    Γ ⊢[PRAAx] bound p (matMul (blockMetric T U h) (blockMetric A U h) (U*h) (U*h) (U*h))
      (U*h) (U*h) s := by
  have id := integralRect_identityMat p U hp
  exact of_equal hp (matMul_matKron (identityMat U) T (identityMat U) A U U U h h h)
    (tensor_integral_left hp (integralRect_matMul _ _ _ _ _ _ hp id id) b)

#print axioms subst_blockBounds
#print axioms blockBounds_at
#print axioms blockBounds_of_bound
#print axioms recover_block_bound
#print axioms repeated_bound

end LeanProofs.IPRA.Analysis.RationalMatrixValuation
