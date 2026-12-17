import IPRADerivations.Analysis.LinearAlgebra.Local.RationalValuationProduct
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalIdempotentTrace

/-! # A p-adic contraction for a rational Sylvester equation -/

set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalMatrixValuation

open_ipra

open RationalArgmin (rationalEq subst_rationalEq)
open RationalBlockTriangular (zeroMat zeroMat_at subst_zeroMat)
open RationalDivision (rationalEq_trans)
open RationalGaussianEmbedding (scalarZero)
open RationalLocalSmith (nonzero_or_rationalEq_zero)
open RationalMatrixTraceAndProjectors (matSub subst_matSub)
open RationalPrimeValuation (value nonzero subst_value)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalDivision (rationalEq_of_eq)
open RationalMatrixAlgebra
open RationalPrimeSumFloor (atLeast subst_atLeast floor_of_equal)
open RationalPrimeValuationOrder

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B m k r i j p : PTm n} {s t : ZT n}

variable {D : PTm n}

private theorem swap_scalar (h : Γ ⊢[PRAAx] atLeast p (s+t) A) :
    Γ ⊢[PRAAx] atLeast p (t+s) A := by
  refine atLeast_congr_bound ?_ h
  apply ZT.derive
  simp only [ZT.toZ_add]
  ring

theorem swap_bounds (a : Γ ⊢[PRAAx] bound p A m k (s+t)) :
    Γ ⊢[PRAAx] bound p A m k (t+s) := by
  unfold bound boundRow
  ipra_enter [hi,hj] with [a] using [subst_atLeast,subst_cell,subst_bound]
  exact swap_scalar (cell_bound a hi hj)

theorem no_gain {φ : Fm PTm n} (e : Γ ⊢[PRAAx] zle (s+ZT.ofNat one) s) :
    Γ ⊢[PRAAx] φ := by
  apply lt_irrefl (s.pos+s.neg)
  change Γ ⊢[PRAAx] le (s.pos+one+s.neg) (s.pos+(s.neg+zero)) at e
  exact le_congr (by ipra_ring) (by ipra_ring) e

def improves (p D m k : PTm n) :=
  let v := value p (cell D (minValPivotRow D p m k) (minValPivotCol D p m k))
  bound p D m k v ⟶ bound p D m k (v + ZT.ofNat one)

ipra_subst improves [subst_value,subst_cell,subst_minValPivotRow,subst_minValPivotCol,subst_bound]

theorem impossible_gain {φ : Fm PTm n} (gain : Γ ⊢[PRAAx] improves p D m k)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j k)
    (nz : Γ ⊢[PRAAx] nonzero (cell D i j)) : Γ ⊢[PRAAx] φ := by
  let x := minValPivotRow D p m k
  let y := minValPivotCol D p m k
  let v := value p (cell D x y)
  have pivot := minValPivot_spec D p m k i j hi hj nz
  have low : Γ ⊢[PRAAx] bound p D m k v := by
    unfold bound boundRow v x y
    ipra_enter [hr,hc] with [hi,hj,nz] using [subst_cell,subst_value,subst_atLeast,
      RationalPrimeValuation.subst_nonzero,subst_minValPivotRow,subst_minValPivotCol]
    ipra_scope [r,c] sh _
    exact (minValPivot_at _ (sh p) _ _ _ _ r c hi hj nz hr hc).andE₂.andE₂.andE₂
  have higher := cell_bound (gain.impE low) pivot.andE₁ pivot.andE₂.andE₁
  exact no_gain (higher.impE pivot.andE₂.andE₂.andE₁)

theorem zero_of_gain (gain : Γ ⊢[PRAAx] improves p D m k) :
    Γ ⊢[PRAAx] matEq D (zeroMat m k) m k := by
  unfold matEq matEqRow
  ipra_enter [hi,hj] with [gain] using [subst_improves,subst_cell,subst_zeroMat,subst_rationalEq]
  ipra_scope [i,j] sh _
  ipra_rcases nonzero_or_rationalEq_zero (cell (sh D) i j) as nz | z with [gain,hi,hj]
  · exact impossible_gain gain hi hj nz
  · exact rationalEq_trans z (rationalEq_of_eq (zeroMat_at _ _ _ _ hi hj).eqSymm)

theorem sylvester_gain (hp : Γ ⊢[PRAAx] prime p)
    (a : Γ ⊢[PRAAx] bound p A m m (ZT.ofNat one))
    (b : Γ ⊢[PRAAx] bound p B k k (ZT.ofNat one))
    (eq : Γ ⊢[PRAAx] matEq D (matSub (matMul A D m m k) (matMul D B m k k) m k) m k) :
    Γ ⊢[PRAAx] improves p D m k := by
  refine .impI ?_
  exact of_equal hp.wk eq.wk
    (difference hp.wk (swap_bounds (product hp.wk a.wk .hyp0)) (product hp.wk .hyp0 b.wk))

theorem min_contradiction {φ : Fm PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (a : Γ ⊢[PRAAx] bound p A m m (ZT.ofNat one))
    (b : Γ ⊢[PRAAx] bound p B k k (ZT.ofNat one))
    (eq : Γ ⊢[PRAAx] matEq D (matSub (matMul A D m m k) (matMul D B m k k) m k) m k)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j k)
    (nz : Γ ⊢[PRAAx] nonzero (cell D i j)) : Γ ⊢[PRAAx] φ :=
  impossible_gain (sylvester_gain hp a b eq) hi hj nz

/-- If both coefficients vanish modulo p, X = AX − XB has only the zero solution.
The entries of X need no integrality hypothesis. -/
theorem contraction (hp : Γ ⊢[PRAAx] prime p)
    (a : Γ ⊢[PRAAx] bound p A m m (ZT.ofNat one))
    (b : Γ ⊢[PRAAx] bound p B k k (ZT.ofNat one))
    (eq : Γ ⊢[PRAAx] matEq D (matSub (matMul A D m m k) (matMul D B m k k) m k) m k) :
    Γ ⊢[PRAAx] matEq D (zeroMat m k) m k := by
  exact zero_of_gain (sylvester_gain hp a b eq)

#print axioms zero_of_gain
#print axioms contraction

end LeanProofs.IPRA.Analysis.RationalMatrixValuation
