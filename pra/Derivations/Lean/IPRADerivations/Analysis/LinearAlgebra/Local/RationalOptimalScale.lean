import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalInversion
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalMatrixValuation

/-! # A single local multiplier for a rectangular rational matrix

The least valuation of a nonzero entry determines the optimal signed
cost. This allows a negative cost when every entry is a multiple of
the prime. The computed multiplier also clears empty and zero matrices,
where there is no least cost. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMatrixValuation

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalDeterminantPrimeIntegral (subst_integral)
open RationalLocalInversion (scaleMat scaleMat_at subst_scaleMat)
open RationalMatrixAlgebra (integral_congr integralRect integralRectRow integralRect_at)
open RationalPrimeSumFloor (atLeast subst_atLeast scale_iff)
open RationalPrimeValuation (nonzero value ratio value_ratio value_multiply subst_ratio subst_value)
open RationalPrimeValuationOrder (minValPivotRow minValPivotCol subst_minValPivotRow
  subst_minValPivotCol minValPivot_at atLeast_zero_of_integral)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p A m k i j b : PTm n}

def pivotEntry (p A m k : PTm n) := cell A (minValPivotRow A p m k) (minValPivotCol A p m k)

def optimalScale (p A m k : PTm n) :=
  let v := value p (pivotEntry p A m k)
  ratio p v.neg v.pos

ipra_subst pivotEntry [subst_cell,subst_minValPivotRow,subst_minValPivotCol]
ipra_subst optimalScale [subst_value,subst_ratio]

theorem pivot_bound (p A m k : PTm n) :
    Γ ⊢[PRAAx] bound p A m k (value p (pivotEntry p A m k)) := by
  unfold bound boundRow
  ipra_enter [hi,hj] using [subst_value,subst_pivotEntry,subst_atLeast,subst_cell]
  ipra_scope [i,j] sh _
  refine .impI ?_
  have t := minValPivot_at (sh A) (sh p) _ _ i j i j hi.wk hj.wk Prf.hyp0 hi.wk hj.wk
  exact t.andE₂.andE₂.andE₂.impE .hyp0

theorem optimalScale_value (A m k : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] nonzero (optimalScale p A m k) ⋏
      ZT.eq (value p (optimalScale p A m k)) (-(value p (pivotEntry p A m k))) :=
  value_ratio _ _ _ hp

theorem integral_optimalScale (A m k : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] integralRect p (scaleMat (optimalScale p A m k) A m k) m k := by
  unfold integralRect integralRectRow
  ipra_enter [hi,hj] with [hp] using [subst_prime,subst_scaleMat,subst_optimalScale,
    subst_cell,subst_integral]
  ipra_scope [i,j] sh _
  have low := cell_bound (pivot_bound (sh p) (sh A) _ _) hi hj
  exact integral_congr (.eqRefl _) (scaleMat_at _ _ _ _ i j hi hj).eqSymm
    ((scale_iff _ _ _ hp).iffMp low)

theorem optimalScale_minimal (hp : Γ ⊢[PRAAx] prime p)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j k)
    (nz : Γ ⊢[PRAAx] nonzero (cell A i j)) (hb : Γ ⊢[PRAAx] nonzero b)
    (src : Γ ⊢[PRAAx] integralRect p (scaleMat b A m k) m k) :
    Γ ⊢[PRAAx] zle (value p (optimalScale p A m k)) (value p b) := by
  have t := minValPivot_at A p m k i j i j hi hj nz hi hj
  have c := integral_congr (.eqRefl p) (scaleMat_at _ _ _ _ _ _ t.andE₁ t.andE₂.andE₁)
    (integralRect_at src t.andE₁ t.andE₂.andE₁)
  have v := value_multiply p b (pivotEntry p A m k) hp hb t.andE₂.andE₂.andE₁
  have pos := (atLeast_zero_of_integral hp c).impE v.andE₁
  have w := optimalScale_value A m k hp
  have low := RationalPrimeValuationOrder.zle_congr (ZT.derive rfl) v.andE₂ pos
  refine RationalPrimeValuationOrder.zle_congr w.andE₂.eqSymm (ZT.derive rfl) ?_
  ipra_zle zsl low

#print axioms integral_optimalScale
#print axioms optimalScale_minimal

end LeanProofs.IPRA.Analysis.RationalMatrixValuation
