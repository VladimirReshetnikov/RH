import IPRADerivations.Analysis.LinearAlgebra.Local.RationalGlobalScale
import IPRADerivations.Analysis.RationalArithmetic.Representations.RationalPrimeFactors

/-! # Signed local costs after a scalar multiplication

A nonzero matrix has a finite minimum valuation. Scaling translates
that minimum, so the optimal clearing exponent changes by exactly
the opposite amount. A uniform cutoff for nonpositive costs also
covers empty and zero matrices. -/

set_option autoImplicit false
set_option maxHeartbeats 510000

namespace LeanProofs.IPRA.Analysis.RationalMatrixValuation

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.SequenceBounds (entry_le_code)
open GaussianPolynomialDeterminantTerms (cell)
open RationalDivision (rationalEq_of_eq)
open RationalLocalInversion (scaleMat scaleMat_at)
open RationalPrimeValuation (value nonzero value_multiply congr_value supportBound
  denominator_le denominator_outside)
open RationalPrimeValuationOrder (minValPivot_at zle_congr zle_antisymm zle_add zle_refl)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p c A m k i j : PTm n}

theorem pivot_nonpositive (m k : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (big : Γ ⊢[PRAAx] le (supportBound A) p) :
    Γ ⊢[PRAAx] zle (-value p (pivotEntry p A m k)) (ZT.ofNat zero) :=
  zle_congr (ZT.derive rfl) (denominator_outside hp
    (le_trans (entry_le_code _ _) (entry_le_code _ _)) big) (denominator_le _ _)

theorem optimalScale_nonpositive (m k : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (big : Γ ⊢[PRAAx] le (supportBound A) p) :
    Γ ⊢[PRAAx] zle (value p (optimalScale p A m k)) (ZT.ofNat zero) :=
  zle_congr (optimalScale_value A m k hp).andE₂.eqSymm (ZT.derive rfl)
    (pivot_nonpositive m k hp big)

theorem pivot_scaled (hp : Γ ⊢[PRAAx] prime p) (hc : Γ ⊢[PRAAx] nonzero c)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j k)
    (hn : Γ ⊢[PRAAx] nonzero (cell A i j)) :
    Γ ⊢[PRAAx] ZT.eq (value p (pivotEntry p (scaleMat c A m k) m k))
      (value p c + value p (pivotEntry p A m k)) := by
  let B := scaleMat c A m k
  have entry {x y : PTm n} (hx : Γ ⊢[PRAAx] lt x m) (hy : Γ ⊢[PRAAx] lt y k)
      (h : Γ ⊢[PRAAx] nonzero (cell A x y)) : Γ ⊢[PRAAx] nonzero (cell B x y) :=
    (congr_value p _ _ hp (value_multiply p _ _ hp hc h).andE₁
      (rationalEq_of_eq (scaleMat_at _ _ _ _ _ _ hx hy))).andE₁
  ipra_rcases minValPivot_at A p m k i j i j hi hj hn hi hj as ⟨hr,hs,ha,_⟩
  ipra_rcases minValPivot_at B p m k i j i j hi hj (entry hi hj hn) hi hj as ⟨hu,hv,hb,_⟩
  have a := entry hr hs ha
  have va := RationalPrimeFactors.values p _ _ _ hp a
    (rationalEq_of_eq (scaleMat_at c A m k _ _ hr hs))
  have vb := RationalPrimeFactors.values p _ _ _ hp hb
    (rationalEq_of_eq (scaleMat_at c A m k _ _ hu hv))
  exact zle_antisymm
    (zle_congr (ZT.derive rfl) va.andE₂.andE₂ ((cell_bound (pivot_bound p B m k) hr hs).impE a))
    (zle_congr (ZT.derive rfl) vb.andE₂.andE₂.eqSymm
      (zle_add (zle_refl _) ((cell_bound (pivot_bound p A m k) hu hv).impE vb.andE₂.andE₁)))

theorem optimalScale_scaled (hp : Γ ⊢[PRAAx] prime p) (hc : Γ ⊢[PRAAx] nonzero c)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j k)
    (hn : Γ ⊢[PRAAx] nonzero (cell A i j)) :
    Γ ⊢[PRAAx] ZT.eq (value p (optimalScale p (scaleMat c A m k) m k))
      (value p (optimalScale p A m k) - value p c) := by
  apply ZT.derive
  rw [ZT.toZ_eq (optimalScale_value _ _ _ hp).andE₂, ZT.toZ_sub,
    ZT.toZ_eq (optimalScale_value _ _ _ hp).andE₂, ZT.toZ_neg, ZT.toZ_neg,
    ZT.toZ_eq (pivot_scaled hp hc hi hj hn), ZT.toZ_add]
  ring

#print axioms pivot_nonpositive
#print axioms optimalScale_nonpositive
#print axioms pivot_scaled
#print axioms optimalScale_scaled

end LeanProofs.IPRA.Analysis.RationalMatrixValuation
