import IPRADerivations.Analysis.LinearAlgebra.Local.RationalOptimalScale
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.DenominatorExponent

/-! # One rational scale for all primes of a matrix

The valuation of the scale at each prime is exactly the signed
local cost whenever the matrix has a nonzero entry. The code of the
matrix bounds the numerators and denominators even at totalized
indices, so the product has a primitive recursive cutoff. -/

set_option autoImplicit false
set_option maxHeartbeats 300000

namespace LeanProofs.IPRA.Analysis.RationalMatrixValuation

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.SequenceBounds (entry_le_code)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open RationalLocalInversion (scaleMat subst_scaleMat scaleMat_at)
open RationalMatrixAlgebra (integralRect integralRectRow integral_congr)
open RationalPrimeValuation
open RationalPrimeValuationOrder (minValPivot_at zle_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p i j : PTm n} (A m k : PTm n)

private def exponents : ZT 2 :=
  let v := var 1
  denominatorExponent (var 0) (pivotEntry (var 0) (fstT v) (fstT (sndT v)) (sndT (sndT v)))

def globalScale := prescribed exponents (pairT A (pairT m k)) (supportBound A)

ipra_subst globalScale [subst_prescribed,subst_supportBound]

theorem globalScale_nonzero : Γ ⊢[PRAAx] nonzero (globalScale A m k) :=
  prescribed_nonzero _ _ _

theorem globalScale_value (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] ZT.eq (value p (globalScale A m k)) (denominatorExponent p (pivotEntry p A m k)) := by
  ipra_cases lt_or_le p (supportBound A) as [inside,outside] with [hp]
  · have h := prescribed_at exponents (pairT A (pairT m k)) _ hp inside
    simp only [exponents,subst_denominatorExponent,subst_pivotEntry,subst_fstT,subst_sndT,
      Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one] at h
    ipra_rw [fst_pair,snd_pair,fst_pair,snd_pair] at h using [ZT.eq,subst_denominatorExponent,subst_pivotEntry]
    exact h
  · have small : le (supportBound A) p :: Γ ⊢[PRAAx] le (pivotEntry p A m k) A :=
      le_trans (entry_le_code _ _) (entry_le_code _ _)
    exact ZT.derive ((ZT.toZ_eq (prescribed_outside exponents (pairT A (pairT m k)) _ hp outside)).trans
      (ZT.toZ_eq (denominator_outside hp small outside)).symm)

theorem globalScale_bound (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] zle (-value p (pivotEntry p A m k)) (value p (globalScale A m k)) :=
  zle_congr (ZT.derive rfl) (globalScale_value A m k hp).eqSymm (denominator_le _ _)

theorem globalScale_exact (hp : Γ ⊢[PRAAx] prime p) (hi : Γ ⊢[PRAAx] lt i m)
    (hj : Γ ⊢[PRAAx] lt j k) (nz : Γ ⊢[PRAAx] nonzero (cell A i j)) :
    Γ ⊢[PRAAx] ZT.eq (value p (globalScale A m k)) (value p (optimalScale p A m k)) := by
  have h := (minValPivot_at A p m k i j i j hi hj nz hi hj).andE₂.andE₂.andE₁
  apply ZT.derive
  rw [ZT.toZ_eq (globalScale_value A m k hp),ZT.toZ_eq (optimalScale_value A m k hp).andE₂]
  exact (ZT.toZ_eq (denominator_exact p h)).symm

theorem integral_globalScale (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] integralRect p (scaleMat (globalScale A m k) A m k) m k := by
  unfold integralRect integralRectRow
  ipra_enter [hi,hj] with [hp] using [subst_prime,subst_scaleMat,subst_globalScale,subst_cell,
    RationalDeterminantPrimeIntegral.subst_integral]
  ipra_scope [i,j] sh Δ shifting [A,m,k,p]
  have h := cell_bound (pivot_bound p' A' m' k') hi hj
  have cost := globalScale_bound A' m' k' hp
  have nz := globalScale_nonzero (Γ := Δ) A' m' k'
  refine integral_congr (.eqRefl _) (scaleMat_at _ _ _ _ _ _ hi hj).eqSymm ?_
  refine RationalPrimeIntegralSum.integral_of_nonnegative _ _ hp (RationalArithmetic.multiply_guard _ _) ?_
  ipra_enter [hit]
  have live := (RationalPrimeFactors.factors _ _ hit).andE₂
  have eq := value_multiply _ _ _ hp.wk nz.wk live
  refine zle_congr (ZT.derive rfl) eq.andE₂.eqSymm ?_
  have mid := RationalPrimeValuationOrder.zle_add cost.wk (h.wk.impE live)
  exact zle_congr (ZT.derive (by
    rw [ZT.toZ_add,ZT.toZ_neg]
    simp only [ZT.toZ_ofNat,Q.mk_zero,map_zero]
    exact neg_add_cancel _)) (ZT.derive rfl) mid

#print axioms integral_globalScale
#print axioms globalScale_nonzero
#print axioms globalScale_value
#print axioms globalScale_bound
#print axioms globalScale_exact

end LeanProofs.IPRA.Analysis.RationalMatrixValuation
