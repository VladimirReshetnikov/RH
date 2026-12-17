import IPRADerivations.Analysis.LinearAlgebra.Local.RationalValuationProduct
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalClearing

/-! # Trace divisibility in diagonal coordinates -/

set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalMatrixValuation

open_ipra

open RationalArithmetic (multiply)
open RationalDivision (multiply_rationalEq_congr rationalEq_refl rationalEq_symm)
open RationalPrimeValuation (value_multiply)
open RationalLocalClearing (isRectDiagMat subst_isRectDiagMat matMul_rectDiag_left_lt
  matMul_rectDiag_right_lt)
open RationalMatrixTraceAndProjectors (matTrace diagSumBody inst2_diagSumBody)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalDivision (rationalEq_of_eq)
open RationalMatrixAlgebra
open RationalPrimeSumFloor (atLeast subst_atLeast floor_of_equal)
open RationalPrimeValuationOrder

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B m k r i j p : PTm n} {s t : ZT n}

theorem positive_of_double (h : Γ ⊢[PRAAx] zle (ZT.ofNat one) (s+s)) :
    Γ ⊢[PRAAx] zle (ZT.ofNat one) s := by
  change Γ ⊢[PRAAx] le (one+(s.neg+s.neg)) (s.pos+s.pos+zero) at h
  change Γ ⊢[PRAAx] le (one+s.neg) (s.pos+zero)
  ipra_cases (lt_or_le s.neg s.pos) as [pos,nonpos] with [h]
  · exact le_congr (by ipra_ring) (by ipra_ring) pos
  · apply lt_irrefl (s.neg+s.neg)
    exact le_trans (le_congr (by ipra_ring) (by ipra_ring) h)
      (Common.add_le_add nonpos nonpos)

theorem of_square (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] atLeast p (ZT.ofNat one) (multiply A A)) :
    Γ ⊢[PRAAx] atLeast p (ZT.ofNat one) A := by
  refine .impI ?_
  have v := value_multiply p A A hp.wk Prf.hyp0 Prf.hyp0
  exact positive_of_double (zle_congr (ZT.derive rfl) v.andE₂ (h.wk.impE v.andE₁))

theorem diagonal_factor (hp : Γ ⊢[PRAAx] prime p)
    (d : Γ ⊢[PRAAx] isRectDiagMat A m m) (w : Γ ⊢[PRAAx] integralRect p B m m)
    (sq : Γ ⊢[PRAAx] bound p (matMul (matMul A B m m m) A m m m) m m (ZT.ofNat one))
    (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] atLeast p (ZT.ofNat one) (cell (matMul A B m m m) i i) := by
  let x := cell (matMul A B m m m) i i
  have mul := matMul_rectDiag_left_lt A B m m m i i d hi hi hi
  have sqi := matMul_rectDiag_right_lt (matMul A B m m m) A m m m i i d hi hi hi
  have h := floor_of_equal _ _ _ _ hp (rationalEq_symm sqi) (cell_bound sq hi hi)
  have hw := atLeast_zero_of_integral hp (integralRect_at w hi hi)
  refine of_square hp (floor_of_equal _ _ _ _ hp ?_ (atLeast_congr_bound ?_ (atLeast_multiply hp h hw)))
  · exact rationalEq_of_eq ((multiply_rationalEq_congr (rationalEq_refl x) mul).eqTrans
      (RationalAlgebra.multiply_associative _ _ _).eqSymm)
  · unfold ZT.eq
    ipra_ring

theorem diagonal_trace (hp : Γ ⊢[PRAAx] prime p)
    (d : Γ ⊢[PRAAx] isRectDiagMat A m m) (w : Γ ⊢[PRAAx] integralRect p B m m)
    (sq : Γ ⊢[PRAAx] bound p (matMul (matMul A B m m m) A m m m) m m (ZT.ofNat one)) :
    Γ ⊢[PRAAx] atLeast p (ZT.ofNat one) (matTrace (matMul A B m m m) m) := by
  refine RationalPrimeSumFloor.sum_floor diagSumBody _ _ _ _ hp ?_
  simp only [inst2_diagSumBody]
  ipra_enter [hi] with [hp,d,w,sq] using [subst_prime,subst_isRectDiagMat,subst_integralRect,
    subst_bound,subst_matMul,subst_atLeast,subst_cell]
  exact diagonal_factor hp d w sq hi

#print axioms of_square
#print axioms diagonal_trace

end LeanProofs.IPRA.Analysis.RationalMatrixValuation
