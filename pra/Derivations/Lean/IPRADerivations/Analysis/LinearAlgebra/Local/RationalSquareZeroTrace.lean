import IPRADerivations.Analysis.LinearAlgebra.Local.RationalSquareZeroDiagonal

/-! # Trace of a locally integral matrix with square zero modulo a prime -/

set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalMatrixValuation

open_ipra

open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalDivision (rationalEq_of_eq)
open RationalLocalSmith
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matTrace matTrace_congr_matEq matTrace_mul_cyclic)
open RationalPrimeSumFloor (atLeast floor_of_equal)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A D U V X Y p m : PTm n}

private theorem undo_left (A : PTm n)
    (e : Γ ⊢[PRAAx] matEq (matMul X U m m m) (identityMat m) m m) :
    Γ ⊢[PRAAx] matEq (matMul X (matMul U A m m m) m m m) A m m :=
  matEq_trans (matEq_symm (matMul_assoc _ _ _ _ _ _ _))
    (matEq_trans (matMul_congr_left _ _ _ _ e) (matMul_id_left _ _ _))

private theorem diagonal_coordinates
    (v : Γ ⊢[PRAAx] matEq (matMul V Y m m m) (identityMat m) m m)
    (d : Γ ⊢[PRAAx] matEq D (matMul (matMul U A m m m) V m m m) m m) (X : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul D (matMul Y X m m m) m m m)
      (matMul (matMul U A m m m) X m m m) m m := by
  refine matEq_trans (matEq_symm (matMul_assoc _ _ _ _ _ _ _)) (matMul_congr_left _ _ _ _ ?_)
  refine matEq_trans (matMul_congr_left _ _ _ _ d) (matEq_trans (matMul_assoc _ _ _ _ _ _ _) ?_)
  exact matEq_trans (matMul_congr_right _ _ _ _ v) (matMul_id_right _ _ _)

private theorem square_coordinates
    (u : Γ ⊢[PRAAx] matEq (matMul X U m m m) (identityMat m) m m)
    (d : Γ ⊢[PRAAx] matEq D (matMul (matMul U A m m m) V m m m) m m) :
    Γ ⊢[PRAAx] matEq (matMul (matMul (matMul U A m m m) X m m m) D m m m)
      (matMul (matMul U (matMul A A m m m) m m m) V m m m) m m := by
  refine matEq_trans (matMul_congr_right _ _ _ _ d)
    (matEq_trans (matEq_symm (matMul_assoc _ _ _ _ _ _ _)) (matMul_congr_left _ _ _ _ ?_))
  exact matEq_trans (matMul_assoc _ _ _ _ _ _ _) (matEq_trans
    (matMul_congr_right _ _ _ _ (undo_left A u)) (matMul_assoc _ _ _ _ _ _ _))

/-- Write D = U A V in local Smith form and W = V⁻¹ U⁻¹. Then DW is
similar to A and DWD = U A² V. Only the latter product needs to vanish. -/
theorem square_zero_trace (hp : Γ ⊢[PRAAx] prime p)
    (a : Γ ⊢[PRAAx] integralRect p A m m)
    (sq : Γ ⊢[PRAAx] bound p (matMul A A m m m) m m (ZT.ofNat one)) :
    Γ ⊢[PRAAx] atLeast p (ZT.ofNat one) (matTrace A m) := by
  have l := local_smith_unimodular_left _ _ _ _ hp a
  have r := local_smith_unimodular_right _ _ _ _ hp a
  have d := local_smith_factorization _ _ _ _ hp a
  have u := l.andE₂.andE₂.andE₂
  have c := diagonal_coordinates r.andE₂.andE₂.andE₁ d (smithLinv p A m m)
  have w := integralRect_matMul _ _ _ _ _ _ hp r.andE₂.andE₁ l.andE₂.andE₁
  have sq' := of_equal hp (square_coordinates u d)
    (integral_right hp (integral_left hp l.andE₁ sq) r.andE₁)
  have t := diagonal_trace hp (isDiagMat_smithS _ _ _ hp a) w
    (of_equal hp (matMul_congr_left _ _ _ _ c) sq')
  refine floor_of_equal _ _ _ _ hp (rationalEq_of_eq (Prf.eqSymm ?_)) t
  exact (matTrace_congr_matEq c).eqTrans ((matTrace_mul_cyclic _ _ _ _).eqTrans
    (matTrace_congr_matEq (undo_left A u)))

#print axioms square_zero_trace

end LeanProofs.IPRA.Analysis.RationalMatrixValuation
