import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalClearing

/-! # A signed determinant bound from a local lattice

For nonsingular C it suffices to clear A C in any lattice basis.
The determinant of the clearing map A pays once, even if A is not
integral in the original coordinates. The canonical row clearing
matrix gives the bound in terms of the Smith clearing cost. -/

set_option autoImplicit false
set_option maxHeartbeats 480000

namespace LeanProofs.IPRA.Analysis.RationalLocalClearing

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalArgmin (rationalEq)
open RationalArithmetic (multiply)
open RationalDeterminantPrimeFloor (integral_nonnegative)
open RationalDivision (rationalEq_trans)
open RationalMatrixAlgebra
open RationalPrimeValuation (nonzero value value_multiply congr_value)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p A C k T U : PTm n}

private theorem integral_det_floor {B : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (ha : Γ ⊢[PRAAx] nonzero (determinant A k)) (hc : Γ ⊢[PRAAx] nonzero (determinant C k))
    (eq : Γ ⊢[PRAAx] rationalEq (determinant B k) (multiply (determinant A k) (determinant C k)))
    (int : Γ ⊢[PRAAx] integralRect p B k k) :
    Γ ⊢[PRAAx] zle (ZT.ofNat zero) (value p (determinant A k) + value p (determinant C k)) := by
  have x := value_multiply p _ _ hp ha hc
  have y := congr_value p _ _ hp x.andE₁ eq
  have h := integral_nonnegative p B k hp (integralMatrix_of_integralRect int)
  ipra_zle zsl h with -ZT.toZ_eq y.andE₂ - ZT.toZ_eq x.andE₂

theorem det_floor_of_conjugate (hp : Γ ⊢[PRAAx] prime p)
    (ha : Γ ⊢[PRAAx] nonzero (determinant A k)) (hc : Γ ⊢[PRAAx] nonzero (determinant C k))
    (inv : Γ ⊢[PRAAx] matEq (matMul T U k k k) (identityMat k) k k)
    (int : Γ ⊢[PRAAx] integralRect p (matMul (matMul T (matMul A C k k k) k k k) U k k k) k k) :
    Γ ⊢[PRAAx] zle (ZT.ofNat zero) (value p (determinant A k) + value p (determinant C k)) :=
  integral_det_floor hp ha hc (rationalEq_trans (determinant_conj_inv T U _ k inv)
    (determinant_matMul A C k)) int

theorem det_floor_of_left (hp : Γ ⊢[PRAAx] prime p)
    (ha : Γ ⊢[PRAAx] nonzero (determinant A k)) (hc : Γ ⊢[PRAAx] nonzero (determinant C k))
    (int : Γ ⊢[PRAAx] integralRect p (matMul A C k k k) k k) :
    Γ ⊢[PRAAx] zle (ZT.ofNat zero) (value p (determinant A k) + value p (determinant C k)) :=
  integral_det_floor hp ha hc (determinant_matMul A C k) int

theorem det_floor (hp : Γ ⊢[PRAAx] prime p) (hc : Γ ⊢[PRAAx] nonzero (determinant C k)) :
    Γ ⊢[PRAAx] zle (-ZT.ofNat (clearCost p C k k)) (value p (determinant C k)) := by
  have d := rowClearMat_det_val p C k k hp
  have h := det_floor_of_left hp d.andE₁ hc (rowClearMat_clears p C k k hp)
  ipra_zle zsl h with -ZT.toZ_eq d.andE₂

#print axioms det_floor_of_conjugate
#print axioms det_floor_of_left
#print axioms det_floor

end LeanProofs.IPRA.Analysis.RationalLocalClearing
