import IPRADerivations.Analysis.LinearAlgebra.Local.RationalMatrixAlgebra
import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalPrimeIntegralSum
import IPRADerivations.Core.CertificateTactics

/-! # Prime integrality by row and column scaling

Give each row and column a rational multiplier. A nonzero entry
must offset the sum of their valuations. There is no condition on
a zero entry or on the reducedness of the input codes. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.Analysis.RationalDiagonalMatrix

open_ipra


open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.Table (cell subst_cell)
open RationalAlgebra (multiply_congr)
open RationalArithmetic (multiply multiply_guard)
open RationalDeterminantPrimeIntegral (integral integralMatrix integralRow subst_integral)
open RationalDivision (multiply_zero_left multiply_zero_right)
open RationalMatrixAlgebra (matMul_cell_single integral_congr)
open RationalMatrixProductDeterminant (product subst_product)
open RationalPrimeIntegralSum (integral_of_nonnegative)
open RationalPrimeValuation (value nonzero value_multiply nonzero_left nonzero_right subst_value subst_nonzero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem scaled_cell (S A T m i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (product (product (diagonal S m) A m) (diagonal T m) m) i j ≐
      multiply (multiply (entry S i) (cell A i j)) (entry T j) := by
  have row : Γ ⊢[PRAAx] cell (product (diagonal S m) A m) i j ≐
      multiply (entry S i) (cell A i j) := by
    refine (matMul_cell_single (A := diagonal S m) (B := A) hi hj hi ?_).eqTrans
      (multiply_congr (diagonal_diag S m i i hi hi (.eqRefl i)) (.eqRefl _))
    ipra_enter [hk, hne] with [hi] using [subst_diagonal]
    exact (multiply_congr (diagonal_off _ _ _ _ hi hk (Order.ne_symm hne)) (.eqRefl _)).eqTrans
      (multiply_zero_left _)
  refine (matMul_cell_single (A := product (diagonal S m) A m) (B := diagonal T m)
    hi hj hj ?_).eqTrans (multiply_congr row (diagonal_diag T m j j hj hj (.eqRefl j)))
  ipra_enter [hk, hne] with [hj] using [subst_diagonal]
  exact (multiply_congr (.eqRefl _) (diagonal_off _ _ _ _ hk hj hne)).eqTrans
    (multiply_zero_right _)

theorem integral_of_entry_floor {p a x b : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] nonzero x ⟶ zle (-(value p a + value p b)) (value p x)) :
    Γ ⊢[PRAAx] integral p (multiply (multiply a x) b) := by
  refine integral_of_nonnegative _ _ hp (multiply_guard _ _) ?_
  ipra_enter [haxb] with [hp,h]
  have hax := nonzero_left haxb
  have hx := nonzero_right hax
  have vax := value_multiply p a x hp (nonzero_left hax) hx
  have vaxb := value_multiply p (multiply a x) b hp hax (nonzero_right haxb)
  ipra_zle zsl (h.impE hx) with ZT.toZ_eq vaxb.andE₂ + ZT.toZ_eq vax.andE₂

def rowFloors (p S A T m i : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift m) ⟶
    let x := cell (Syn.shift A) (Syn.shift i) (var 0)
    let l := entry (Syn.shift S) (Syn.shift i)
    let r := entry (Syn.shift T) (var 0)
    nonzero x ⟶ zle (-(value (Syn.shift p) l + value (Syn.shift p) r)) (value (Syn.shift p) x))
ipra_subst rowFloors [subst_nonzero,subst_cell,subst_entry,ZT.subst_zle,ZT.subst_neg,
  ZT.subst_add,subst_value]

def entryFloors (p S A T m : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift m) ⟶
    rowFloors (Syn.shift p) (Syn.shift S) (Syn.shift A) (Syn.shift T) (Syn.shift m) (var 0))
ipra_subst entryFloors [subst_rowFloors]

theorem integral_scaled_cell {p S A T m i j : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (h : Γ ⊢[PRAAx] entryFloors p S A T m)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] integral p (cell (product (product (diagonal S m) A m) (diagonal T m) m) i j) := by
  refine integral_congr (.eqRefl p) (scaled_cell S A T m i j hi hj).eqSymm
    (integral_of_entry_floor hp ?_)
  ipra_elim h at i with [hi] using [entryFloors,subst_rowFloors] at j with [hj] using
    [rowFloors,subst_nonzero,subst_cell,subst_entry,ZT.subst_zle,ZT.subst_neg,ZT.subst_add,subst_value]

theorem scaled_integral {p S A T m : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] entryFloors p S A T m) :
    Γ ⊢[PRAAx] integralMatrix p (product (product (diagonal S m) A m) (diagonal T m) m) m := by
  unfold integralMatrix integralRow
  ipra_enter [hi,hj] with [hp,h] using [AnalyticNumberTheory.Fermat.subst_prime,
    subst_entryFloors,subst_diagonal,subst_product,subst_integral,subst_cell]
  exact integral_scaled_cell hp h hi hj

#print axioms scaled_cell
#print axioms integral_of_entry_floor
#print axioms integral_scaled_cell
#print axioms scaled_integral

end LeanProofs.IPRA.Analysis.RationalDiagonalMatrix
