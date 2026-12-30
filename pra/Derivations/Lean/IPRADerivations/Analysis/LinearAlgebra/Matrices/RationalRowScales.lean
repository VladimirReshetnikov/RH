import IPRADerivations.Analysis.LinearAlgebra.Local.RationalMatrixAlgebra
import IPRADerivations.Analysis.LinearAlgebra.Determinants.SpecialMatrices.RationalDiagonalDeterminant

/-! # Signed prime scalings from the least valuation in each row

Scan each row for a nonzero entry of least valuation and multiply the row
by the inverse prime power. This extracts common prime factors as well as
clearing denominators. On a zero row the scale is still nonzero and the
valuation bound is vacuous. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.Analysis.RationalDiagonalMatrix

open_ipra


open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence
  sequence_decode)
open LeanProofs.IPRA.Foundations.Table (cell subst_cell)
open RationalAlgebra (multiply_congr)
open RationalArithmetic (multiply)
open RationalDeterminantPrimeIntegral (integral integralMatrix integralRow subst_integral)
open RationalDiagonalDeterminant (diagonalValuation diagonal_determinant_valuation)
open RationalDivision (multiply_zero_left)
open RationalMatrixAlgebra (matMul_cell_single integral_congr)
open RationalMatrixProductDeterminant (product subst_product)
open RationalPrimeSumFloor (atLeast scale_iff)
open RationalPrimeValuation (nonzero subst_nonzero nonzero_congr ratio subst_ratio value
  subst_value value_ratio value_eq_congr)
open RationalPrimeValuationOrder (minValScan subst_minValScan minValScan_nonzero minValScan_min)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def rowPivot (p A m i : PTm n) :=
  cell A i (minValScan factorBody p m (entry A i))

ipra_subst rowPivot [subst_cell,subst_minValScan,subst_entry]

theorem rowPivot_bound (p A m i j : PTm n) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] atLeast p (value p (rowPivot p A m i)) (cell A i j) := by
  refine .impI ?_
  let Δ := nonzero (cell A i j) :: Γ
  have nz : Δ ⊢[PRAAx] nonzero (inst2 factorBody j (entry A i)) := by
    rw [factor_body_at]
    exact Prf.hyp0
  have live := minValScan_nonzero factorBody p m (entry A i) j hj.wk nz
  have low := minValScan_min factorBody p m (entry A i) j live hj.wk nz
  simp only [factor_body_at] at low
  exact low

def rowMultiplier (p A m i : PTm n) :=
  let v := value p (rowPivot p A m i)
  ratio p v.neg v.pos

ipra_subst rowMultiplier [subst_ratio,subst_value,subst_rowPivot]

private def multiplierBody : PTm 2 :=
  rowMultiplier (fstT (var 1)) (fstT (sndT (var 1))) (sndT (sndT (var 1))) (var 0)

def rowScales (p A m : PTm n) :=
  sequence multiplierBody m (pairT p (pairT A m))

ipra_subst rowScales [subst_sequence,subst_pairT]

theorem rowScales_at (p A m i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] entry (rowScales p A m) i ≐ rowMultiplier p A m i := by
  refine (sequence_decode (x := pairT p (pairT A m)) multiplierBody hi).eqTrans ?_
  ipra_eval [multiplierBody,subst_rowMultiplier]

theorem rowScales_value (p A m i : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] nonzero (entry (rowScales p A m) i) ⋏
      ZT.eq (value p (entry (rowScales p A m) i)) (-(value p (rowPivot p A m i))) := by
  have read := rowScales_at p A m i hi
  have h : Γ ⊢[PRAAx] nonzero (rowMultiplier p A m i) ⋏
      ZT.eq (value p (rowMultiplier p A m i)) (-(value p (rowPivot p A m i))) :=
    value_ratio _ _ _ hp
  exact .andI (nonzero_congr read.eqSymm h.andE₁)
    (ZT.eq_trans (value_eq_congr (.eqRefl p) read) h.andE₂)

theorem rowScales_nonzero (p A m : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] nonzeroEntries (rowScales p A m) m := by
  unfold nonzeroEntries
  ipra_enter [hi] with [hp] using [subst_prime,subst_nonzero,subst_entry,subst_rowScales]
  ipra_scope i sh _
  exact (rowScales_value (sh p) (sh A) (sh m) i hp hi).andE₁

theorem rowScales_cell (p A m i j : PTm n) (hi : Γ ⊢[PRAAx] lt i m)
    (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (product (diagonal (rowScales p A m) m) A m) i j ≐
      multiply (rowMultiplier p A m i) (cell A i j) := by
  let S := rowScales p A m
  have diag := (diagonal_diag S m i i hi hi (.eqRefl i)).eqTrans (rowScales_at p A m i hi)
  refine (matMul_cell_single (A := diagonal S m) (B := A) hi hj hi ?_).eqTrans
    (multiply_congr diag (.eqRefl _))
  ipra_enter [hk,hne] with [hi] using [subst_diagonal]
  exact (multiply_congr (diagonal_off _ _ _ _ hi hk (Order.ne_symm hne)) (.eqRefl _)).eqTrans
    (multiply_zero_left _)

theorem rowScales_integral_cell (p A m i j : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] integral p (cell (product (diagonal (rowScales p A m) m) A m) i j) :=
  integral_congr (.eqRefl p) (rowScales_cell p A m i j hi hj).eqSymm
    ((scale_iff p (cell A i j) (value p (rowPivot p A m i)) hp).iffMp
      (rowPivot_bound p A m i j hj))

theorem rowScales_integral (p A m : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] integralMatrix p (product (diagonal (rowScales p A m) m) A m) m := by
  unfold integralMatrix integralRow
  ipra_enter [hi,hj] with [hp] using [subst_prime,subst_rowScales,subst_diagonal,
    subst_product,subst_integral,subst_cell]
  ipra_scope [i,j] sh _
  exact rowScales_integral_cell (sh p) (sh A) (sh m) i j hp hi hj

theorem rowScales_spec (p A m : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    let S := rowScales p A m
    let D := diagonal S m
    Γ ⊢[PRAAx] nonzero (determinant D m) ⋏
      ZT.eq (value p (determinant D m)) (diagonalValuation p S m) ⋏
      integralMatrix p (product D A m) m := by
  intro S D
  have h := diagonal_determinant_valuation p S m hp (rowScales_nonzero p A m hp)
  exact .andI h.andE₁ (.andI h.andE₂ (rowScales_integral p A m hp))

#print axioms rowPivot_bound
#print axioms rowScales_at
#print axioms rowScales_value
#print axioms rowScales_nonzero
#print axioms rowScales_cell
#print axioms rowScales_integral_cell
#print axioms rowScales_integral
#print axioms rowScales_spec

end LeanProofs.IPRA.Analysis.RationalDiagonalMatrix
