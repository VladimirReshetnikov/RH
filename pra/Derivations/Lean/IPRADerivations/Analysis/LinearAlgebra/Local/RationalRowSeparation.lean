import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLevelPrefix
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalExceptional
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalLattice
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrecisionCongruence
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrimeDivisibility

/-! # Detecting prime-power divisibility by a family of rows

Suppose R is locally integral and RH is the identity modulo p.
The local inverse of I + (RH − I) lets us recover divisibility of A
by any power of p from divisibility of the individual rows of HA. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.Analysis.RationalMatrixValuation

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalBlockMatrices (subMat_at)
open RationalBlockTriangular (matAdd_comm)
open RationalDivision (rationalEq_of_eq)
open RationalLevelPrefix (nextRow subst_nextRow)
open RationalLocalExceptional (pDivRect nearId_add_unimodular)
open RationalLocalLattice (matMul_row_slice)
open RationalLocalModuleLength (peDivRect subst_peDivRect peDivRect_congr_matEq peDivRect_at
  peDivRect_integral peDivRect_matMul_left)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub matAdd_sub_cancel wellFormedRect_matSub)
open RationalPrimeSumFloor (subst_atLeast floor_of_equal)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p e R H A B N m r i j : PTm n}

def rowsDivisible (p e H A N m r : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    peDivRect (Syn.shift p) (Syn.shift e)
      (matMul (nextRow (Syn.shift H) (var 0) (Syn.shift m)) (Syn.shift A) one
        (Syn.shift m) (Syn.shift r)) one (Syn.shift r))

ipra_subst rowsDivisible [subst_peDivRect,subst_matMul,subst_nextRow,Syn.subst_shift,Syn.shift_subst]

theorem rowsDivisible_at (h : Γ ⊢[PRAAx] rowsDivisible p e H A N m r)
    (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] peDivRect p e (matMul (nextRow H i m) A one m r) one r := by
  ipra_elim h at i with [hi] using [rowsDivisible,subst_peDivRect,subst_matMul,subst_nextRow]

theorem nextRow_mul (H A m r : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] matEq (matMul (nextRow H i m) A one m r)
      (nextRow (matMul H A N m r) i r) one r :=
  matMul_row_slice H A i one N m r (le_congr (succ_eq_add_one i) (.eqRefl N) hi)

private theorem row_cell (B i : PTm n) (hj : Γ ⊢[PRAAx] lt j r) :
    Γ ⊢[PRAAx] cell (nextRow B i r) zero j ≐ cell B i j :=
  (subMat_at B i zero one r zero j (zero_lt_succ zero) hj).eqTrans
    (cell_congr (.eqRefl _) (add_zero _) (zero_add _))

theorem divisible_of_rows (hp : Γ ⊢[PRAAx] prime p)
    (rows : Γ ⊢[PRAAx] rowsDivisible p e H A N m r) :
    Γ ⊢[PRAAx] peDivRect p e (matMul H A N m r) N r := by
  refine divide_integral hp ?_
  unfold bound boundRow
  ipra_enter [hi,hj] with [hp,rows] using
    [subst_prime,subst_rowsDivisible,subst_matMul,subst_cell,subst_atLeast]
  have sl := peDivRect_congr_matEq hp (matEq_symm (nextRow_mul _ _ _ _ hi))
    (rowsDivisible_at rows hi)
  exact floor_of_equal _ _ _ _ hp (rationalEq_of_eq (row_cell _ _ hj).eqSymm)
    (peDivRect_at hp sl (zero_lt_succ zero) hj)

/-- A square factor congruent to the identity modulo p can be cancelled
at every precision, even if the remaining factor has denominators. -/
theorem cancel_mod_identity (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] modAt p one B (identityMat m) m m)
    (prod : Γ ⊢[PRAAx] peDivRect p e (matMul B A m m r) m r) :
    Γ ⊢[PRAAx] peDivRect p e A m r := by
  let E := matSub B (identityMat m) m m
  have small : Γ ⊢[PRAAx] bound p E m m (ZT.ofNat one) := h
  have div : Γ ⊢[PRAAx] pDivRect p E m m := by
    refine .andI (peDivRect_integral hp (wellFormedRect_matSub _ _ _ _)
      (divide_integral hp small)) ?_
    ipra_enter [hi,hj] with [small] using [subst_bound,subst_atLeast,subst_cell]
    exact cell_bound small hi hj
  have unit := nearId_add_unimodular p E m hp div
  have eq := matEq_trans (matAdd_comm (Γ := Γ) (identityMat m) E m m)
    (matAdd_sub_cancel B (identityMat m) m m)
  have lifted := peDivRect_congr_matEq hp (matMul_congr_left A m m r eq) prod
  refine peDivRect_congr_matEq hp (matEq_symm ?_)
    (peDivRect_matMul_left hp unit.andE₂.andE₁ lifted)
  exact matEq_trans (matEq_symm (matMul_assoc _ _ _ _ _ _ _))
    (matEq_trans (matMul_congr_left A m m r unit.andE₂.andE₂.andE₂) (matMul_id_left A m r))

theorem separate_rows (hp : Γ ⊢[PRAAx] prime p)
    (hR : Γ ⊢[PRAAx] integralRect p R m N)
    (inv : Γ ⊢[PRAAx] modAt p one (matMul R H m N m) (identityMat m) m m)
    (rows : Γ ⊢[PRAAx] rowsDivisible p e H A N m r) :
    Γ ⊢[PRAAx] peDivRect p e A m r :=
  cancel_mod_identity hp inv (peDivRect_congr_matEq hp (matMul_assoc R H A m N m r)
    (peDivRect_matMul_left hp hR (divisible_of_rows hp rows)))

#print axioms subst_rowsDivisible
#print axioms rowsDivisible_at
#print axioms nextRow_mul
#print axioms divisible_of_rows
#print axioms cancel_mod_identity
#print axioms separate_rows

end LeanProofs.IPRA.Analysis.RationalMatrixValuation
