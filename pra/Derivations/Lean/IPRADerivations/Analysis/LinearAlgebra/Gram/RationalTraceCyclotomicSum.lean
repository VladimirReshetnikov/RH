import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceCyclotomicLast

/-! # The exact geometric sum in a prime-power cyclotomic table -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph

open_ipra


open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalBlockTriangular (zeroMat zeroMat_at matAdd_at)
open RationalCyclicAction (power subst_power power_zero power_succ power_mul orbitSum subst_orbitSum
  orbit_succ)
open RationalDivision (rationalEq_of_eq rationalEq_trans rationalEq_symm rationalEq_recode
  subtract subtract_congr add_rationalEq_congr add_subtract_cancel_left)
open RationalGaussianEmbedding (scalarZero)
open RationalMatrixAlgebra
open RationalRowLookup (coordinates_at representative)
open RationalStarAlgebraTraceForm (stdCol subst_stdCol stdCol_off stdCol_diag colOfMat_at
  colOfMat_congr_matEq)
open RationalCyclotomic (basis subst_basis basis_at basis_power shiftMatrix subst_shiftMatrix
  shift_product shift_zero shift_col cycle_pos refs ref_valid ref_at)

variable {n : ℕ} {Γ : List (Fm PTm n)} {h s m i : PTm n}

open RationalBlockTriangular (subst_zeroMat)
open RationalMatrixValuation (regular_orbit regular_power)
open RationalStarAlgebraTraceForm (inRegAlg matMul_stdCol colOfMat subst_colOfMat
  regRep_zero regRep_congr_matEq)
open private lt_one_eq_zero from
  IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalStarAlgebraTraceForm

theorem cyclotomic_sum_cell (hs : Γ ⊢[PRAAx] le one s) (dim : Γ ⊢[PRAAx] h ≐ s*m)
    (hh : Γ ⊢[PRAAx] lt one h) (hi : Γ ⊢[PRAAx] lt i h) :
    Γ ⊢[PRAAx] rationalEq (cell (orbitSum (power (entry (basis h s) one) h s) h (succ m)) i zero)
      scalarZero := by
  have hz := lt_of_le_of_lt (zero_le _) hi
  have last := power_mul (Γ := Γ) (entry (basis h s) one) h s m
  ipra_rw [(dim.eqTrans (mul_comm s m)).eqSymm] at last using [subst_power,subst_matEq]
  have top := rationalEq_trans (matEq_at last hi hz) (last_power hs dim hh hi)
  ipra_rw [orbit_succ] using [subst_rationalEq,subst_cell]
  exact rationalEq_trans (rationalEq_of_eq ((matAdd_at _ _ _ _ _ _ hi hz).eqTrans
    ((add_rationalEq_congr (initial_powers hs dim hi) top).eqTrans (add_subtract_cancel_left _ _))))
    (rationalEq_recode _)

theorem regular_zero {E M : PTm n} (hh : Γ ⊢[PRAAx] le one h)
    (reg : Γ ⊢[PRAAx] inRegAlg E (stdCol h zero) h M)
    (col : Γ ⊢[PRAAx] matEq (colOfMat M zero h) (zeroMat h one) h one) :
    Γ ⊢[PRAAx] matEq M (zeroMat h h) h h :=
  matEq_trans reg (matEq_trans (regRep_congr_matEq (matEq_trans
    (matMul_stdCol _ _ _ _ hh) col)) (regRep_zero _ _))

theorem cyclotomic_sum (hs : Γ ⊢[PRAAx] le one s) (dim : Γ ⊢[PRAAx] h ≐ s*m)
    (hh : Γ ⊢[PRAAx] lt one h) :
    Γ ⊢[PRAAx] matEq (orbitSum (power (entry (basis h s) one) h s) h (succ m)) (zeroMat h h) h h := by
  have pos := le_trans Common.one_le_two hh
  have alg := (RationalCyclotomic.algebra pos hs dim).andE₁
  have reg := regular_orbit (succ m) alg (regular_power s alg (regular_entry alg hh))
  apply regular_zero pos reg
  unfold matEq matEqRow
  ipra_enter [hi,hj] with [hs,dim,hh] using [subst_matEq,subst_rationalEq,subst_cell,subst_colOfMat,
    subst_zeroMat,subst_orbitSum,subst_power,subst_entry,subst_basis]
  ipra_rw [lt_one_eq_zero hj] using [subst_rationalEq,subst_cell]
  exact rationalEq_trans (rationalEq_of_eq (colOfMat_at _ _ _ _ hi))
    (rationalEq_trans (cyclotomic_sum_cell hs dim hh hi)
      (rationalEq_of_eq (zeroMat_at _ _ _ _ hi (le_refl one)).eqSymm))

#print axioms regular_zero
#print axioms cyclotomic_sum

end LeanProofs.IPRA.Analysis.RationalMetricGraph
