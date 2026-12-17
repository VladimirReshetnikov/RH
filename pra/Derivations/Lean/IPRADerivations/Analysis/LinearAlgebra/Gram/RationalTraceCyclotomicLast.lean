import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceStrideHit
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTracePowerColumns

/-! # The last cyclotomic power cancels the reference row -/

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

theorem generator_shift (j : PTm n) (hs : Γ ⊢[PRAAx] le one s)
    (dim : Γ ⊢[PRAAx] h ≐ s*m) :
    Γ ⊢[PRAAx] matEq (power (shiftMatrix h s one) h j) (shiftMatrix h s j) h h := by
  ipra_binduct j using [subst_matEq,subst_power,subst_shiftMatrix]
  · ipra_rw [power_zero] using [subst_matEq]
    exact matEq_symm (shift_zero hs dim)
  · ipra_step [ih] with [hs,dim] using [subst_matEq,subst_power,subst_shiftMatrix]
    ipra_scope k sh Δ
    have e : Δ ⊢[PRAAx] one+k ≐ succ k := by ipra_ring
    ipra_rw [power_succ] using [subst_matEq]
    refine matEq_trans (matMul_congr_right _ _ _ _ ih)
      (matEq_trans (shift_product one k hs dim) (matEq_of_eq ?_))
    ipra_rw [e] using [subst_shiftMatrix]

def referenceCell (h s i : PTm n) :=
  cell (stdCol (h+s) h) (entry (refs h s) i) zero

ipra_subst referenceCell [subst_cell,subst_stdCol,subst_entry,RationalCyclotomic.subst_refs]

theorem last_power (hs : Γ ⊢[PRAAx] le one s) (dim : Γ ⊢[PRAAx] h ≐ s*m)
    (hh : Γ ⊢[PRAAx] lt one h) (hi : Γ ⊢[PRAAx] lt i h) :
    Γ ⊢[PRAAx] rationalEq (cell (power (entry (basis h s) one) h h) i zero)
      (subtract scalarZero (referenceCell h s i)) := by
  ipra_rw [basis_at s hh] using [subst_rationalEq,subst_cell,subst_power]
  have hz := lt_of_le_of_lt (zero_le _) hi
  have top : Γ ⊢[PRAAx] lt h (h+s) := by ipra_le! with [hs]
  have ext := lt_of_lt_of_le hi (le_add_right h s)
  have e := matEq_trans (colOfMat_congr_matEq (generator_shift h hs dim) hz) (shift_col h hs dim hz)
  ipra_rw [add_zero h] at e using [subst_matEq,RationalCyclotomic.subst_power]
  unfold RationalCyclotomic.power at e
  ipra_rw [(Division.div_mod_of_lt (cycle_pos h hs) top).andE₂] at e using
    [subst_matEq,RationalRowLookup.subst_image]
  refine rationalEq_trans (rationalEq_of_eq (colOfMat_at _ _ _ _ hi).eqSymm)
    (rationalEq_trans (matEq_at e hi (le_refl one)) (rationalEq_of_eq ?_))
  exact (coordinates_at _ _ hi (le_refl one)).eqTrans
    (subtract_congr (stdCol_off _ _ _ ext top (Common.ne_of_lt hi)) (.eqRefl _))

theorem initial_powers (hs : Γ ⊢[PRAAx] le one s) (dim : Γ ⊢[PRAAx] h ≐ s*m)
    (hi : Γ ⊢[PRAAx] lt i h) :
    Γ ⊢[PRAAx] rationalEq (cell (orbitSum (power (entry (basis h s) one) h s) h m) i zero)
      (referenceCell h s i) := by
  have top : Γ ⊢[PRAAx] lt h (h+s) := by ipra_le! with [hs]
  have ext := lt_of_lt_of_le hi (le_add_right h s)
  have fit := (representative (ref_valid hs dim) ext).andE₂.andE₁
  have e := ref_at ext
  have cols := generator_cyclic (basis_power hs dim)
  have d := dim.eqTrans (mul_comm s m)
  ipra_rcases eq_or_ne (rem i s) zero as eq | ne with [cols,d,e,fit,top,hs,hi]
  · exact rationalEq_trans (stride_multiple cols hs d hi eq)
      (rationalEq_of_eq (stdCol_diag _ _ _ fit top
        (e.eqTrans ((congrAdd (.eqRefl _) eq).eqTrans (add_zero _)))).eqSymm)
  have off := Prf.impI (ne.wk.impE (add_left_cancel
    (e.wk.eqSymm.eqTrans (Prf.hyp0.eqTrans (add_zero h).eqSymm))))
  exact rationalEq_trans (stride_miss cols hi hs (le_congr d (.eqRefl _) (le_refl h))
    (miss_remainder m hs ne)) (rationalEq_of_eq (stdCol_off _ _ _ fit top off).eqSymm)

#print axioms last_power
#print axioms initial_powers

end LeanProofs.IPRA.Analysis.RationalMetricGraph
