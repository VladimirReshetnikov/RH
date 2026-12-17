import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceOrbitUnit

/-! # Zeros in the first column of a sum of equally spaced powers -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph

open_ipra


open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalBlockTriangular (zeroMat_at matAdd_comm)
open RationalCyclicAction (power subst_power power_mul orbitSum subst_orbitSum orbit_zero orbit_succ)
open RationalDivision (rationalEq_of_eq rationalEq_trans)
open RationalGaussianEmbedding (scalarZero scalarOne subst_scalarZero subst_scalarOne)
open RationalMatrixAlgebra
open RationalStarAlgebraTraceForm (stdCol_diag stdCol_off)

variable {n : ℕ} {Γ : List (Fm PTm n)} {U h s i j m k : PTm n}

def misses (s m i : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶ neg (Syn.shift i ≐ var 0 * Syn.shift s))

ipra_subst misses [RationalMatrixAlgebra.subst_up_shift]

theorem stride_column (cols : Γ ⊢[PRAAx] cyclicColumns U h) (hi : Γ ⊢[PRAAx] lt i h)
    (hj : Γ ⊢[PRAAx] lt (j*s) h) :
    Γ ⊢[PRAAx] rationalEq (cell (power (power U h s) h j) i zero)
      (cell (RationalStarAlgebraTraceForm.stdCol h (j*s)) i zero) :=
  rationalEq_trans (matEq_at (power_mul _ _ _ _) hi (lt_of_le_of_lt (zero_le _) hi))
    (column_power cols hi hj)

theorem missed_at (miss : Γ ⊢[PRAAx] misses s m i) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] neg (i ≐ j*s) := by
  ipra_elim miss at j with [hj] using [misses]

theorem stride_miss (cols : Γ ⊢[PRAAx] cyclicColumns U h) (hi : Γ ⊢[PRAAx] lt i h)
    (hs : Γ ⊢[PRAAx] le one s) (cap : Γ ⊢[PRAAx] le (m*s) h)
    (miss : Γ ⊢[PRAAx] misses s m i) :
    Γ ⊢[PRAAx] rationalEq (cell (orbitSum (power U h s) h m) i zero) scalarZero := by
  ipra_binduct_upto m using [subst_rationalEq,subst_cell,subst_orbitSum,subst_power,subst_scalarZero]
  · ipra_rw [orbit_zero] using [subst_rationalEq,subst_cell]
    exact rationalEq_of_eq (zeroMat_at _ _ _ _ hi (lt_of_le_of_lt (zero_le _) hi))
  · ipra_step [ih,hj] with [cols,hi,hs,cap,miss] using [subst_cyclicColumns,subst_misses,subst_rationalEq,
      subst_cell,subst_orbitSum,subst_power,subst_scalarZero]
    have ne := missed_at miss hj
    have low := lt_of_lt_of_le (Order.mul_lt_mul_right hs hj) cap
    ipra_rw [orbit_succ] using [subst_rationalEq,subst_cell]
    exact leading_add hi ih (rationalEq_trans (stride_column cols hi low)
      (rationalEq_of_eq (stdCol_off _ _ _ hi low ne)))

theorem miss_before (hs : Γ ⊢[PRAAx] le one s) : Γ ⊢[PRAAx] misses s k (k*s) := by
  unfold misses
  ipra_enter [hj,eq] with [hs]
  exact (Common.ne_of_lt (Order.mul_lt_mul_right hs hj)).impE eq.eqSymm

theorem miss_remainder (m : PTm n) (hs : Γ ⊢[PRAAx] le one s)
    (ne : Γ ⊢[PRAAx] neg (rem i s ≐ zero)) : Γ ⊢[PRAAx] misses s m i := by
  unfold misses
  ipra_enter [hj,eq] with [hs,ne] using [subst_ap2]
  ipra_scope j sh _
  have e := eq.eqTrans ((mul_comm j (sh s)).eqTrans (add_zero _).eqSymm)
  exact ne.impE (div_mod_unique_at (Common.pos_of_one_le hs) e hs).andE₂

#print axioms stride_miss
#print axioms miss_remainder

end LeanProofs.IPRA.Analysis.RationalMetricGraph
