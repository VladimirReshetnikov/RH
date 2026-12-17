import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceStrideMiss

/-! # The nonzero entries in a sum of equally spaced powers -/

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

theorem stride_hit_step (cols : Γ ⊢[PRAAx] cyclicColumns U h) (hs : Γ ⊢[PRAAx] le one s)
    (hj : Γ ⊢[PRAAx] lt (j*s) h) (hk : Γ ⊢[PRAAx] lt k (succ j))
    (ih : Γ ⊢[PRAAx] lt k j ⟶
      rationalEq (cell (orbitSum (power U h s) h j) (k*s) zero) scalarOne) :
    Γ ⊢[PRAAx] rationalEq (cell (orbitSum (power U h s) h (succ j)) (k*s) zero) scalarOne := by
  ipra_rw [orbit_succ] using [subst_rationalEq,subst_cell]
  ipra_rcases Order.lt_succ_cases hk as low | eq with [cols,hs,hj,ih]
  · have small := Order.mul_lt_mul_right hs low
    have hi := lt_of_le_of_lt (le_of_lt small) hj
    have off := rationalEq_trans (stride_column cols hi hj)
      (rationalEq_of_eq (stdCol_off _ _ _ hi hj (Common.ne_of_lt small)))
    exact rationalEq_trans (matEq_at (matAdd_comm _ _ _ _) hi (lt_of_le_of_lt (zero_le _) hi))
      (leading_add hi off (ih.impE low))
  · ipra_rw [eq] using [subst_rationalEq,subst_cell]
    exact leading_add hj (stride_miss cols hj hs (le_of_lt hj) (miss_before hs))
      (rationalEq_trans (stride_column cols hj hj)
        (rationalEq_of_eq (stdCol_diag _ _ _ hj hj (.eqRefl _))))

theorem stride_hit (cols : Γ ⊢[PRAAx] cyclicColumns U h) (hs : Γ ⊢[PRAAx] le one s)
    (cap : Γ ⊢[PRAAx] le (m*s) h) :
    Γ ⊢[PRAAx] lt k m ⟶ rationalEq (cell (orbitSum (power U h s) h m) (k*s) zero) scalarOne := by
  ipra_binduct_upto m using [subst_rationalEq,subst_cell,subst_orbitSum,subst_power,subst_scalarOne]
  · exact .impI (lt_irrefl zero _ (lt_of_le_of_lt (zero_le k) Prf.hyp0))
  · ipra_step [ih,hj] with [cols,hs,cap] using [subst_cyclicColumns,subst_rationalEq,
      subst_cell,subst_orbitSum,subst_power,subst_scalarOne]
    have fit := lt_of_lt_of_le (Order.mul_lt_mul_right hs hj) cap
    exact .impI (stride_hit_step cols.wk hs.wk fit.wk .hyp0 ih.wk)

theorem stride_multiple (cols : Γ ⊢[PRAAx] cyclicColumns U h) (hs : Γ ⊢[PRAAx] le one s)
    (dim : Γ ⊢[PRAAx] h ≐ m*s) (hi : Γ ⊢[PRAAx] lt i h)
    (hit : Γ ⊢[PRAAx] rem i s ≐ zero) :
    Γ ⊢[PRAAx] rationalEq (cell (orbitSum (power U h s) h m) i zero) scalarOne := by
  have pos := Common.pos_of_one_le hs
  have q := Division.quo_lt_of_lt_mul pos (lt_congr (.eqRefl _) (dim.eqTrans (mul_comm m s)) hi)
  have e := (div_mod_at (x := i) pos).andE₁.eqTrans
    ((congrAdd (.eqRefl _) hit).eqTrans ((add_zero _).eqTrans (mul_comm s (quo i s))))
  ipra_rw [e] using [subst_rationalEq,subst_cell]
  exact (stride_hit cols hs (le_congr dim (.eqRefl _) (le_refl h))).impE q

#print axioms stride_hit
#print axioms stride_multiple

end LeanProofs.IPRA.Analysis.RationalMetricGraph
