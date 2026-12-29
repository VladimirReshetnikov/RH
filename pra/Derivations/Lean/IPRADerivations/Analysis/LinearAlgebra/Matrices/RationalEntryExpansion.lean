import IPRADerivations.Analysis.LinearAlgebra.Local.RationalBlockTriangular
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalKroneckerProduct
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixScaling

/-! # Expanding a rectangular rational matrix one entry at a time

A prefix keeps the entries before a given row-major position.
Advancing the cutoff adds a single matrix unit scaled by the
corresponding entry of the original matrix. -/

set_option autoImplicit false
set_option maxHeartbeats 240000
set_option maxRecDepth 4800

namespace LeanProofs.IPRA.Analysis.RationalEntryExpansion

open_ipra
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table subst_table)
open RationalAlgebra (add_congr multiply_congr)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalArithmetic (add multiply subst_add subst_multiply)
open RationalBlockTriangular (zeroMat subst_zeroMat zeroMat_at matAdd subst_matAdd matAdd_at)
open RationalDeterminantPrimeIntegral (integral)
open RationalDivision (rationalEq_of_eq rationalEq_symm rationalEq_trans rationalEq_add_zero_left
  rationalEq_add_zero_right multiply_zero_right rationalEq_multiply_one_right)
open RationalGaussianEmbedding (scalarZero scalarOne subst_scalarZero subst_scalarOne)
open RationalKroneckerProduct (kron_lt_mul kron_quo_lt lt_factor_right)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat scaleMat_at subst_scaleMat)

variable {n : ℕ} {Γ : List (Fm PTm n)} {X m t i p r c : PTm n}

private def prefixBody : PTm 3 :=
  let j := fstT (sndT (var 2)) * var 0 + var 1
  condVal (isLt j (sndT (sndT (var 2)))) (cell (fstT (var 2)) (var 0) (var 1)) scalarZero

private def unitBody : PTm 3 :=
  let j := fstT (var 2) * var 0 + var 1
  condVal (isEq j (sndT (var 2))) scalarOne scalarZero

def prefixAt (X m t i : PTm n) := table prefixBody m t (pairT X (pairT t i))
def unitAt (m t i : PTm n) := table unitBody m t (pairT t i)
def value (X t i : PTm n) := cell X (quo i t) (rem i t)

ipra_subst prefixAt [subst_table,subst_pairT]
ipra_subst unitAt [subst_table,subst_pairT]
ipra_subst value [subst_cell,quo,rem,subst_ap2]

theorem prefix_entry (X i : PTm n) (hr : Γ ⊢[PRAAx] lt r m) (hc : Γ ⊢[PRAAx] lt c t) :
    Γ ⊢[PRAAx] cell (prefixAt X m t i) r c ≐
      condVal (isLt (t*r+c) i) (cell X r c) scalarZero := by
  ipra_table hr hc [prefixBody,subst_condVal,subst_isLt,subst_cell,subst_scalarZero,
    PTm.subst_mul,PTm.subst_add]

theorem unit_entry (i : PTm n) (hr : Γ ⊢[PRAAx] lt r m) (hc : Γ ⊢[PRAAx] lt c t) :
    Γ ⊢[PRAAx] cell (unitAt m t i) r c ≐ condVal (isEq (t*r+c) i) scalarOne scalarZero := by
  ipra_table hr hc [unitBody,subst_condVal,subst_isEq,subst_scalarOne,subst_scalarZero,
    PTm.subst_mul,PTm.subst_add]

theorem integral_value (hx : Γ ⊢[PRAAx] integralRect p X m t) (hi : Γ ⊢[PRAAx] lt i (m*t)) :
    Γ ⊢[PRAAx] integral p (value X t i) :=
  integralRect_at hx (kron_quo_lt hi) (div_mod_at (x := i) (lt_factor_right hi)).andE₂

theorem prefix_zero (X m t : PTm n) :
    Γ ⊢[PRAAx] matEq (prefixAt X m t zero) (zeroMat m t) m t := by
  unfold matEq matEqRow
  ipra_enter [hr,hc] using [subst_cell,subst_rationalEq,subst_prefixAt,subst_zeroMat]
  exact rationalEq_of_eq ((prefix_entry _ zero hr hc).eqTrans
    ((condVal_zero (isLt_of_le (zero_le _))).eqTrans (zeroMat_at _ _ _ _ hr hc).eqSymm))

theorem prefix_full (X m t : PTm n) :
    Γ ⊢[PRAAx] matEq (prefixAt X m t (m*t)) X m t := by
  unfold matEq matEqRow
  ipra_enter [hr,hc] using [subst_cell,subst_rationalEq,subst_prefixAt]
  exact rationalEq_of_eq ((prefix_entry _ _ hr hc).eqTrans (condVal_one (isLt_of_lt (kron_lt_mul hr hc))))

private theorem scalar_step {j x v : PTm n} (hit : Γ ⊢[PRAAx] (j ≐ i) ⟶ (v ≐ x)) :
    Γ ⊢[PRAAx] rationalEq (condVal (isLt j (succ i)) x scalarZero)
      (add (condVal (isLt j i) x scalarZero) (multiply v (condVal (isEq j i) scalarOne scalarZero))) := by
  ipra_rcases lt_or_le j i as early | late with [hit]
  · have a := isLt_of_lt (lt_of_lt_of_le early (le_succ_self i))
    have b := isLt_of_lt early
    have e := isEq_of_ne (Common.ne_of_lt early)
    exact RationalArgmin.rationalEq_congr
      (condVal_one a).eqSymm (add_congr (condVal_one b)
        ((multiply_congr (.eqRefl v) (condVal_zero e)).eqTrans (multiply_zero_right v))).eqSymm
      (rationalEq_symm (rationalEq_add_zero_right x))
  ipra_rcases lt_or_eq_of_le late as later | same with [hit,late]
  · have a := isLt_of_le (a := j) (b := succ i) later
    have e := isEq_of_ne (Order.ne_symm (Common.ne_of_lt later))
    exact RationalArgmin.rationalEq_congr
      (condVal_zero a).eqSymm (add_congr (condVal_zero (isLt_of_le late))
        ((multiply_congr (.eqRefl v) (condVal_zero e)).eqTrans (multiply_zero_right v))).eqSymm
      (rationalEq_symm (rationalEq_add_zero_right scalarZero))
  have within := Order.lt_succ_of_le (le_congr same (.eqRefl i) (le_refl i))
  exact RationalArgmin.rationalEq_congr (condVal_one (isLt_of_lt within)).eqSymm
    (add_congr (condVal_zero (isLt_of_le late)) (multiply_congr (hit.impE same.eqSymm)
      (condVal_one (isEq_of_eq same.eqSymm)))).eqSymm
    (rationalEq_symm (rationalEq_trans (rationalEq_add_zero_left _) (rationalEq_multiply_one_right x)))

private theorem step_entry (X : PTm n) (hi : Γ ⊢[PRAAx] lt i (m*t))
    (hr : Γ ⊢[PRAAx] lt r m) (hc : Γ ⊢[PRAAx] lt c t) :
    Γ ⊢[PRAAx] rationalEq (cell (prefixAt X m t (succ i)) r c)
      (cell (matAdd (prefixAt X m t i) (scaleMat (value X t i) (unitAt m t i) m t) m t) r c) := by
  let v := value X t i
  have e := (scaleMat_at v (unitAt m t i) m t r c hr hc).eqTrans
    (multiply_congr (.eqRefl v) (unit_entry i hr hc))
  refine rationalEq_of_lookups (prefix_entry X (succ i) hr hc)
    ((matAdd_at _ _ m t r c hr hc).eqTrans (add_congr (prefix_entry X i hr hc) e)) (scalar_step ?_)
  ipra_enter [same] with [hi,hc]
  have qr := div_mod_unique_at (lt_factor_right hi) same.eqSymm hc
  exact cell_congr (.eqRefl X) qr.andE₁ qr.andE₂

theorem prefix_succ (X : PTm n) (hi : Γ ⊢[PRAAx] lt i (m*t)) :
    Γ ⊢[PRAAx] matEq (prefixAt X m t (succ i))
      (matAdd (prefixAt X m t i) (scaleMat (value X t i) (unitAt m t i) m t) m t) m t := by
  unfold matEq matEqRow
  ipra_enter [hr,hc] with [hi] using [subst_cell,subst_rationalEq,subst_prefixAt,
    subst_matAdd,subst_scaleMat,subst_value,subst_unitAt]
  exact step_entry _ hi hr hc

#print axioms prefix_entry
#print axioms unit_entry
#print axioms integral_value
#print axioms prefix_zero
#print axioms prefix_full
#print axioms prefix_succ

end LeanProofs.IPRA.Analysis.RationalEntryExpansion
