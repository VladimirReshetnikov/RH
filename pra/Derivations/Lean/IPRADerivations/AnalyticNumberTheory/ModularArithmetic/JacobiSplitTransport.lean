import IPRADerivations.Analysis.LinearAlgebra.Local.RationalEigenrowTransport
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.JacobiDualTable

/-! # Transporting normalized split rows

At a unit label transport the eigenvalue and the value on the
distinguished column. At all other labels the row is divisible
by q, which persists under right multiplication by J. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.Jacobi

open_ipra
open Primes (prime)
open Fermat (subst_prime)
open LeanProofs.IPRA.Analysis
open RationalLevelPrefix (nextRow subst_nextRow)
open RationalLocalModuleLength (peDivRect_congr_matEq peDivRect_matMul_right)
open RationalMatrixAlgebra
open RationalMatrixValuation

variable {n : ℕ} {Γ : List (Fm PTm n)} {q h M T C J X v m d H i : PTm n}

theorem normalized_unit (rows : Γ ⊢[PRAAx] splitRows q h M T m H)
    (norm : Γ ⊢[PRAAx] normalized q M H X m)
    (hi : Γ ⊢[PRAAx] lt i M) (unit : Γ ⊢[PRAAx] gcd i M ≐ one) :
    Γ ⊢[PRAAx] unitEigenrow q one T X m (nextRow H i m) (pw (primitiveSeed q) (h*i)) := by
  have row := (split_at rows hi).andE₁.impE unit
  exact .andI row.andE₁ (.andI row.andE₂ (normalized_at norm hi unit))

theorem transport_rows (hq : Γ ⊢[PRAAx] prime q)
    (ij : Γ ⊢[PRAAx] integralRect q J m d)
    (law : Γ ⊢[PRAAx] matEq (matMul T J m m d) (matMul J C m d d) m d)
    (read : Γ ⊢[PRAAx] matEq (matMul J v m d one) X m one)
    (rows : Γ ⊢[PRAAx] splitRows q h M T m H) (norm : Γ ⊢[PRAAx] normalized q M H X m) :
    Γ ⊢[PRAAx] splitRows q h M C d (matMul H J M m d) ⋏ normalized q M (matMul H J M m d) v d := by
  refine .andI ?_ ?_
  · unfold splitRows
    ipra_enter [hi] with [hq,ij,law,read,rows,norm] using
      [subst_prime,subst_integralRect,subst_matEq,subst_matMul,subst_splitRow,subst_nextRow,
        subst_splitRows,subst_normalized]
    refine .andI (.impI ?_) (.impI ?_)
    · have e := unitEigenrow_product_row hq.wk hi.wk ij.wk law.wk read.wk
        (normalized_unit rows.wk norm.wk hi.wk .hyp0)
      exact .andI e.andE₁ e.andE₂.andE₁
    · have off := (split_at rows hi).andE₂
      exact peDivRect_congr_matEq hq.wk (matEq_symm (nextRow_mul _ _ _ _ hi.wk))
        (peDivRect_matMul_right hq.wk (off.wk.impE .hyp0) ij.wk)
  · unfold normalized
    ipra_enter [hi,unit] with [hq,ij,law,read,rows,norm] using
      [subst_prime,subst_integralRect,subst_matEq,subst_matMul,subst_splitRows,subst_normalized,
        ↓Gcd.subst_gcd,subst_modAt,subst_nextRow,subst_identityMat]
    exact (unitEigenrow_product_row hq hi ij law read
      (normalized_unit rows norm hi unit)).andE₂.andE₂

#print axioms normalized_unit
#print axioms transport_rows

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.Jacobi
