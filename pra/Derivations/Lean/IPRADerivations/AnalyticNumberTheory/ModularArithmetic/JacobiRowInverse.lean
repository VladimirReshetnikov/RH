import IPRADerivations.Analysis.LinearAlgebra.Local.RationalApproximateInverse
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.JacobiDualTable

/-! # An explicit left inverse for normalized split rows

Only the first m unit rows are used. The inverse is integral at q and
its left inverse identity holds exactly over the rationals. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.Jacobi

open_ipra
open Primes (prime)
open Totient (phi)
open ReducedResidues (labels subst_labels labels_valid)
open LeanProofs.IPRA.Analysis
open RationalIntegralBlocks (integerRect)
open RationalMatrixAlgebra
open RationalMatrixValuation (rowRetraction subst_rowRetraction row_retraction)
open RationalRowLookup (selection subst_selection selection_integral subst_columns
  columns_integral dual_modAt)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q h M T X m H : PTm n}

def rowInverse (q h M T X m H : PTm n) :=
  rowRetraction q (selection (labels M) m M) H
    (RationalRowLookup.columns dualBody (labels M) m m (dualData q h T X m)) m M

ipra_subst rowInverse [subst_rowRetraction,subst_selection,subst_labels,subst_columns,subst_dualData]

theorem row_inverse (hq : Γ ⊢[PRAAx] prime q) (hh : Γ ⊢[PRAAx] le one h)
    (level : Γ ⊢[PRAAx] pred q ≐ h*M) (size : Γ ⊢[PRAAx] le m (phi M))
    (ht : Γ ⊢[PRAAx] integerRect T m m) (hx : Γ ⊢[PRAAx] integralRect q X m one)
    (rows : Γ ⊢[PRAAx] splitRows q h M T m H) (norm : Γ ⊢[PRAAx] normalized q M H X m) :
    let R := rowInverse q h M T X m H
    Γ ⊢[PRAAx] integralRect q R m M ⋏ matEq (matMul R H m M m) (identityMat m) m m := by
  intro R
  have ok := labels_valid size
  exact row_retraction hq (selection_integral hq ok)
    (columns_integral (dual_table_integral h M m hq ht hx))
    (dual_modAt hq ok (dual_table hq hh level size ht hx rows norm))

#print axioms subst_rowInverse
#print axioms row_inverse

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.Jacobi
