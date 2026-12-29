import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalTraceDeterminant
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalInversion

/-! # Local unimodularity from common power traces

The power traces determine the determinant. An integral matrix with
the same traces as a local unit therefore has an integral Smith inverse. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalCyclicAction

open_ipra

open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalDivision (rationalEq_symm)
open RationalLocalInversion (localSmithInv unimodular_of_det_val_zero)
open RationalMatrixAlgebra (unimodular integralRect unimodular_det_unit)
open RationalPrimeValuation (congr_value)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p A U B m : PTm n}

theorem unimodular_of_traces (hp : Γ ⊢[PRAAx] prime p)
    (u : Γ ⊢[PRAAx] unimodular p A U m)
    (ib : Γ ⊢[PRAAx] integralRect p B m m)
    (tr : Γ ⊢[PRAAx] sameTraces A B m) :
    Γ ⊢[PRAAx] unimodular p B (localSmithInv p B m) m := by
  have a := unimodular_det_unit p A U m hp u
  have b := congr_value p _ _ hp a.andE₁ (rationalEq_symm (determinant_of_traces tr))
  exact unimodular_of_det_val_zero p B m hp ib b.andE₁
    (ZT.derive ((ZT.toZ_eq b.andE₂).trans (ZT.toZ_eq a.andE₂)))

#print axioms unimodular_of_traces

end LeanProofs.IPRA.Analysis.RationalCyclicAction
