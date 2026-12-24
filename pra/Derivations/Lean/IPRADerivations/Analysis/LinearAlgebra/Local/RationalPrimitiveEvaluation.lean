import IPRADerivations.Analysis.LinearAlgebra.Local.RationalNormalizedEigenrow
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.PrimitivePowerPeriod

/-! # Row programs at roots of exact order

A row program takes a root w and a fixed parameter z. Its specification
requires the action and normalization only at primitive roots of order M. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Analysis.RationalMatrixValuation

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (primitivePeriod subst_primitivePeriod)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {q M A X m z w : PTm n} {F : PTm 2}

def primitiveRows (F : PTm 2) (q M A X m z : PTm n) :=
  Fm.all (primitivePeriod (Syn.shift q) (var 0) (Syn.shift M) ⟶
    unitEigenrow (Syn.shift q) one (Syn.shift A) (Syn.shift X) (Syn.shift m)
      (inst2 F (var 0) (Syn.shift z)) (var 0))

ipra_subst primitiveRows [subst_primitivePeriod,subst_unitEigenrow,subst_inst2]

theorem primitiveRows_at (rows : Γ ⊢[PRAAx] primitiveRows F q M A X m z)
    (root : Γ ⊢[PRAAx] primitivePeriod q w M) :
    Γ ⊢[PRAAx] unitEigenrow q one A X m (inst2 F w z) w := by
  ipra_elim rows at w with [root] using
    [primitiveRows,subst_primitivePeriod,subst_unitEigenrow,subst_inst2]

def trivialRow : PTm 2 := identityMat one

theorem trivialRow_at (w z : PTm n) :
    Γ ⊢[PRAAx] inst2 trivialRow w z ≐ identityMat one := by
  ipra_eval [trivialRow,subst_identityMat]

theorem trivial_rows (hq : Γ ⊢[PRAAx] prime q) :
    Γ ⊢[PRAAx] primitiveRows trivialRow q one (identityMat one) (identityMat one) one zero := by
  unfold primitiveRows
  ipra_enter [root] with [hq] using [subst_prime,subst_primitivePeriod,subst_unitEigenrow,
    subst_inst2,subst_identityMat]
  have eq := root.andE₁
  ipra_rw [Common.pw_one] at eq using [rem]
  ipra_rw [trivialRow_at] using [subst_unitEigenrow]
  refine unitEigenrow_rem hq ?_ (unitEigenrow_id _ hq)
  ipra_rw [Common.pw_one] using [rem]
  exact (AnalyticNumberTheory.Euler.rem_small hq.andE₁ hq.andE₁).eqTrans eq.eqSymm

#print axioms subst_primitiveRows
#print axioms primitiveRows_at
#print axioms trivialRow_at
#print axioms trivial_rows

end LeanProofs.IPRA.Analysis.RationalMatrixValuation
