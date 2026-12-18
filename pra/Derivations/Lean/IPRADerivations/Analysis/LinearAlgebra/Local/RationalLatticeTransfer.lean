import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLatticeGauge

/-!
# Lattice measurements respect equality of rational matrices

The gauge is well defined even on the infinite branch, where an
entrywise zero matrix can have many different codes.
-/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 15000

namespace LeanProofs.IPRA.Analysis

open_ipra
open Polynomials.Valuations
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {p W m d X Y u v r t : PTm n}

namespace RationalLatticeDivisibility

theorem measured_le_of_matEq (a : Γ ⊢[PRAAx] valid p W m d)
    (x : Γ ⊢[PRAAx] measured p W m d X u r) (y : Γ ⊢[PRAAx] measured p W m d Y v t)
    (e : Γ ⊢[PRAAx] matEq X Y m m) : Γ ⊢[PRAAx] valLE u v := by
  ipra_cases x as [inf,fin] with [a,y,e]
  · exact valLE_inf_right _ (zero_inf a y (matEq_trans (matEq_symm e) inf.andE₂))
  · exact valLE_trans fin.andE₁.andE₁
      (le_of_depth a y (transfer a.andE₁ (matEq_symm e) fin.andE₂.andE₁))

theorem gauge_congr (a : Γ ⊢[PRAAx] valid p W m d)
    (x : Γ ⊢[PRAAx] integralRect p X m m) (y : Γ ⊢[PRAAx] integralRect p Y m m)
    (e : Γ ⊢[PRAAx] matEq X Y m m) :
    Γ ⊢[PRAAx] valEq (gauge p W m d X) (gauge p W m d Y) := by
  have b := gauge_measured a x
  have c := gauge_measured a y
  exact .andI (measured_le_of_matEq a b c e) (measured_le_of_matEq a c b (matEq_symm e))

#print axioms measured_le_of_matEq
#print axioms gauge_congr

end RationalLatticeDivisibility

end LeanProofs.IPRA.Analysis
