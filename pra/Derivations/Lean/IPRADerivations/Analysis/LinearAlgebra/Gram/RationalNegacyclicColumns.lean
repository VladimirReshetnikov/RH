import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalNegacyclicPeriod
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalNegacyclicCorrelation

/-! # Attach a scalar phase to every column of a rational matrix

Use the tensor product with the signed basis column for the
exponent. A change of base matrix and a congruence of exponents
give the full translation in the tensor space. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalNegacyclic

open_ipra
open RationalKroneckerProduct (matKron subst_matKron matKron_congr_matEq matMul_matKron)
open RationalMatrixAlgebra
open RationalStarAlgebraTraceForm (stdCol)

variable {n : ℕ} {Γ : List (Fm PTm n)} {h i j r a b m T X Y : PTm n}

theorem power_at_zero (t : PTm n) (hh : Γ ⊢[PRAAx] le one h) :
    Γ ⊢[PRAAx] matEq (matMul (shiftMatrix h t) (stdCol h zero) h h one) (power h t) h one := by
  refine matEq_trans (shift_basis t (j := zero) hh) (matEq_of_eq ?_)
  ipra_rw [add_zero t] using [subst_power]

theorem move_power (hh : Γ ⊢[PRAAx] le one h)
    (e : Γ ⊢[PRAAx] rem (r+i) (h+h) ≐ rem j (h+h)) :
    Γ ⊢[PRAAx] matEq (matMul (shiftMatrix h r) (power h i) h h one) (power h j) h one := by
  have shift := matEq_trans (shift_compose r i hh) (shift_congruence hh e)
  refine matEq_trans (matMul_congr_right _ _ _ _ (matEq_symm (power_at_zero i hh))) ?_
  exact matEq_trans (matEq_symm (matMul_assoc _ _ _ _ _ _ _))
    (matEq_trans (matMul_congr_left _ _ _ _ shift) (power_at_zero j hh))

def phased (X b h i m : PTm n) := matKron X (power h i) b m h one

ipra_subst phased [subst_matKron,subst_power]

theorem move_phased (hh : Γ ⊢[PRAAx] le one h)
    (base : Γ ⊢[PRAAx] matEq (matMul T X a b m) Y a m)
    (e : Γ ⊢[PRAAx] rem (r+i) (h+h) ≐ rem j (h+h)) :
    Γ ⊢[PRAAx] matEq (phased Y a h j m) (translate T (phased X b h i m) a b h r m) (a*h) m := by
  have v := matEq_trans (matMul_matKron T (shiftMatrix h r) X (power h i) a b m h h one)
    (matKron_congr_matEq base (move_power hh e))
  have mul : Γ ⊢[PRAAx] m*one ≐ m := by ipra_ring
  ipra_rw [mul] at v using [subst_matEq,subst_matMul,subst_matKron]
  exact matEq_symm v

#print axioms move_power
#print axioms move_phased

end LeanProofs.IPRA.Analysis.RationalNegacyclic
