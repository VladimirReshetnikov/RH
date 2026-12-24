import IPRADerivations.Analysis.LinearAlgebra.Local.RationalOrderIdeal
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalTableBound

/-! # The table factor covers a seed in every class

The word factor already includes the class bound in every coordinate,
and the order gives at least one class address. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalColumnSearch (radix)
open RationalGaugeMinimum (balanceBound)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D : PTm n}

theorem class_seed_bound (ord : Γ ⊢[PRAAx] orderData E e d D) :
    Γ ⊢[PRAAx] le (pw (classBound d D) d) (tableFactor e d D) := by
  have addresses : Γ ⊢[PRAAx] le one (classLimit d D) :=
    le_trans (Common.one_le_succ _) (class_list ord (order_ideal ord)).andE₁
  have side : Γ ⊢[PRAAx] le one (radix (balanceBound d D e * two)) :=
    Common.one_le_succ _
  have words : Γ ⊢[PRAAx] le (pw (classBound d D) d) (wordFactor e d D) :=
    pw_le_pw d (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right _ side))
  exact le_trans words (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right _ addresses))

#print axioms class_seed_bound

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
