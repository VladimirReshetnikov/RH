import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIdealRows

/-! # Bounding the index of an ideal containing a scalar

The relative size of the scalar gives the quotient of its norm by
the ideal index. The divisibility holds for every natural scalar. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalCosetCode (latticeMem)
open RationalImageTransport (integer_scale)
open RationalIntegralAdjugate (weight)
open RationalMatrixAlgebra (matEq_refl)
open RationalMatrixScaling (scaleMat)
open RationalSignedInteger (natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D A p : PTm n}

theorem ideal_weight_dvd_power (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d)
    (mem : Γ ⊢[PRAAx] latticeMem A d (scaleMat (natCode p) e d one)) :
    Γ ⊢[PRAAx] dvd (weight A d) (pw p d) := by
  have base := ord.andE₂.andE₁
  have ie := ord.andE₂.andE₂.andE₁
  have eq := ideal_relative_exact ord a (integer_scale p ie) mem
  have scalar : Γ ⊢[PRAAx] norm E d (scaleMat (natCode p) e d one) ≐ pw p d :=
    ipra_chain [norm_scale (c := p) base ie (matEq_refl _ d one),
      congrMul (.eqRefl _) (norm_unit ord.andE₁.andE₁.andE₁ base ie), Common.mul_one_right _]
  exact dvd_of_multiple (eq.eqTrans scalar).eqSymm

theorem ideal_weight_le_power (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d) (hp : Γ ⊢[PRAAx] le one p)
    (mem : Γ ⊢[PRAAx] latticeMem A d (scaleMat (natCode p) e d one)) :
    Γ ⊢[PRAAx] le (weight A d) (pw p d) :=
  dvd_le_of_pos (ideal_weight_dvd_power ord a mem) (Common.pos_of_one_le (pw_one_le hp d))

#print axioms ideal_weight_dvd_power
#print axioms ideal_weight_le_power

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
