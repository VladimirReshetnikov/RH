import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedCompanion
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedSums

/-! # Closure of a commutant of square residue matrices -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p d B A C : PTm n}

theorem commutes_zero (d B : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] commutes p d B zero :=
  (zero_mul_matrix _ _ _ _ hp).eqTrans (mul_zero _ _ _ _ hp).eqSymm

theorem commutes_unit (hp : Γ ⊢[PRAAx] le two p) (hb : Γ ⊢[PRAAx] lt B (size p d d)) :
    Γ ⊢[PRAAx] commutes p d B (unit p d) :=
  (unit_mul hp hb).eqTrans (mul_unit hp hb).eqSymm

theorem commutes_add (hp : Γ ⊢[PRAAx] le one p) (ha : Γ ⊢[PRAAx] commutes p d B A)
    (hc : Γ ⊢[PRAAx] commutes p d B C) :
    Γ ⊢[PRAAx] commutes p d B (add p d d A C) :=
  (add_mul _ _ _ _ _ _ hp).eqTrans ((add_eq _ _ _ ha hc).eqTrans (mul_add _ _ _ _ _ _ hp).eqSymm)

theorem commutes_mul (hp : Γ ⊢[PRAAx] le one p) (ha : Γ ⊢[PRAAx] commutes p d B A)
    (hc : Γ ⊢[PRAAx] commutes p d B C) :
    Γ ⊢[PRAAx] commutes p d B (mul p d d d A C) := by
  refine (mul_assoc _ _ _ _ _ _ _ hp).eqTrans ((mul_eq _ _ _ _ (.eqRefl _) hc).eqTrans ?_)
  exact (mul_assoc _ _ _ _ _ _ _ hp).eqSymm.eqTrans
    ((mul_eq _ _ _ _ ha (.eqRefl _)).eqTrans (mul_assoc _ _ _ _ _ _ _ hp))

#print axioms commutes_add
#print axioms commutes_mul

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
