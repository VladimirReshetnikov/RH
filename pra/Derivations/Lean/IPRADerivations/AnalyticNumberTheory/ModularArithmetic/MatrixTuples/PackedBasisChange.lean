import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedConjugation
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedTriangularInverse

/-! # Packed changes of basis and injectivity of conjugation -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N K L A B : PTm n}

def basisChange (p N K L : PTm n) :=
  lt K (size p N N) ⋏ lt L (size p N N) ⋏ mul p N N N L K ≐ unit p N

ipra_subst basisChange [subst_size,subst_mul,subst_unit]

theorem basisChange_reverse (hp : Γ ⊢[PRAAx] le two p) (b : Γ ⊢[PRAAx] basisChange p N K L) :
    Γ ⊢[PRAAx] mul p N N N K L ≐ unit p N := reverse_inverse hp b.andE₁ b.andE₂.andE₂

theorem basisChange_unit (N : PTm n) (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] basisChange p N (unit p N) (unit p N) := by
  have h := unit_lt N (le_trans Common.one_le_two hp)
  exact .andI h (.andI h (unit_mul hp h))

theorem conjugate_unit (hp : Γ ⊢[PRAAx] le two p) (ha : Γ ⊢[PRAAx] lt A (size p N N)) :
    Γ ⊢[PRAAx] conjugate p N (unit p N) (unit p N) A ≐ A :=
  (mul_eq _ _ _ _ (unit_mul hp ha) (.eqRefl _)).eqTrans (mul_unit hp ha)

theorem conjugate_injective (hp : Γ ⊢[PRAAx] le two p) (b : Γ ⊢[PRAAx] basisChange p N K L)
    (ha : Γ ⊢[PRAAx] lt A (size p N N)) (hb : Γ ⊢[PRAAx] lt B (size p N N))
    (e : Γ ⊢[PRAAx] conjugate p N K L A ≐ conjugate p N K L B) :
    Γ ⊢[PRAAx] A ≐ B :=
  (conjugate_inverse hp b.andE₂.andE₂ ha).eqSymm.eqTrans
    ((mul_eq _ _ _ _ (mul_eq _ _ _ _ (.eqRefl _) e) (.eqRefl _)).eqTrans (conjugate_inverse hp b.andE₂.andE₂ hb))

#print axioms basisChange_reverse
#print axioms conjugate_injective

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
