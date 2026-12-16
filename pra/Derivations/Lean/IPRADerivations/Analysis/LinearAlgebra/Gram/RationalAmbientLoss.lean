import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalDualBudget

/-! # Rescaling the two parameters of a trace-pair norm identity

Multiplying both parameters by L multiplies both sides of the
identity by L², leaving the diagonal estimates unchanged. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TracePair

open_ipra
open GaussianRationalSyntheticBounds (natCode natCode_congr natCode_multiply)
open RationalAlgebra (multiply_associative multiply_congr)
open RationalArgmin (rationalEq)
open RationalArithmetic (multiply)
open RationalDivision (rationalEq_of_eq rationalEq_refl multiply_rationalEq_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)} {h N c d X : PTm n}

theorem scale_square_ratio (L : PTm n)
    (eq : Γ ⊢[PRAAx] rationalEq (multiply (natCode (pw d two)) X) (natCode (pw c two))) :
    Γ ⊢[PRAAx] rationalEq (multiply (natCode (pw (d*L) two)) X) (natCode (pw (c*L) two)) := by
  have prod (x : PTm n) :
      Γ ⊢[PRAAx] multiply (natCode (pw L two)) (natCode (pw x two)) ≐ natCode (pw (x*L) two) := by
    refine (natCode_multiply _ _).eqTrans (natCode_congr ?_)
    ipra_rw [Common.pw_two L,Common.pw_two x,Common.pw_two (x*L)]
    ipra_ring
  apply rationalEq_of_eq
  exact (multiply_congr (prod d).eqSymm (.eqRefl X)).eqTrans ((multiply_associative _ _ X).eqTrans
    ((multiply_rationalEq_congr (rationalEq_refl _) eq).eqTrans (prod c)))

theorem scale_sizes (s : TracePair n) (L : PTm n) (sz : Γ ⊢[PRAAx] s.sizes h N c d) :
    Γ ⊢[PRAAx] s.sizes h N (c*L) (d*L) :=
  .andI sz.andE₁ (.andI sz.andE₂.andE₁ (scale_square_ratio L sz.andE₂.andE₂))

#print axioms scale_square_ratio
#print axioms scale_sizes

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TracePair
