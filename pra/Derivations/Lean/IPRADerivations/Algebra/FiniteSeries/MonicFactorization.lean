import IPRADerivations.Algebra.FiniteSeries.MonicUnitAction

/-! # Extracting a power of a generator from a scalar multiple

In a quotient of width D, when X^N = pU and UV = 1, every pH factors as X^I times
X^(N−I) VH for I ≤ N. No normalization of H is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries.MonicCoefficients

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def periodScale (Q D R S N I X V H : PTm n) :=
  coeffMul Q D R S (coeffPower Q D R S X (monus N I)) (coeffMul Q D R S V H)
omit [Coefficients] in
ipra_subst periodScale [subst_coeffMul,subst_coeffPower]

/-- The factorization also covers I = 0 and I = N, with arbitrary H. -/
theorem period_scale [MonicCoefficients] [CoordinateCoefficients] (Q D R S p N I X U V H : PTm n) (hQ : Γ ⊢[PRAAx] le two Q)
    (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw Q D))
    (leID : Γ ⊢[PRAAx] le I N)
    (root : Γ ⊢[PRAAx] coeffPower Q D R S X N ≐ coeffScale Q D p U)
    (inverse : Γ ⊢[PRAAx] coeffMul Q D R S U V ≐ coeffUnit Q D R S) :
    Γ ⊢[PRAAx] coeffScale Q D p H ≐
      coeffMul Q D R S (coeffPower Q D R S X I) (periodScale Q D R S N I X V H) := by
  have pos := le_trans Common.one_le_two hQ
  have split := (coeff_power_add Q D R S X I (monus N I) hQ hD hR).eqSymm.eqTrans
    ((coeff_power_congr Q D R S (.eqRefl X) (eq_add_of_le leID).eqSymm).eqTrans root)
  have act : Γ ⊢[PRAAx] coeffMul Q D R S U (coeffMul Q D R S V H) ≐ coeffScale Q D one H :=
    (coeff_mul_assoc Q D R S U V H hQ hD hR).eqSymm.eqTrans
      ((mul_pair_congr _ _ _ _ inverse (.eqRefl H)).eqTrans (monic_unit_action Q D R S H hQ hD hR))
  unfold periodScale
  refine Prf.eqSymm ((coeff_mul_assoc Q D R S _ _ _ hQ hD hR).eqSymm.eqTrans ?_)
  refine (mul_pair_congr _ _ _ _ split (.eqRefl _)).eqTrans
    ((coeff_scalar_left Q D R S _ _ _ pos).eqTrans ?_)
  ipra_rw [act,scale_mul _ _ _ _ _ pos,Common.mul_one_right] using [subst_coeffScale]

def kernelScale (Q D R S I X V H : PTm n) :=
  periodScale Q D R S D I X V H
omit [Coefficients] in
ipra_subst kernelScale [subst_periodScale]

theorem kernel_scale [MonicCoefficients] [CoordinateCoefficients] (Q D R S p I X U V H : PTm n) (hQ : Γ ⊢[PRAAx] le two Q)
    (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw Q D))
    (leID : Γ ⊢[PRAAx] le I D)
    (root : Γ ⊢[PRAAx] coeffPower Q D R S X D ≐ coeffScale Q D p U)
    (inverse : Γ ⊢[PRAAx] coeffMul Q D R S U V ≐ coeffUnit Q D R S) :
    Γ ⊢[PRAAx] coeffScale Q D p H ≐
      coeffMul Q D R S (coeffPower Q D R S X I) (kernelScale Q D R S I X V H) :=
  period_scale Q D R S p D I X U V H hQ hD hR leID root inverse

#print axioms subst_periodScale
#print axioms period_scale
#print axioms subst_kernelScale
#print axioms kernel_scale

end LeanProofs.IPRA.Algebra.FiniteSeries.MonicCoefficients
