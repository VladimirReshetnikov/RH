import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalNaturalLogarithm

/-! # Cancel a common logarithmic term in a ratio

Control the numerator and the reciprocal denominator separately.
The comparison may incur an extra factor of at most 2^X. The common
signed contribution disappears independent of its size. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalLogarithmRate

open_ipra
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open RationalNormalForm (denominator_positive)
open RationalPrimeValuation (nonzero)
open RationalSupMetric (numeratorOf denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem under_comparison {q A B C D T X : PTm n} {c r s : ZT n}
    (ht : Γ ⊢[PRAAx] le one T) (nz : Γ ⊢[PRAAx] nonzero q)
    (cmp : Γ ⊢[PRAAx] le (zabs (numeratorOf q)*(B*C))
      (denominatorOf q*(pw two X*(A*D))))
    (top : Γ ⊢[PRAAx] under A B T (c+r))
    (bottom : Γ ⊢[PRAAx] under D C T (s-c)) :
    Γ ⊢[PRAAx] under (zabs (numeratorOf q)) (denominatorOf q) T (ZT.ofNat (X*T)+r+s) := by
  have dy : Γ ⊢[PRAAx] under (pw two X) one T (ZT.ofNat (X*T)) := by
    refine change_scale (le_refl one) ht (under_dyadic (pw_one_le Common.one_le_two X)
      (le_refl _) (PolynomialBisection.zle_refl _)) ?_
    apply ZT.derive
    simp only [ZT.toZ_mul,ZT.toZ_ofNat,Q.mk_mul,Q.mk_one,map_mul,map_one,mul_one]
  refine under_weaken ht (under_mono (.andI nz (denominator_positive q))
    (product ht dy (product ht top bottom)) ?_) (by ipra_zle 0)
  exact le_congr (congrMul (.eqRefl _) (one_mul _)).eqSymm (.eqRefl _) cmp

#print axioms under_comparison

end LeanProofs.IPRA.Analysis.RationalLogarithmRate
