import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiOriginSchedule
import IPRADerivations.Core.AlgebraTactics

/-! Relative Gaussian gain after the leading Jacobi mode. The
derivative's odd frequency has only one binary power of growth
per index, while the Gaussian pays four binary powers. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaDerivativeDecay

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit)
open TerminalVacuumJacobiOrigin (odd time timeDenominator)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk _ t)

/-- Relative to the leading mode, the exact exponent of the k-th
positive tail mode grows by at least 4(k+1). -/
theorem relative_exponent (c d k : PTm n) (scale : Γ ⊢[PRAAx] le (two*d) c) :
    Γ ⊢[PRAAx] le (time c zero+(num 4*succ k)*timeDenominator d) (time c (succ k)) := by
  unfold time timeDenominator odd
  have double : Γ ⊢[PRAAx] le (num 4*d) (c*succ (succ k)) := by
    have size : Γ ⊢[PRAAx] le two (succ (succ k)) :=
      le_congr (by ipra_ring) (by ipra_ring) (add_le_add_right two (zero_le k))
    ipra_le sl (Common.mul_le_mul scale size)
  ipra_le (4*(𝔞 k+1))*sl double

/-- After multiplication by the odd derivative frequency, the
relative Gaussian tail can be majorized by 3/(16·8^k). -/
theorem weighted_dyadic (k : PTm n) :
    Γ ⊢[PRAAx] le (odd (succ k)*(num 16*unit (num 3*k))) (num 3*unit (num 4*succ k)) := by
  have frequency : Γ ⊢[PRAAx] le (odd (succ k)) (num 3*unit k) := by
    unfold odd unit
    ipra_le 𝔞 k+3*sl (RationalClosure.succ_le_two_pow (Γ := Γ) k)
  have exponent : Γ ⊢[PRAAx] unit (num 4*succ k) ≐ unit k*(num 16*unit (num 3*k)) := by
    have read : Γ ⊢[PRAAx] num 4*succ k ≐ k+(num 4+num 3*k) := by ipra_ring
    exact (congrAp2 powF read (.eqRefl two)).eqTrans
      ((pw_add two k _).eqTrans (congrMul (.eqRefl _) ((pw_add two (num 4) _).eqTrans
        (congrMul (pw_numeral 2 4) (.eqRefl _)))))
  exact le_congr (.eqRefl _) ((congrMul (.eqRefl _) exponent).eqTrans (by ipra_ring)).eqSymm
    (mul_le_mul_right _ frequency)

#print axioms relative_exponent
#print axioms weighted_dyadic

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaDerivativeDecay
