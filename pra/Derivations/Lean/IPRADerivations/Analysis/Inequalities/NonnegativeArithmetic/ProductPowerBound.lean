import IPRADerivations.Foundations.PowerTactics
import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.BinomialCubicLower

/-! # Uniform bounds for weighted squares of products of powers -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.ProductPowerBound

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadDecayLogBinomial (le_mul_self)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q J b a m N W U K : PTm n}

/-- Bounding each base by `U` costs nine copies of `a` and four of `m*N`
in the exponent. No positivity assumption on the bases is needed. -/
theorem weighted_square_degree
    (hq : Γ ⊢[PRAAx] le q U) (hJ : Γ ⊢[PRAAx] le J U) (hm : Γ ⊢[PRAAx] le m U)
    (hb : Γ ⊢[PRAAx] le b (pw q a)) (hk : Γ ⊢[PRAAx] le K (pw (pw (m*J) m) N)) :
    let H := b*((K*pw (q*J) a)*pw q a)
    Γ ⊢[PRAAx] le (b*(H*H)) (pw U (num 9*a + num 4*(m*N))) := by
  have hqa := pw_le_pw a hq
  have hb' := le_trans hb hqa
  have hk' := le_trans hk (pw_le_pw N (pw_le_pw m (Common.mul_le_mul hm hJ)))
  have hpair := Common.mul_le_mul hk' (pw_le_pw a (Common.mul_le_mul hq hJ))
  have hH := Common.mul_le_mul hb' (Common.mul_le_mul hpair hqa)
  exact le_congr (.eqRefl _) (by ipra_pow_eq) (Common.mul_le_mul hb' (Common.mul_le_mul hH hH))

/-- When the common base already dominates the square of the dimension,
group the seven dimension factors as three pairs and one single factor.
Thus each unit of the first degree costs only six powers of the base. -/
theorem weighted_square
    (hq : Γ ⊢[PRAAx] le (q*q) U) (hJ : Γ ⊢[PRAAx] le J U) (hm : Γ ⊢[PRAAx] le m U)
    (hU : Γ ⊢[PRAAx] le one U) (hb : Γ ⊢[PRAAx] le b (pw q a))
    (hw : Γ ⊢[PRAAx] le (m*N + a) W) (hk : Γ ⊢[PRAAx] le K (pw (pw (m*J) m) N)) :
    let H := b*((K*pw (q*J) a)*pw q a)
    Γ ⊢[PRAAx] le (b*(H*H)) (pw U (num 6*W)) := by
  have hq' := le_trans (le_mul_self _) hq
  have hfour := Common.mul_le_mul (Common.mul_le_mul hq hq) (Common.mul_le_mul hq hq')
  have hsix := Common.mul_le_mul hfour (Common.mul_le_mul hJ hJ)
  have hk' := le_trans hk (pw_le_pw N (pw_le_pw m (Common.mul_le_mul hm hJ)))
  have hH := Common.mul_le_mul hb (le_refl (K * pw (q*J) a * pw q a))
  refine le_trans (Common.mul_le_mul hb (Common.mul_le_mul hH hH)) ?_
  refine le_trans ?_ (pw_le_pw_exp hU (show Γ ⊢[PRAAx] le (num 6*a + num 4*(m*N))
    (num 6*W) by ipra_le! with [hw]))
  exact le_congr (by ipra_pow_eq) (by ipra_pow_eq)
    (Common.mul_le_mul (pw_le_pw a hsix) (Common.mul_le_mul hk' hk'))

#print axioms weighted_square_degree
#print axioms weighted_square

end LeanProofs.IPRA.Analysis.ProductPowerBound
