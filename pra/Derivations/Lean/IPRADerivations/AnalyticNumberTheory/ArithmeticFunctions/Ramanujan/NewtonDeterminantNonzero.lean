import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.NewtonSeparation

/-! # Nonvanishing of the padded Newton determinant

For all moduli at least six and all positive degrees, the determinant
magnitude used in the twist factor is positive. Thus the padding of
the magnitude by a minimum of one is redundant in this range. -/

set_option autoImplicit false
set_option maxHeartbeats 620000

namespace LeanProofs.IPRA.AnalyticNumberTheory.NewtonUnitMatrix

open_ipra
open LeanProofs.IPRA.Analysis
open RationalIntegralAdjugate (weight)
open RationalKernelColumn (column)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N e : PTm n}

theorem determinant_nonzero (large : Γ ⊢[PRAAx] le (num 6) N) (he : Γ ⊢[PRAAx] le one e) :
    Γ ⊢[PRAAx] nonzero (determinant (matrix N e) N) :=
  nonzero_of_separates (separation column large he) (le_trans (by ipra_le 4) large) he

theorem detFactor_eq_weight (large : Γ ⊢[PRAAx] le (num 6) N) (he : Γ ⊢[PRAAx] le one e) :
    Γ ⊢[PRAAx] detFactor N e ≐ weight (matrix N e) N :=
  (Common.pos_of_one_le (determinant_nonzero large he)).eqSymm

theorem determinant_dvd_twist (large : Γ ⊢[PRAAx] le (num 6) N) (he : Γ ⊢[PRAAx] le one e) :
    Γ ⊢[PRAAx] dvd (weight (matrix N e) N) (twistFactor N e) :=
  weight_dvd_factor (determinant_nonzero large he)

#print axioms determinant_nonzero
#print axioms detFactor_eq_weight
#print axioms determinant_dvd_twist

end LeanProofs.IPRA.AnalyticNumberTheory.NewtonUnitMatrix
