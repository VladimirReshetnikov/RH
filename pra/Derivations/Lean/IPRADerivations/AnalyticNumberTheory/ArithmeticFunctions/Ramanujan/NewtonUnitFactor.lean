import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalBinaryWeight
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.NewtonUnitMatrix
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.VoronoiFactors
import IPRADerivations.Core.PredecessorBounds

/-! # A positive factor from the integral Newton matrix

Replacing a zero determinant magnitude by one gives an unconditional
size bound. Divisibility by the actual magnitude requires its positivity,
which is a separate hypothesis below. -/

set_option autoImplicit false
set_option maxHeartbeats 620000

namespace LeanProofs.IPRA.AnalyticNumberTheory.NewtonUnitMatrix

open_ipra
open LeanProofs.IPRA.Analysis.RationalIntegralAdjugate (weight subst_weight)
open LeanProofs.IPRA.Analysis.RationalSpectralBound (binary_weight)
open VoronoiFactors (subst_X X_bounds dvd_X)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N e : PTm n}

def detFactor (N e : PTm n) := succ (pred (weight (matrix N e) N))

def twistFactor (N e : PTm n) := VoronoiFactors.X N e (detFactor N e)

ipra_subst detFactor [subst_weight,subst_matrix]
ipra_subst twistFactor [subst_X,subst_detFactor]

theorem det_bounds (N e : PTm n) :
    Γ ⊢[PRAAx] le one (detFactor N e) ⋏
      le (detFactor N e) (pw two (num 5*pw (N+e+num 3) (num 3))) := by
  have dim : Γ ⊢[PRAAx] le N (N+e+num 3) :=
    le_trans (le_add_right _ _) (le_add_right _ _)
  have cap := binary_weight dim (matrix_integral N e) (matrix_entries N e)
  exact .andI (Common.one_le_succ _) (Common.pred_lt_of_le (pw_one_le Common.one_le_two _) cap)

theorem factor_bounds (hN : Γ ⊢[PRAAx] le (num 6) N) (he : Γ ⊢[PRAAx] le one e) :
    Γ ⊢[PRAAx] le one (twistFactor N e) ⋏
      le (twistFactor N e) (pw two (pw (N+e+num 3) (num 6))) :=
  X_bounds hN he (det_bounds N e)

theorem weight_dvd_factor (pos : Γ ⊢[PRAAx] le one (weight (matrix N e) N)) :
    Γ ⊢[PRAAx] dvd (weight (matrix N e) N) (twistFactor N e) :=
  dvd_trans_all (dvd_of_multiple ((Common.pos_of_one_le pos).eqSymm.eqTrans
    (Common.mul_one_right _).eqSymm)) (dvd_X N e (detFactor N e)).andE₂.andE₂

#print axioms det_bounds
#print axioms factor_bounds
#print axioms weight_dvd_factor

end LeanProofs.IPRA.AnalyticNumberTheory.NewtonUnitMatrix
