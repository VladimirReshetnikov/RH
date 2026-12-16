import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalOpenBounds

/-! # Simultaneous open-cell bounds for the mixed and diagonal tests

The frame comparison costs at most one third of the exponent k f.
Both terms can therefore be transferred at once. -/

set_option autoImplicit false
set_option maxHeartbeats 980000
set_option maxRecDepth 9800

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.PairRow

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers
open LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Frame
  (levelPower discPower decay)
open LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Gauges (parameters)
open LeanProofs.IPRA.Foundations.DemandClosure (maximum_left maximum_le)
open RationalMatrixFamilies (PairData)
open RationalSymmetricFactorization (symmetric positivePivots)
open RationalBlockTriangular (matAdd)
open RationalMatrixAlgebra (matEq)
open RationalMetricTraceInequalities (hsNormSq)
open GaussianRationalSyntheticBounds (natCode)
open RationalArgmin (rationalLE)
open RationalArithmetic (multiply)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {H m A E Z P U V X W v b t : PTm n}
variable {u Y : PTm n}

theorem open_local (r : PairRow n) (x : Cut n)
    (sh : Γ ⊢[PRAAx] symmetric H m) (ph : Γ ⊢[PRAAx] positivePivots H m)
    (sum : Γ ⊢[PRAAx] matEq (matAdd A E m m) Z m m)
    (par : Γ ⊢[PRAAx] parameters b r.M r.N t r.f)
    (hk : Γ ⊢[PRAAx] le (pw t (num 3)) r.k)
    (hj : Γ ⊢[PRAAx] le x.rank t)
    (cap : Γ ⊢[PRAAx] le x.term (pw b (num 270*pw t two*r.f)))
    (hi : Γ ⊢[PRAAx] le one x.index)
    (large : Γ ⊢[PRAAx] lt (pw r.N r.f*x.minor) x.term)
    (hp : Γ ⊢[PRAAx] le one P) (hv : Γ ⊢[PRAAx] le one v) (hd : Γ ⊢[PRAAx] le one V)
    (main : Γ ⊢[PRAAx] r.principal x H m A t U V)
    (tail : Γ ⊢[PRAAx] r.error H m E b)
    (hb : Γ ⊢[PRAAx] le (num 16) b) (hu : Γ ⊢[PRAAx] le one u)
    (compare : Γ ⊢[PRAAx] le (u*X) (pw b (quo (r.k*r.f) (num 3))*(v*Y)))
    (scale : Γ ⊢[PRAAx] le (pw (U*P*levelPower r.M x.rank r.f r.k*v) two)
      (pw b (r.k*r.f)*pw (V*W*X) two))
    (normal : Γ ⊢[PRAAx] le (v*P) (W*X*decay b r.k r.f)) :
    Γ ⊢[PRAAx] r.localSize x H Z m P v (pw b (r.k*r.f)) (W*X) ⋏
      r.localSize x H Z m P u (pw b (r.k*r.f)) (W*Y) := by
  have ht : Γ ⊢[PRAAx] le (num 3) t := le_trans (by ipra_le!) par.andE₂.andE₁
  have small : Γ ⊢[PRAAx] le (num 3) r.k := le_trans ht (le_trans
    (le_congr (pw_one _) (.eqRefl _) (pw_le_pw_exp (le_trans (by ipra_le!) ht)
      (by ipra_le! : Γ ⊢[PRAAx] le one (num 3)))) hk)
  have size := le_congr (Common.mul_one_right _) (.eqRefl _)
    (Common.mul_le_mul small par.andE₂.andE₂.andE₁)
  have pair := Frame.both hb size hv scale compare
  have err : Γ ⊢[PRAAx] le (pw (P*v) two) (pw b (r.k*r.f)*pw (W*decay b r.k r.f*X) two) :=
    le_congr (by ipra_pow_eq) (by ipra_pow_eq)
      (Common.mul_le_mul (pw_one_le (le_trans Common.one_le_two par.andE₁) (r.k*r.f))
        (pw_le_pw two normal))
  have cost := Frame.both hb size hv err compare
  exact .andI (r.open_part x sh ph sum par hk hj cap hi large hp hv hd main tail pair.andE₁ cost.andE₁)
    (r.open_part x sh ph sum par hk hj cap hi large hp hu hd main tail pair.andE₂ cost.andE₂)

#print axioms open_local

end LeanProofs.IPRA.Analysis.PairedDiscriminants.PairRow
