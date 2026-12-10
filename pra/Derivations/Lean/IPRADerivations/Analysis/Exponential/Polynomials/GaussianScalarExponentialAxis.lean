import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.GaussianRationalFiniteSumAxis
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianPositiveRealArithmetic

/-!
# Powers and truncated exponentials of real values are real

`axis q` (`RationalGaussianEmbedding.axis`) says that the Gaussian rational `q` has zero imaginary
part. `E_K(q) = scalarSum q K = ∑_{j ≤ K} q^j/j!` is the truncated exponential.

## Results

* `power_axis`: `q^k` is real for real `q`;
* `scalar_sum_axis`: `E_K(q)` is real for real `q`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.Analysis.GaussianScalarExponentialAxis

open_ipra
open GaussianRationalReciprocal (power)
open GaussianRationalPolynomialExponential (scalarBody scalarSum)
open GaussianPositiveRealArithmetic (positive_inverse_factorial)
open RationalGaussianEmbedding (axis subst_axis axis_congr axis_one axis_multiply)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- A power of a real value is real. -/
theorem power_axis (q k : PTm n) (hq : Γ ⊢[PRAAx] axis q) : Γ ⊢[PRAAx] axis (power q k) := by
  let x := Syn.shift q
  let motive : Fm PTm (n+1) := axis (power x (var 0))
  have hx : Γ.map Fm.shift ⊢[PRAAx] axis x := by simpa [Fm.shift,Syn.shift,x] using hq.shift
  have all : Γ ⊢[PRAAx] .all motive := by
    ipra_qfind (by simp [motive,axis,RationalArgmin.rationalEq,Fm.QF])
      [motive, x, subst_axis, GaussianRationalReciprocal.subst_power]
    · exact axis_congr (GaussianRationalReciprocal.power_zero q).eqSymm axis_one
    · exact axis_congr (GaussianRationalReciprocal.power_succ x (var 0)).eqSymm
        (axis_multiply _ _ Prf.hyp0 hx.wk)
  ipra_simpa_inst [motive,x,subst_axis,GaussianRationalReciprocal.subst_power] using all.allE k

/-- The truncated exponential of a real value is real. -/
theorem scalar_sum_axis (q K : PTm n) (hq : Γ ⊢[PRAAx] axis q) :
    Γ ⊢[PRAAx] axis (scalarSum q K) := by
  apply GaussianRationalFiniteSumAxis.sum_axis
  refine .allI ?_
  have hs : Γ.map Fm.shift ⊢[PRAAx] axis (Syn.shift q) := by
    simpa [Fm.shift,Syn.shift] using hq.shift
  simpa only [GaussianRationalPolynomialExponential.scalar_body_at] using
    axis_multiply _ _ (positive_inverse_factorial (var 0)).andE₁ (power_axis (Syn.shift q) (var 0) hs)

#print axioms power_axis
#print axioms scalar_sum_axis

end LeanProofs.IPRA.Analysis.GaussianScalarExponentialAxis
