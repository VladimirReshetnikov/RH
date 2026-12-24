import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.DeterminantErrorSchedule
import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.QuadraticRationalProduct
import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.ReciprocalErrorBound
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.Elementary.HarmonicMultiplicity
import IPRADerivations.Core.Descent

/-! # An explicit half-error estimate at a dyadic cutoff

The list stores q−2. Its multiplicity bound gives both the product
estimate for the amplifiers and the harmonic bound for the errors.
The same exponent V sets the cutoff 2^(mV) and the precision 2^V. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.AnalyticNumberTheory.HarmonicUpper

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.NaturalHistogram (count)
open DeterminantErrorSchedule (exponent mass paid)
open GaussianEuclideanDistanceName (fraction fraction_order)
open QuadraticProduct (amplifier amplifier_bound)
open RationalArgmin (rationalLE transitive)
open RationalArithmetic (multiply)
open RationalFiniteProduct (product)
open RationalFiniteSum (sum)
open ReciprocalError (reciprocal loss reciprocal_at sum_bound)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem reciprocal_bound (g : PTm 2) (J y k d : PTm n)
    (fit : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift J) ⟶
      lt (inst2 g (var 0) (Syn.shift y)) (Syn.shift (pw two k))))
    (cap : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (pw two k)) ⟶
      le (count g (Syn.shift J) (Syn.shift y) (var 0)) (Syn.shift d))) :
    Γ ⊢[PRAAx] rationalLE (sum (reciprocal g) J y) (fraction (d*succ k) one) := by
  refine sum_le_of_multiplicity _ g J y y k d fit cap ?_
  ipra_enter [_hi]
  rw [reciprocal_at]
  exact fraction_order _ _ _ _ (Common.one_le_succ _) (Common.one_le_succ _) (by ipra_le!)

private theorem mass_bound {m V C d : PTm n}
    (hm : Γ ⊢[PRAAx] le one m) (hv : Γ ⊢[PRAAx] le one V) (hd : Γ ⊢[PRAAx] le d C) :
    Γ ⊢[PRAAx] rationalLE (fraction (d*succ (m*V)) one) (fraction (mass C m V) one) := by
  apply fraction_order _ _ _ _ (le_refl _) (le_refl _)
  have hk := Common.one_le_mul _ _ hm hv
  ipra_le [mass] 𝔞 (succ (m*V)) * sl hd + 𝔞 C * (sl hk + 2 * 𝔞 (m*V))

variable {Δ : List (Fm PTm 1)}

/-- The point is the free variable, so the rank and error parameters
can be arbitrary unary terms. -/
theorem error_budget (g : PTm 2) (J r K m C d : PTm 1)
    (hm : Δ ⊢[PRAAx] le one m) (hd : Δ ⊢[PRAAx] le d C) :
    let A := pw two (d*r)
    let V := exponent A K C m
    let U := mass C m V
    let X := pw two (m*V)
    (Δ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift J) ⟶
      lt (inst2 g (var 0) (Syn.shift (var 0))) (Syn.shift X))) →
    (Δ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift X) ⟶
      le (count g (Syn.shift J) (Syn.shift (var 0)) (var 0)) (Syn.shift d))) →
    (Δ ⊢[PRAAx] rationalLE
      (multiply (product (amplifier g r) J (var 0)) (sum (loss g (K*U) (pw two V)) J (var 0)))
      (fraction one two)) := by
  intro A V U X fit cap
  have hv : Δ ⊢[PRAAx] le one V := by ipra_le [V,exponent] 9 + 𝔞 (num 32*A*K*(C*C)*(m*m))
  have total := transitive (reciprocal_bound g J (var 0) (m*V) d fit cap) (mass_bound hm hv hd)
  have scale := pw_one_le (Γ := Δ) Common.one_le_two V
  have ha := amplifier_bound g r X J (var 0) d fit cap
  have he := sum_bound g (K*U) (pw two V) (J := J) (y := var 0) (U := U)
    (by rw [inst1_var]; exact scale) total
  simp only [inst1_var] at ha he
  refine ReciprocalError.half scale ha he ?_
  ipra_le sl (paid (Γ := Δ) A K C m)

#print axioms reciprocal_bound
#print axioms error_budget

end LeanProofs.IPRA.AnalyticNumberTheory.HarmonicUpper
