import IPRADerivations.Analysis.Integration.Moments.Even.GaussianFourierEvenCoefficient

/-! Integrating the odd Taylor rows against the Gaussian with the
extra linear factor yields the original even series times `z/2`. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianFourierOddCoefficient

open_ipra
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianCompactRiemannName (fraction_congr)
open GaussianCompactRiemannSplit (fraction_cancel)
open GaussianEulerDampedTimeRate (fraction_product)
open GaussianFourierEvenCoefficient (transformedInput subst_transformedInput inverse_factorial_fraction even_taylor_coefficient)
open GaussianGammaHalfRisingFactorial (value factorialValue subst_factorialValue factorial_formula)
open GaussianPositiveRationalLogarithm (fraction subst_fraction)
open GaussianRationalFiniteSum (sum multiplyBody multiply_body_at sum_multiply)
open GaussianRationalHorner (qmul subst_qmul positive_product)
open GaussianRationalPolynomialExponential (scalarBody scalar_body_at inverseFactorial factorial_positive)
open GaussianRationalPowerAlgebra (qmul_commutative qmul_shuffle)
open GaussianRationalReciprocal (power power_succ)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianReciprocalHorner (qmul_associative)
open LeanProofs.IPRA.Probability.NormalMoments (df df_succ)
open Products (fact)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def half : PTm n := fraction one two

ipra_subst half [subst_fraction]

private theorem next_moment_multiplier (j : PTm n) :
    Γ ⊢[PRAAx] factorialValue (succ j) ≐ qmul (factorialValue j) (fraction (succ (two*j)) two) := by
  exact (factorial_formula (succ j)).eqSymm.eqTrans
    ((fraction_congr _ _ _ _ (df_succ j) (pw_succ two j)).eqTrans
      ((fraction_product (df j) (unit j) (succ (two*j)) two (unit_positive j) Common.one_le_two).eqSymm.eqTrans
        (qmul_congr (factorial_formula j) (.eqRefl _))))

private theorem inverse_factorial_step (j : PTm n) :
    Γ ⊢[PRAAx] qmul (inverseFactorial (succ j)) (fraction (succ j) two) ≐ qmul half (inverseFactorial j) := by
  let F := fact j
  have hF := factorial_positive (Γ := Γ) j
  have hJ := Common.one_le_succ (Γ := Γ) j
  have h2 := Common.one_le_two (Γ := Γ) (n := n)
  have first := (qmul_congr (inverse_factorial_fraction (succ j)) (.eqRefl _)).eqTrans
    (fraction_product one (fact (succ j)) (succ j) two (factorial_positive (succ j)) h2)
  have fact_next : Γ ⊢[PRAAx] fact (succ j)*two ≐ succ j*(two*F) := by
    exact (congrMul (fact_succ j zero) (.eqRefl two)).eqTrans (by ipra_ring)
  have cancel := (fraction_congr _ _ _ _ (mul_comm one (succ j)) fact_next).eqTrans
    (fraction_cancel (succ j) one (two*F) hJ (positive_product _ _ h2 hF))
  have second := (qmul_congr (Γ := Γ) (.eqRefl half) (inverse_factorial_fraction j)).eqTrans
    ((fraction_product one two one F h2 hF).eqTrans (fraction_congr _ _ _ _ (one_mul one) (.eqRefl _)))
  exact first.eqTrans (cancel.eqTrans second.eqSymm)

/-- The integrated odd Taylor row for `x exp(-x²)` is an even Fourier
row at `z²/4` multiplied by the original linear factor `z/2`. -/
theorem odd_taylor_coefficient (z j : PTm n) :
    Γ ⊢[PRAAx] qmul (inst2 scalarBody (succ (two*j)) z) (factorialValue (succ j)) ≐
      qmul (qmul half z) (inst2 scalarBody j (transformedInput z)) := by
  rw [scalar_body_at]
  let t := two*j
  let a := inverseFactorial (succ t)
  let b := power z t
  let c := factorialValue j
  let d := fraction (succ t) two
  let e := inverseFactorial t
  have rearrange := (qmul_associative (Γ := Γ) b z c).eqTrans
    ((qmul_congr (.eqRefl b) (qmul_commutative z c)).eqTrans
      ((qmul_associative b c z).eqSymm.eqTrans (qmul_commutative (qmul b c) z)))
  have even : Γ ⊢[PRAAx] qmul (qmul e b) c ≐ inst2 scalarBody j (transformedInput z) := by
    simpa only [scalar_body_at, e, b, t, c] using even_taylor_coefficient (Γ := Γ) z j
  exact (qmul_congr (qmul_congr (.eqRefl a) (power_succ z t))
    ((next_moment_multiplier j).eqTrans (qmul_commutative c d))).eqTrans
    ((qmul_shuffle a (qmul b z) d c).eqTrans
      ((qmul_congr (inverse_factorial_step t) rearrange).eqTrans
        ((qmul_shuffle half e z (qmul b c)).eqTrans
          (qmul_congr (.eqRefl _) ((qmul_associative e b c).eqSymm.eqTrans even)))))

/-- One odd exponential row is paired with the next even moment, as
required by the extra linear factor in the Gaussian integrand. -/
def momentBody : PTm 2 :=
  let w := fstT (var 1)
  let z := sndT (var 1)
  let j := var 0
  qmul (inst2 scalarBody (succ (two*j)) z) (qmul (factorialValue (succ j)) w)

private theorem moment_row (z w j : PTm n) :
    Γ ⊢[PRAAx] inst2 momentBody j (pairT w z) ≐
      inst2 (multiplyBody scalarBody) j (pairT (qmul w (qmul half z)) (transformedInput z)) := by
  let t := pairT w z
  have read : inst2 momentBody j t =
      qmul (inst2 scalarBody (succ (two*j)) (sndT t)) (qmul (factorialValue (succ j)) (fstT t)) := by
    change Syn.subst ![j,t] (qmul (inst2 scalarBody (succ (two*var 0)) (sndT (var 1)))
      (qmul (factorialValue (succ (var 0))) (fstT (var 1)))) = _
    simp only [subst_qmul, subst_inst2, subst_factorialValue, subst_fstT, subst_sndT, PTm.subst_mul,
      ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero, Syn.subst_var,
      Matrix.cons_val_zero, Matrix.cons_val_one, two, one]
  change Γ ⊢[PRAAx] inst2 momentBody j t ≐ _
  rw [read]
  have a := congrInst2 (Γ := Γ) scalarBody (.eqRefl (succ (two*j))) (snd_pair w z)
  have b := qmul_congr (.eqRefl (factorialValue (succ j))) (fst_pair (Γ := Γ) w z)
  let T := inst2 scalarBody (succ (two*j)) z
  let M := factorialValue (succ j)
  let L := qmul half z
  let R := inst2 scalarBody j (transformedInput z)
  exact (qmul_congr a b).eqTrans ((qmul_associative T M w).eqSymm.eqTrans
    ((qmul_commutative (qmul T M) w).eqTrans
      ((qmul_congr (.eqRefl w) (odd_taylor_coefficient z j)).eqTrans
        ((qmul_associative w L R).eqSymm.eqTrans (multiply_body_at scalarBody (qmul w L) j (transformedInput z)).eqSymm))))

/-- Factor the common Gaussian moment and the linear Fourier multiplier
out of the finite integrated parity-one Taylor series. -/
theorem odd_taylor_moment_sum (z w N : PTm n) :
    Γ ⊢[PRAAx] sum momentBody N (pairT w z) ≐ qmul (qmul w (qmul half z)) (sum scalarBody N (transformedInput z)) := by
  refine (GaussianRationalFiniteSum.sum_congr_bounded momentBody (multiplyBody scalarBody) N
    (pairT w z) (pairT (qmul w (qmul half z)) (transformedInput z)) ?_).eqTrans
      (sum_multiply scalarBody (qmul w (qmul half z)) N (transformedInput z))
  ipra_enter [_live] using [subst_pairT, subst_qmul, subst_half, subst_transformedInput]
  exact moment_row (Syn.shift z) (Syn.shift w) (var 0)

#print axioms odd_taylor_moment_sum

#print axioms odd_taylor_coefficient

end LeanProofs.IPRA.Analysis.GaussianFourierOddCoefficient
