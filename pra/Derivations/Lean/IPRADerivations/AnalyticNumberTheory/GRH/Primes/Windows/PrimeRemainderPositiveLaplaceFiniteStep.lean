import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderPositiveLaplaceTailPayment

/-! The zeroth full-window coefficient already pays the positive mass.
Choose the scalar exponential truncation before the disk precision and
retain the cap and a unit error at every later Taylor cutoff. -/

set_option autoImplicit false
set_option maxHeartbeats 630000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderPositiveLaplaceFiniteStep

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit)
open GaussianDominantPairAlgebra (radiusPoint radius_congr)
open GaussianPositiveRadiusFiniteSum (rowBounds)
open GaussianPositiveRealArithmetic (positiveTerms)
open GaussianRationalExponentialTail (cutoff cutoff_positive precisionDenominator)
open GaussianRationalFiniteSum (sum termsEqual multiplyBody multiply_body_at sum_multiply sum_canonical)
open GaussianRationalFubini (column columnBody column_entry)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalSyntheticDivision (qmul_congr qone subst_qone)
open GaussianReciprocalHorner (qmul_one_right)
open GaussianRootSchedule (binaryLength binary_length_correct)
open GaussianScalarExponentialDiagonal (coefficient_zero)
open PrimeRemainderPositiveLaplaceCauchyPayment (cauchyCaps cauchy_at cauchyAt cauchy_term_cap shifted_prefix_cap_from_cauchy)
open PrimeRemainderPositiveLaplaceMoments (entry matrix positive_prefix_order shiftedPrefix subst_entry)
open PrimeRemainderPositiveLaplaceTail (argumentBounds)
open PrimeRemainderPositiveLaplaceTailPayment (later_exponential_quadrature_distance)
open RationalArgmin (rationalLE rationalLE_congr transitive)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The zeroth actual moment is the total original integration weight. -/
theorem zeroth_column_mass (weight argument : PTm 2) (N x : PTm n) :
    Γ ⊢[PRAAx] column (matrix weight argument) zero N x ≐ sum weight N x := by
  have rows : Γ ⊢[PRAAx] column (matrix weight argument) zero N x ≐
      sum (multiplyBody weight) N (pairT qone x) := by
    apply GaussianRationalFiniteSum.sum_congr_bounded
    ipra_enter [i] using [termsEqual,subst_pairT,subst_inst2,PTm.subst_zero,subst_qone]
    let Δ := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift
    have read := congrInst3 (Γ := Δ) (matrix weight argument) (.eqRefl (var 0))
      (fst_pair (zero : PTm (n+1)) (Syn.shift x)) (snd_pair (zero : PTm (n+1)) (Syn.shift x))
    have mat {k : ℕ} (i j y : PTm k) : inst3 (matrix weight argument) i j y = entry weight argument i j y := by
      simp only [matrix,inst3,subst_entry,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
        Matrix.head_cons,Matrix.tail_cons]
    simp only [mat] at read ⊢
    exact read.eqTrans
      ((qmul_congr (.eqRefl _) (coefficient_zero (inst2 argument (var 0) (Syn.shift x)))).eqTrans
        ((qmul_commutative _ qone).eqTrans (multiply_body_at weight qone (var 0) (Syn.shift x)).eqSymm))
  exact rows.eqTrans ((sum_multiply weight qone N x).eqTrans
    ((qmul_commutative _ _).eqTrans (qmul_one_right _ (sum_canonical weight N x))))

/-- The full zeroth coefficient bound also bounds the weight of any
shorter integration window on which the same positive rows are used. -/
theorem mass_cap_from_cauchy (weight argument : PTm 2) (M N J x B p : PTm n)
    (hMN : Γ ⊢[PRAAx] le M N) (hJ : Γ ⊢[PRAAx] le one J)
    (hw : Γ ⊢[PRAAx] positiveTerms weight N x)
    (h : Γ ⊢[PRAAx] cauchyCaps weight argument N J x B p) :
    Γ ⊢[PRAAx] rationalLE (fstT (sum weight M x)) (fstT (radiusPoint (B+one) one)) := by
  have cauchy : Γ ⊢[PRAAx] cauchyAt weight argument zero N x B p := cauchy_at weight argument N J x B p zero h hJ
  have paid : Γ ⊢[PRAAx] le (num 4*zero) p := le_congr (mul_zero (num 4)).eqSymm (.eqRefl _) (zero_le p)
  have combined := transitive cauchy (cauchy_term_cap B p zero paid)
  have mass := rationalLE_congr (congrFst (zeroth_column_mass weight argument N x))
    (congrFst (radius_congr (.eqRefl (B+one)) (pw_zero two))) combined
  exact transitive (positive_prefix_order weight M N x hMN hw) mass

/-- An explicit finite leftward step. The independently chosen disk
precision pays the needed Taylor orders, while the zeroth Cauchy
coefficient pays the later scalar exponential tails. -/
theorem finite_positive_step (weight argument : PTm 2) (M N x B U p k : PTm n)
    (hMN : Γ ⊢[PRAAx] le M N)
    (hw : Γ ⊢[PRAAx] positiveTerms weight N x)
    (ha : Γ ⊢[PRAAx] positiveTerms argument N x)
    (weightRadius : Γ ⊢[PRAAx] rowBounds weight weight M x x)
    (argumentBound : Γ ⊢[PRAAx] argumentBounds argument M x U) :
    let t := binaryLength (B+one)
    let J := cutoff U t
    (Γ ⊢[PRAAx] le (num 4*J) p) →
    (Γ ⊢[PRAAx] cauchyCaps weight argument N J x B p) →
    (Γ ⊢[PRAAx] rationalLE (fstT (shiftedPrefix weight argument M J x)) (fstT (radiusPoint (two*(B+one)) one)) ⋏
      distanceBounded (shiftedPrefix weight argument M (J+k) x) (shiftedPrefix weight argument M J x) one one) := by
  intro t J hp h
  have hJ : Γ ⊢[PRAAx] le one J := cutoff_positive U t
  have mass := mass_cap_from_cauchy weight argument M N J x B p hMN hJ hw h
  have pay : Γ ⊢[PRAAx] le (B+one) (precisionDenominator t) :=
    le_trans (binary_length_correct (B+one)).andE₁ (pw_le_pw_exp Common.one_le_two (le_add_right t (num 3)))
  exact .andI (shifted_prefix_cap_from_cauchy weight argument M N J x B p hMN hw ha hp h)
    (later_exponential_quadrature_distance weight argument M x U t k (B+one) weightRadius argumentBound mass pay)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderPositiveLaplaceFiniteStep
