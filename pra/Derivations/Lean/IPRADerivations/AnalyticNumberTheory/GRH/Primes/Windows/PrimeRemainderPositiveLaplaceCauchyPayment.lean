import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderPositiveLaplaceCap

/-! The inner disk coefficient error and outer disk coefficient cap
pay the geometric envelope used by the positive finite Laplace step. -/

set_option autoImplicit false
set_option maxHeartbeats 560000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderPositiveLaplaceCauchyPayment

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive subst_unit)
open GaussianDominantPairAlgebra (radiusPoint subst_radiusPoint)
open GaussianEulerIncompleteFactorialDenominator (radius_add_same)
open GaussianPositiveExponentialOrder (radius_real_representation)
open GaussianPositiveRealArithmetic (positiveTerms)
open GaussianRationalFubini (column columnSumBody subst_column column_sum_at column_sum_body_at)
open GaussianRationalHorner (qadd subst_qadd)
open GaussianRationalMetric (comparison_of_cleared)
open GaussianRationalSyntheticBounds (add_monotone)
open PrimeRemainderPositiveLaplaceCap (shifted_prefix_cap termCap termCaps)
open PrimeRemainderPositiveLaplaceMoments (matrix shiftedPrefix)
open RationalArgmin (rationalLE rationalLE_congr transitive)
open RationalGaussianRealPart (real_add)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem radius_order (A B C D : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hD : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] le (D*A) (C*B)) :
    Γ ⊢[PRAAx] rationalLE (fstT (radiusPoint A B)) (fstT (radiusPoint C D)) :=
  comparison_of_cleared _ _ _ _ B D hB hD
    (radius_real_representation A B hB) (radius_real_representation C D hD) h

/-- At shift `2w`, the two disk estimates contribute `B/4^j` and
`8^j/2^p` to one term. A precision of `4j` pays the combined dyadic cap. -/
theorem cauchy_term_cap (B p j : PTm n) (hp : Γ ⊢[PRAAx] le (num 4*j) p) :
    Γ ⊢[PRAAx] rationalLE
      (fstT (qadd (radiusPoint B (unit (two*j))) (radiusPoint (unit (num 3*j)) (unit p))))
      (fstT (radiusPoint (B+one) (unit j))) := by
  let D := unit j
  have hD : Γ ⊢[PRAAx] le one D := unit_positive j
  have double : Γ ⊢[PRAAx] le j (two*j) :=
    le_congr (one_mul j) (.eqRefl _) (mul_le_mul_right j Common.one_le_two)
  have first := radius_order B (unit (two*j)) B D (unit_positive _) hD
    (le_congr (mul_comm B D) (.eqRefl _) (mul_le_mul_left B (pw_le_pw_exp Common.one_le_two double)))
  have powers : Γ ⊢[PRAAx] D*unit (num 3*j) ≐ unit (num 4*j) :=
    (pw_add two j (num 3*j)).eqSymm.eqTrans (congrAp2 powF (by ipra_ring) (.eqRefl two))
  have second := radius_order (unit (num 3*j)) (unit p) one D (unit_positive p) hD
    (le_congr powers.eqSymm (one_mul _).eqSymm (pw_le_pw_exp Common.one_le_two hp))
  have r := (congrFst (radius_add_same B one D hD)).eqSymm.eqTrans (real_add _ _)
  exact rationalLE_congr (real_add _ _).eqSymm r.eqSymm (add_monotone _ _ _ _ first second)

private def cauchyAt (weight argument : PTm 2) (j N x B p : PTm n) : Fm PTm n :=
  rationalLE (fstT (column (matrix weight argument) j N x))
    (fstT (qadd (radiusPoint B (unit (two*j))) (radiusPoint (unit (num 3*j)) (unit p))))
ipra_subst cauchyAt [subst_column,subst_qadd,subst_radiusPoint,subst_unit]

/-- A bounded table of moment comparisons supplied by the two
coefficient estimates at the current analytic disk. -/
def cauchyCaps (weight argument : PTm 2) (N J x B p : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift J) ⟶ cauchyAt weight argument (var 0) (Syn.shift N) (Syn.shift x) (Syn.shift B) (Syn.shift p))
ipra_subst cauchyCaps [Syn.subst_shift,Syn.shift_subst]

private theorem cauchy_at (weight argument : PTm 2) (N J x B p j : PTm n)
    (h : Γ ⊢[PRAAx] cauchyCaps weight argument N J x B p) (hj : Γ ⊢[PRAAx] lt j J) :
    Γ ⊢[PRAAx] cauchyAt weight argument j N x B p := by
  apply Prf.impE _ hj
  simpa only [cauchyCaps,Fm.subst_imp,subst_lt,subst_cauchyAt,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] using h.allE j

/-- The supplied coefficient estimates imply the actual shorter-window
Laplace Taylor cap at the report's explicit precision, in iPRA. -/
theorem shifted_prefix_cap_from_cauchy (weight argument : PTm 2) (M N J x B p : PTm n)
    (hMN : Γ ⊢[PRAAx] le M N) (hw : Γ ⊢[PRAAx] positiveTerms weight N x)
    (ha : Γ ⊢[PRAAx] positiveTerms argument N x) (hp : Γ ⊢[PRAAx] le (num 4*J) p)
    (h : Γ ⊢[PRAAx] cauchyCaps weight argument N J x B p) :
    Γ ⊢[PRAAx] rationalLE (fstT (shiftedPrefix weight argument M J x)) (fstT (radiusPoint (two*(B+one)) one)) := by
  apply shifted_prefix_cap weight argument M N J x (B+one) hMN hw ha
  unfold termCaps
  ipra_enter [j] with [hp,h] using [subst_cauchyCaps,PrimeRemainderPositiveLaplaceCap.subst_termCap,subst_pairT,subst_column]
  let Δ := lt (var 0) (Syn.shift J) :: Γ.map Fm.shift
  have paid : Δ ⊢[PRAAx] le (num 4*var 0) (Syn.shift p) :=
    le_trans (mul_le_mul_left (num 4) (le_of_lt j)) hp
  have near := cauchy_at weight argument (Syn.shift N) (Syn.shift J) (Syn.shift x) (Syn.shift B) (Syn.shift p) (var 0) h j
  have read := column_sum_at (Γ := Δ) (matrix weight argument) (var 0) (Syn.shift N) (Syn.shift x)
  unfold termCap
  exact rationalLE_congr (congrFst read).eqSymm (.eqRefl _)
    (transitive near (cauchy_term_cap (Syn.shift B) (Syn.shift p) (var 0) paid))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderPositiveLaplaceCauchyPayment
