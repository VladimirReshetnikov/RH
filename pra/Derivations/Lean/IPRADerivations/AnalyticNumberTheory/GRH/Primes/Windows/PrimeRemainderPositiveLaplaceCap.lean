import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderPositiveLaplaceMoments
import IPRADerivations.Analysis.Euler.Integration.Incomplete.IntegerValues.GaussianEulerIncompleteFactorialDenominator
import IPRADerivations.Analysis.Exponential.PositiveAxis.FiniteEstimates.GaussianPositiveExponentialOrder

/-! The finite positive Laplace step has a uniform leftward cap if its
full-window Taylor moments fit a geometrically decaying envelope. -/

set_option autoImplicit false
set_option maxHeartbeats 690000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderPositiveLaplaceCap

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive subst_unit)
open GaussianDominantPairAlgebra (radiusPoint radius_congr radiusNumerator radius_represents subst_radiusPoint)
open GaussianEulerIncompleteFactorialDenominator (radius_add_same radius_rescale)
open GaussianPositiveExponentialOrder (radius_real_representation)
open GaussianPositiveRealArithmetic (positiveTerms)
open GaussianRationalFiniteSum (sum subst_sum)
open GaussianRationalFubini (column columnSumBody columnFirst subst_column column_sum_at column_sum_body_at)
open GaussianRationalHorner (qadd qzero canonical_unique ofGaussian_canonical zero_represents)
open GaussianRationalMetric (comparison_of_cleared)
open GaussianRationalSyntheticBounds (add_monotone)
open GaussianRationalSyntheticDivision (qzero_canonical)
open PrimeRemainderPositiveLaplaceMoments (matrix shiftedPrefix moment_cutoff_order shifted_prefix_as_moments)
open RationalArgmin (rationalLE rationalLE_congr transitive)
open RationalGaussianRealPart (real_add)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def termCap (f : PTm 2) (j x B : PTm n) : Fm PTm n :=
  rationalLE (fstT (inst2 f j x)) (fstT (radiusPoint B (unit j)))
ipra_subst termCap [subst_inst2,subst_radiusPoint,subst_unit]

def termCaps (f : PTm 2) (J x B : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift J) ⟶ termCap f (var 0) (Syn.shift x) (Syn.shift B))
ipra_subst termCaps [Syn.subst_shift,Syn.shift_subst]

private theorem cap_at (f : PTm 2) (J x B j : PTm n)
    (h : Γ ⊢[PRAAx] termCaps f J x B) (hj : Γ ⊢[PRAAx] lt j J) :
    Γ ⊢[PRAAx] termCap f j x B := by
  apply Prf.impE _ hj
  simpa only [termCaps,Fm.subst_imp,subst_lt,subst_termCap,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] using h.allE j

private def dyadicRadius (B j : PTm n) : PTm n := radiusPoint (two*B*pred (unit j)) (unit j)
ipra_subst dyadicRadius [subst_radiusPoint,subst_unit]

private theorem inv_zero (B : PTm n) : Γ ⊢[PRAAx] dyadicRadius B zero ≐ qzero := by
  have den : Γ ⊢[PRAAx] unit (zero : PTm n) ≐ one := pw_zero two
  have num : Γ ⊢[PRAAx] two*B*pred (unit zero) ≐ zero :=
    (congrMul (.eqRefl _) ((congrPred den).eqTrans (pred_succ zero))).eqTrans (mul_zero _)
  exact (radius_congr num den).eqTrans (canonical_unique _ _ (radiusNumerator zero) one
    (ofGaussian_canonical _ _ (le_refl one)) qzero_canonical (le_refl one)
    (radius_represents zero one (le_refl one)) (zero_represents one))

private theorem inv_step (B j : PTm n) :
    Γ ⊢[PRAAx] qadd (dyadicRadius B j) (radiusPoint B (unit j)) ≐ dyadicRadius B (succ j) := by
  let D := unit j
  let V := two*B*pred D
  have hD : Γ ⊢[PRAAx] le one D := unit_positive j
  have next : Γ ⊢[PRAAx] unit (succ j) ≐ D*two := pw_succ two j
  have predNext : Γ ⊢[PRAAx] pred (unit (succ j)) ≐ two*pred D+one :=
    (congrPred (next.eqTrans ((congrMul (RationalIntegerNormalization.positive_form hD) (.eqRefl _)).eqTrans
      (show Γ ⊢[PRAAx] succ (pred D)*two ≐ succ (two*pred D+one) by ipra_ring)))).eqTrans (pred_succ _)
  have numNext : Γ ⊢[PRAAx] (V+B)*two ≐ two*B*pred (unit (succ j)) :=
    (show Γ ⊢[PRAAx] (V+B)*two ≐ two*B*(two*pred D+one) by dsimp only [V]; ipra_ring).eqTrans
      (congrMul (.eqRefl _) predNext.eqSymm)
  exact (radius_add_same V B D hD).eqTrans
    ((radius_rescale (V+B) D two hD Common.one_le_two).eqSymm.eqTrans (radius_congr numNext next.eqSymm))

private def sumLaw (f : PTm 2) (J x B j : PTm n) : Fm PTm n :=
  le j J ⟶ rationalLE (fstT (sum f j x)) (fstT (dyadicRadius B j))
ipra_subst sumLaw [subst_sum,subst_dyadicRadius]

private theorem finite_dyadic_cap (f : PTm 2) (J x B : PTm n) (h : Γ ⊢[PRAAx] termCaps f J x B) :
    Γ ⊢[PRAAx] rationalLE (fstT (sum f J x)) (fstT (radiusPoint (two*B) one)) := by
  have shifted : Γ.map Fm.shift ⊢[PRAAx] termCaps f (Syn.shift J) (Syn.shift x) (Syn.shift B) := by
    simpa only [Fm.shift,subst_termCaps,Syn.shift] using h.shift
  have all : Γ ⊢[PRAAx] .all (sumLaw f (Syn.shift J) (Syn.shift x) (Syn.shift B) (var 0)) := by
    ipra_qfind (by simp [sumLaw,rationalLE,Fm.QF,le_QF]) [subst_sumLaw]
    · apply Prf.impI
      exact rationalLE_congr (congrFst (GaussianRationalFiniteSum.sum_zero f x)).eqSymm (congrFst (inv_zero B)).eqSymm
        (RationalArgmin.reflexive (fstT qzero))
    · unfold sumLaw
      ipra_enter [top] with [available := shifted.wk] using [subst_sumLaw]
      let Δ := le (succ (var 0)) (Syn.shift J) :: sumLaw f (Syn.shift J) (Syn.shift x) (Syn.shift B) (var 0) :: Γ.map Fm.shift
      have entry := cap_at f (Syn.shift J) (Syn.shift x) (Syn.shift B) (var 0) available top
      have previous : Δ ⊢[PRAAx] sumLaw f (Syn.shift J) (Syn.shift x) (Syn.shift B) (var 0) := Prf.hyp1
      have ih := previous.impE (le_trans (le_succ_self (var 0)) top)
      have left := (congrFst (GaussianRationalFiniteSum.sum_succ (Γ := Δ) f (var 0) (Syn.shift x))).eqTrans (real_add _ _)
      have right := (congrFst (inv_step (Γ := Δ) (Syn.shift B) (var 0))).eqSymm.eqTrans (real_add _ _)
      exact rationalLE_congr left.eqSymm right.eqSymm (add_monotone _ _ _ _ ih entry)
  have final : Γ ⊢[PRAAx] sumLaw f J x B J := by
    ipra_simpa_inst [subst_sumLaw] using all.allE J
  have compare : Γ ⊢[PRAAx] rationalLE (fstT (dyadicRadius B J)) (fstT (radiusPoint (two*B) one)) := by
    let D := unit J
    have hD : Γ ⊢[PRAAx] le one D := unit_positive J
    have hP : Γ ⊢[PRAAx] le (pred D) D := le_congr (.eqRefl _) (RationalIntegerNormalization.positive_form hD).eqSymm
      (le_succ_self (pred D))
    exact comparison_of_cleared _ _ _ _ D one hD (le_refl one)
      (radius_real_representation (two*B*pred D) D hD) (radius_real_representation (two*B) one (le_refl one))
      (le_congr (one_mul _).eqSymm (.eqRefl _) (mul_le_mul_left (two*B) hP))
  exact transitive (final.impE (le_refl J)) compare

/-- A finite analytically derived cap on each full-window Taylor
moment bounds the actual positive leftward exponential polynomial on
any shorter integration window by twice the common cap. -/
theorem shifted_prefix_cap (weight argument : PTm 2) (M N J x B : PTm n)
    (hMN : Γ ⊢[PRAAx] le M N) (hw : Γ ⊢[PRAAx] positiveTerms weight N x)
    (ha : Γ ⊢[PRAAx] positiveTerms argument N x)
    (caps : Γ ⊢[PRAAx] termCaps (columnSumBody (matrix weight argument)) J (pairT N x) B) :
    Γ ⊢[PRAAx] rationalLE (fstT (shiftedPrefix weight argument M J x)) (fstT (radiusPoint (two*B) one)) := by
  let a := matrix weight argument
  let f := columnSumBody a
  have smaller : Γ ⊢[PRAAx] termCaps f J (pairT M x) B := by
    unfold termCaps
    ipra_enter [j] with [hMN,hw,ha,caps] using [subst_termCaps,GaussianPositiveRealArithmetic.subst_positiveTerms,subst_pairT]
    let Δ := lt (var 0) (Syn.shift J) :: Γ.map Fm.shift
    have bound := cap_at (Γ := Δ) f (Syn.shift J) (pairT (Syn.shift N) (Syn.shift x)) (Syn.shift B) (var 0) caps j
    have big := rationalLE_congr (congrFst (column_sum_at a (var 0) (Syn.shift N) (Syn.shift x))) (.eqRefl _) bound
    have small := moment_cutoff_order weight argument (var 0) (Syn.shift M) (Syn.shift N) (Syn.shift x) hMN hw ha
    have read := column_sum_at (Γ := Δ) a (var 0) (Syn.shift M) (Syn.shift x)
    unfold termCap
    exact rationalLE_congr (congrFst read).eqSymm (.eqRefl _) (transitive small big)
  have total := finite_dyadic_cap f J (pairT M x) B smaller
  exact rationalLE_congr (congrFst (shifted_prefix_as_moments weight argument M J x)).eqSymm (.eqRefl _) total

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderPositiveLaplaceCap
