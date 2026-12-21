import IPRADerivations.Core.PredecessorBounds
import IPRADerivations.Foundations.BoundedInductTactic
import IPRADerivations.Analysis.Polynomials.Coefficients.NamedCoefficients.GaussianCoefficientNameBounds
import IPRADerivations.Analysis.RationalArithmetic.Powers.GaussianPowers.GaussianRationalPowerDifference
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.GaussianRationalFiniteSum

/-!
# Bounds for Gaussian rational sums with geometric decay

A radius of `A/(D*8^i)` on the first `N` rows gives the finite geometric bound
`8*A*(8^N-1)/(7*D*8^N)` and hence the uniform bound `8*A/(7*D)`. The induction
carries `A` in the numerator, so the result also covers zero caps. The
unit-numerator estimates follow by specializing to `A = 1`.
-/

set_option autoImplicit false
set_option maxHeartbeats 300000

namespace LeanProofs.IPRA.Analysis.GaussianGeometricSumBounds

open_ipra
open GaussianRationalFiniteSum (sum)
open GaussianRationalMetric (bounded subst_bounded)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalHorner (qzero positive_product)
open GaussianRationalPowerDifference (bounded_sum_same)
open GaussianCoefficientNameBounds (bounded_radius_mono)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def cappedDecay (f : PTm 2) (i x A D : PTm n) : Fm PTm n :=
  bounded (inst2 f i x) A (D * pw (num 8) i)

def decay (f : PTm 2) (i x D : PTm n) : Fm PTm n :=
  cappedDecay f i x one D

ipra_subst [cappedDecay, decay] [subst_bounded, subst_inst2]

private def prefixBound (f : PTm 2) (N x A D : PTm n) : Fm PTm n :=
  bounded (sum f N x) (num 8 * A * pred (pw (num 8) N)) (num 7 * D * pw (num 8) N)

ipra_subst prefixBound [subst_bounded, GaussianRationalFiniteSum.subst_sum]

private theorem seven_positive : Γ ⊢[PRAAx] le one (num 7) :=
  le_of_eq_add (d := num 6) (by ipra_ring)

private theorem eight_positive : Γ ⊢[PRAAx] le one (num 8) :=
  le_of_eq_add (d := num 7) (by ipra_ring)

private theorem denominator_positive (D N : PTm n) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] le one (num 7 * D * pw (num 8) N) :=
  positive_product _ _ (positive_product _ _ seven_positive hD)
    (GaussianFactorBudget.power_positive _ _ eight_positive)

private theorem prefix_zero (f : PTm 2) (x A D : PTm n) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] prefixBound f zero x A D := by
  unfold prefixBound
  apply bound_congr (GaussianRationalFiniteSum.sum_zero f x).eqSymm (.eqRefl _) (.eqRefl _)
  apply (GaussianRationalMetric.bounded_iff qzero ComplexLogarithmRemainder.zeroCode one _ _
    (le_refl _) (denominator_positive D zero hD)
    (GaussianRationalHorner.ofGaussian_represents _ _ (le_refl _))).iffMpr
  exact le_congr ((congrMul (.eqRefl _) ComplexLogarithmRemainder.normSq_zero).eqTrans
    (mul_zero _)).eqSymm (.eqRefl _) (zero_le _)

private theorem prefix_step (f : PTm 2) (N x A D : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (hterm : Γ ⊢[PRAAx] cappedDecay f N x A D) (ih : Γ ⊢[PRAAx] prefixBound f N x A D) :
    Γ ⊢[PRAAx] prefixBound f (succ N) x A D := by
  let E := pw (num 8) N
  let En := pw (num 8) (succ N)
  have hE : Γ ⊢[PRAAx] le one E := GaussianFactorBudget.power_positive _ _ eight_positive
  have den := denominator_positive D N hD
  have denNext := denominator_positive D (succ N) hD
  have scale : Γ ⊢[PRAAx] A*(num 7*D*E) ≐ num 7*A*(D*E) := by ipra_ring
  have hEntry : Γ ⊢[PRAAx] bounded (inst2 f N x) (num 7 * A) (num 7 * D * E) :=
    bounded_radius_mono _ _ _ _ _ (positive_product _ _ hD hE) den
      (le_congr scale.eqSymm (.eqRefl _) (le_refl _)) hterm
  have hs := bounded_sum_same _ _ _ _ _ den ih hEntry
  have hPred : Γ ⊢[PRAAx] pred En ≐ num 8 * pred E + num 7 := by
    have e : Γ ⊢[PRAAx] En ≐ E * num 8 := pw_succ _ _
    have old : Γ ⊢[PRAAx] E ≐ succ (pred E) := Common.pos_of_one_le hE
    apply (congrPred (e.eqTrans ((congrMul old (.eqRefl _)).eqTrans
      (show Γ ⊢[PRAAx] succ (pred E)*num 8 ≐ succ (num 8*pred E+num 7) by ipra_ring)))).eqTrans
    exact pred_succ _
  unfold prefixBound
  refine bound_congr (GaussianRationalFiniteSum.sum_succ f N x).eqSymm (.eqRefl _) (.eqRefl _) ?_
  apply bounded_radius_mono _ (num 8*A*pred E + num 7*A) (num 7 * D * E)
    (num 8*A*pred En) (num 7 * D * En) den denNext ?_ hs
  have eq : Γ ⊢[PRAAx] En ≐ E * num 8 := pw_succ _ _
  ipra_rw [hPred, eq]
  exact le_congr (by ipra_ring) (.eqRefl _) (le_refl _)

/-- The finite geometric estimate only needs the rows below the given cutoff. -/
theorem partial_sum_capped_on (f : PTm 2) (N x A D : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      cappedDecay f (var 0) (Syn.shift x) (Syn.shift A) (Syn.shift D))) :
    Γ ⊢[PRAAx] bounded (sum f N x) (num 8 * A * pred (pw (num 8) N)) (num 7 * D * pw (num 8) N) := by
  change Γ ⊢[PRAAx] prefixBound f N x A D
  ipra_induct_upto N (by simp [prefixBound, bounded, RationalArgmin.rationalLE, le_QF])
    using [subst_prefixBound]
  · exact prefix_zero f x A D hD
  · exact prefix_step f (var 0) (Syn.shift x) (Syn.shift A) (Syn.shift D)
      (Order.shift_one_le hD).wk.wk (h.allOpen.wk.wk.impE Prf.hyp0) Prf.hyp1

/-- A bound independent of the cutoff for any common numerator cap, including zero. -/
theorem sum_capped_on (f : PTm 2) (N x A D : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      cappedDecay f (var 0) (Syn.shift x) (Syn.shift A) (Syn.shift D))) :
    Γ ⊢[PRAAx] bounded (sum f N x) (num 8 * A) (num 7 * D) := by
  apply bounded_radius_mono _ _ _ _ _ (denominator_positive D N hD)
    (positive_product _ _ seven_positive hD) ?_ (partial_sum_capped_on f N x A D hD h)
  exact le_congr (by ipra_ring) (by ipra_ring)
    (mul_le_mul_right (num 8 * A * (num 7 * D)) (Common.predecessor_le (pw (num 8) N)))

private theorem unit_rows (f : PTm 2) (N x D : PTm n)
    (h : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶ decay f (var 0) (Syn.shift x) (Syn.shift D))) :
    Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      cappedDecay f (var 0) (Syn.shift x) (Syn.shift one) (Syn.shift D)) := by
  simpa only [decay, Syn.shift, InductTactics.subst_one] using h

/-- The finite geometric bound for an arbitrary Gaussian rational fold. -/
theorem partial_sum_bound (f : PTm 2) (N x D : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] .all (decay f (var 0) (Syn.shift x) (Syn.shift D))) :
    Γ ⊢[PRAAx] bounded (sum f N x) (num 8 * pred (pw (num 8) N)) (num 7 * D * pw (num 8) N) :=
  bound_congr (.eqRefl _) (congrMul (Common.mul_one_right (num 8)) (.eqRefl _)) (.eqRefl _)
    (partial_sum_capped_on f N x one D hD (unit_rows f N x D (.allI (.impI h.allOpen.wk))))

/-- Only rows below the finite cutoff need geometric decay. -/
theorem sum_bound_on (f : PTm 2) (N x D : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶ decay f (var 0) (Syn.shift x) (Syn.shift D))) :
    Γ ⊢[PRAAx] bounded (sum f N x) (num 8) (num 7 * D) :=
  bound_congr (.eqRefl _) (Common.mul_one_right (num 8)) (.eqRefl _)
    (sum_capped_on f N x one D hD (unit_rows f N x D h))

/-- A uniform bound valid even for a zero-length truncation. -/
theorem sum_bound (f : PTm 2) (N x D : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] .all (decay f (var 0) (Syn.shift x) (Syn.shift D))) :
    Γ ⊢[PRAAx] bounded (sum f N x) (num 8) (num 7 * D) :=
  sum_bound_on f N x D hD (.allI (.impI h.allOpen.wk))

#print axioms partial_sum_capped_on
#print axioms sum_capped_on

end LeanProofs.IPRA.Analysis.GaussianGeometricSumBounds
