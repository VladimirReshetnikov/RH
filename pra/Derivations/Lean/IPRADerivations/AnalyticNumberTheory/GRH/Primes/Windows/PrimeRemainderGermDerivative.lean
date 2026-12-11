import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderGermPolynomial
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderShiftedQuotientJet
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Core.OrderTactics
import IPRADerivations.Core.RewriteTactics
import IPRADerivations.Analysis.RationalArithmetic.Distances.MetricTactics

/-! Propagate the original center-chart coefficient and denominator bounds to
the actual canceled polynomials and their computed jet on the cubic mesh. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderGermDerivative

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianRationalHorner (horner horner_succ evaluate qzero positive_product)
open GaussianRationalMetric (bounded subst_bounded)
open GaussianRationalReciprocal (bounded_product_one bounded_difference_one)
open GaussianRationalPowerDifference (bounded_sum_one)
open GaussianCoefficientNameBounds (bounded_radius_mono_one)
open GaussianEuclideanResidualRadius (coefficientBounds coefficient_at)
open GaussianMonicResidualRadius (zero_bounded)
open GaussianRationalSyntheticDivision (quotient quotient_length quotient_lookup qmul_zero_right qadd_congr)
open GaussianRationalLinearProduct (padded_inside padded_outside)
open GaussianRationalPolynomialBuffers (leftPad pad_length pad_lookup pad_coefficient_after pad_coefficient_before
  appendZero append_length append_lookup added added_length added_lookup)
open GaussianRationalCoefficientScaling (scaled scaled_lookup scaled_length)
open GaussianRationalGridCoefficientEquality (difference difference_length difference_coefficient)
open GaussianRationalLowerBounds (lower)
open PrimeRemainderGermPolynomial (numerator denominator)
open PrimeRemainderShiftedQuotientJet (derivative derivativeCap meshPoint shiftDenominator)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem zero_prefix_row (C M i : PTm n) (h : Γ ⊢[PRAAx] coefficientBounds C M)
    (hi : Γ ⊢[PRAAx] lt i (length C)) : Γ ⊢[PRAAx] bounded (horner C qzero (succ i)) M one := by
  have e := (horner_succ (Γ := Γ) C qzero i).eqTrans (qadd_congr (qmul_zero_right _) (.eqRefl (entry C i)))
  ipra_bound_congr bounded_sum_one (zero_bounded zero one (le_refl one)) (coefficient_at C M i h hi) with [e.eqSymm]

private theorem zero_evaluation_bound (C d M : PTm n) (hL : Γ ⊢[PRAAx] length C ≐ succ d)
    (h : Γ ⊢[PRAAx] coefficientBounds C M) : Γ ⊢[PRAAx] bounded (evaluate C qzero) M one :=
  GaussianRationalReciprocal.bound_congr (congrAp3 GaussianRationalHorner.hornerF hL (.eqRefl C) (.eqRefl qzero)).eqSymm
    (.eqRefl _) (.eqRefl _) (zero_prefix_row C M d h (lt_congr (.eqRefl _) hL.eqSymm (le_refl (succ d))))

private theorem zero_quotient_bounds (C d M : PTm n) (hL : Γ ⊢[PRAAx] length C ≐ succ d)
    (h : Γ ⊢[PRAAx] coefficientBounds C M) : Γ ⊢[PRAAx] coefficientBounds (quotient C qzero d) M := by
  unfold coefficientBounds
  ipra_enter [hi] with [hL, h] using [subst_length, GaussianRationalSyntheticDivision.subst_quotient,
    GaussianRationalHorner.subst_qzero, PTm.subst_succ]
  have k := lt_congr (.eqRefl (var 0)) (quotient_length _ _ _) hi
  exact GaussianRationalReciprocal.bound_congr (quotient_lookup _ _ _ (var 0) k).eqSymm
    (.eqRefl _) (.eqRefl _) (zero_prefix_row _ _ (var 0) h
      (lt_congr (.eqRefl _) hL.eqSymm (lt_of_lt_of_le k (le_succ_self _))))

private theorem leading_zeros_bound (C T M : PTm n) (h : Γ ⊢[PRAAx] coefficientBounds C M) :
    Γ ⊢[PRAAx] coefficientBounds (leftPad C T) M := by
  unfold coefficientBounds
  ipra_enter [hi] with [h] using [subst_length, GaussianRationalPolynomialBuffers.subst_leftPad]
  let i : PTm (n+1) := var 0
  let C' := Syn.shift C
  let T' := Syn.shift T
  have hi' := lt_congr (.eqRefl _) (pad_length C' T') hi
  have atEntry := pad_lookup C' T' i hi'
  refine .orE (lt_or_le i T') ?_ ?_
  · exact GaussianRationalReciprocal.bound_congr (atEntry.wk.eqTrans (pad_coefficient_before _ _ _ Prf.hyp0)).eqSymm
      (.eqRefl _) (.eqRefl _) (zero_bounded _ _ (le_refl _))
  · let Δ := le T' i :: lt i (length (leftPad C' T')) :: Γ.map Fm.shift
    let j := monus i T'
    have grow : Δ ⊢[PRAAx] le (T'+succ j) (T'+length C') :=
      le_congr ((congrSucc (eq_add_of_le (Prf.hyp0 : Δ ⊢[PRAAx] le T' i))).eqTrans (add_succ T' j).eqSymm)
        (.eqRefl _) hi'.wk
    have live : Δ ⊢[PRAAx] lt j (length C') := by ipra_le! with [grow]
    exact GaussianRationalReciprocal.bound_congr (atEntry.wk.eqTrans (pad_coefficient_after _ _ _ Prf.hyp0)).eqSymm
      (.eqRefl _) (.eqRefl _) (coefficient_at C' (Syn.shift M) j h.wk live)

private theorem trailing_zero_bound (C M : PTm n) (h : Γ ⊢[PRAAx] coefficientBounds C M) :
    Γ ⊢[PRAAx] coefficientBounds (appendZero C) M := by
  unfold coefficientBounds
  ipra_enter [hi] with [h] using [subst_length, GaussianRationalPolynomialBuffers.subst_appendZero]
  let i : PTm (n+1) := var 0
  let C' := Syn.shift C
  have atEntry := append_lookup C' i (Order.le_of_lt_succ (lt_congr (.eqRefl _) (append_length _) hi))
  refine .orE (lt_or_le i (length C')) ?_ ?_
  · exact GaussianRationalReciprocal.bound_congr (atEntry.wk.eqTrans (padded_inside _ _ _ Prf.hyp0)).eqSymm
      (.eqRefl _) (.eqRefl _) (coefficient_at C' (Syn.shift M) i h.wk Prf.hyp0)
  · exact GaussianRationalReciprocal.bound_congr (atEntry.wk.eqTrans (padded_outside _ _ _ Prf.hyp0)).eqSymm
      (.eqRefl _) (.eqRefl _) (zero_bounded _ _ (le_refl _))

private theorem scaled_bounds (C q M B : PTm n) (h : Γ ⊢[PRAAx] coefficientBounds C M)
    (hq : Γ ⊢[PRAAx] bounded q B one) : Γ ⊢[PRAAx] coefficientBounds (scaled C q) (B*M) := by
  unfold coefficientBounds
  ipra_enter [hi] with [h, qs := hq] using [subst_bounded, subst_length, PTm.subst_mul,
    GaussianRationalCoefficientScaling.subst_scaled, PTm.subst_succ, PTm.subst_zero]
  have k := lt_congr (.eqRefl (var 0)) (scaled_length _ _) hi
  ipra_bound_congr bounded_product_one qs (coefficient_at _ _ (var 0) h k)
    with [(scaled_lookup (Syn.shift C) (Syn.shift q) (var 0) k).eqSymm]

private theorem added_bounds (C D L M B : PTm n)
    (lc : Γ ⊢[PRAAx] length C ≐ L) (ld : Γ ⊢[PRAAx] length D ≐ L)
    (hc : Γ ⊢[PRAAx] coefficientBounds C M) (hd : Γ ⊢[PRAAx] coefficientBounds D B) :
    Γ ⊢[PRAAx] coefficientBounds (added C D L) (M+B) := by
  unfold coefficientBounds
  ipra_enter [hi] with [lc, ld, hc, hd] using [subst_length, PTm.subst_add,
    GaussianRationalPolynomialBuffers.subst_added]
  have k := lt_congr (.eqRefl (var 0)) (added_length _ _ _) hi
  have cs := coefficient_at _ _ (var 0) hc (lt_congr (.eqRefl _) lc.eqSymm k)
  have ds := coefficient_at _ _ (var 0) hd (lt_congr (.eqRefl _) ld.eqSymm k)
  ipra_bound_congr bounded_sum_one cs ds with [(added_lookup (Syn.shift C) (Syn.shift D) (Syn.shift L) (var 0) k).eqSymm]

private theorem difference_bounds (C D d M B : PTm n)
    (lc : Γ ⊢[PRAAx] length C ≐ succ d) (ld : Γ ⊢[PRAAx] length D ≐ succ d)
    (hc : Γ ⊢[PRAAx] coefficientBounds C M) (hd : Γ ⊢[PRAAx] coefficientBounds D B) :
    Γ ⊢[PRAAx] coefficientBounds (difference C D d) (M+B) := by
  unfold coefficientBounds
  ipra_enter [hi] with [lc, ld, hc, hd] using [subst_length, PTm.subst_add, PTm.subst_succ,
    GaussianRationalGridCoefficientEquality.subst_difference]
  have k := lt_congr (.eqRefl (var 0)) (difference_length _ _ _) hi
  have cs := coefficient_at _ _ (var 0) hc (lt_congr (.eqRefl _) lc.eqSymm k)
  have ds := coefficient_at _ _ (var 0) hd (lt_congr (.eqRefl _) ld.eqSymm k)
  ipra_bound_congr bounded_difference_one cs ds
    with [(difference_coefficient (Syn.shift C) (Syn.shift D) (Syn.shift d) (var 0) ld (Order.le_of_lt_succ k)).eqSymm]

private theorem bounds_mono (C M B : PTm n) (h : Γ ⊢[PRAAx] coefficientBounds C M)
    (hm : Γ ⊢[PRAAx] le M B) : Γ ⊢[PRAAx] coefficientBounds C B := by
  unfold coefficientBounds
  ipra_enter [hi] with [h, hm] using [subst_length]
  exact bounded_radius_mono_one hm (coefficient_at _ _ (var 0) h hi)

/-- A common coefficient cap for both canceled chart polynomials. -/
def coefficientCap (M : PTm n) : PTm n := M*M+M*(M+M)

theorem numerator_coefficients (P Q dP dQ M : PTm n)
    (lp : Γ ⊢[PRAAx] length P ≐ succ dP) (lq : Γ ⊢[PRAAx] length Q ≐ succ dQ)
    (hp : Γ ⊢[PRAAx] coefficientBounds P M) (hq : Γ ⊢[PRAAx] coefficientBounds Q M) :
    Γ ⊢[PRAAx] coefficientBounds (numerator P Q dP dQ) (coefficientCap M) := by
  let P₁ := quotient P qzero dP
  let Q₁ := quotient Q qzero dQ
  let F := leftPad Q₁ one
  let E := added F Q (succ dQ)
  let L := scaled P₁ (evaluate Q qzero)
  let R := scaled E (evaluate P qzero)
  let A := leftPad L (succ dQ)
  let B := leftPad R dP
  have fLen : Γ ⊢[PRAAx] length F ≐ succ dQ := by ipra_rw! [pad_length Q₁ one, quotient_length Q qzero dQ]
  have aLen : Γ ⊢[PRAAx] length A ≐ succ (dP+dQ) := by
    ipra_rw! [pad_length L _, scaled_length P₁ _, quotient_length P qzero dP]
  have bLen : Γ ⊢[PRAAx] length B ≐ succ (dP+dQ) := by
    ipra_rw! [pad_length R _, scaled_length E _, added_length F Q _]
  have p1 := zero_quotient_bounds P dP M lp hp
  have q1 := zero_quotient_bounds Q dQ M lq hq
  have q0 := zero_evaluation_bound Q dQ M lq hq
  have p0 := zero_evaluation_bound P dP M lp hp
  have eb := added_bounds F Q (succ dQ) M M fLen lq (leading_zeros_bound Q₁ one M q1) hq
  have la := leading_zeros_bound L (succ dQ) (M*M) (scaled_bounds P₁ _ M M p1 q0)
  have rb := leading_zeros_bound R dP (M*(M+M)) (scaled_bounds E _ (M+M) M eb p0)
  exact difference_bounds A B (dP+dQ) (M*M) (M*(M+M)) aLen bLen la rb

theorem denominator_coefficients (Q dQ M : PTm n) (lq : Γ ⊢[PRAAx] length Q ≐ succ dQ)
    (hq : Γ ⊢[PRAAx] coefficientBounds Q M) :
    Γ ⊢[PRAAx] coefficientBounds (denominator Q dQ) (coefficientCap M) := by
  let P := leftPad Q one
  let R := appendZero Q
  let E := added P R (succ (succ dQ))
  have pLen : Γ ⊢[PRAAx] length P ≐ succ (succ dQ) := by ipra_rw! [pad_length Q one, lq]
  have rLen : Γ ⊢[PRAAx] length R ≐ succ (succ dQ) := (append_length Q).eqTrans (congrSucc lq)
  have eBounds := added_bounds P R (succ (succ dQ)) M M pLen rLen
    (leading_zeros_bound Q one M hq) (trailing_zero_bound Q M hq)
  have b := scaled_bounds E (evaluate Q qzero) (M+M) M eBounds (zero_evaluation_bound Q dQ M lq hq)
  exact bounds_mono (denominator Q dQ) (M*(M+M)) (coefficientCap M) b (le_add_left _ _)

/-- Actual factorial-scaled Taylor coefficient of the centered transform
after exact cancellation, evaluated on its physical cubic mesh. -/
def meshDerivative (P Q dP dQ a K e : PTm n) : PTm n :=
  derivative (numerator P Q dP dQ) (denominator Q dQ) (dP+dQ) (succ dQ) (meshPoint a) K e

theorem computed_germ_mesh_derivative_bound (P Q dP dQ a M D K e : PTm n)
    (lp : Γ ⊢[PRAAx] length P ≐ succ dP) (lq : Γ ⊢[PRAAx] length Q ≐ succ dQ)
    (hp : Γ ⊢[PRAAx] coefficientBounds P M) (hq : Γ ⊢[PRAAx] coefficientBounds Q M)
    (hD : Γ ⊢[PRAAx] le one D) (h₀ : Γ ⊢[PRAAx] lower (evaluate Q qzero) one D)
    (ha : Γ ⊢[PRAAx] le (shiftDenominator (coefficientCap M) (D*D)) (pw a (num 3)))
    (he : Γ ⊢[PRAAx] le e K) :
    Γ ⊢[PRAAx] bounded (meshDerivative P Q dP dQ a K e) (derivativeCap (coefficientCap M) (D*D) K e) one :=
  PrimeRemainderShiftedQuotientJet.computed_mesh_derivative_bound
    (numerator P Q dP dQ) (denominator Q dQ) (dP+dQ) (succ dQ) a (coefficientCap M) (D*D) K e
    (PrimeRemainderGermPolynomial.numerator_length P Q dP dQ)
    (PrimeRemainderGermPolynomial.denominator_length Q dQ)
    (numerator_coefficients P Q dP dQ M lp lq hp hq) (denominator_coefficients Q dQ M lq hq)
    (positive_product D D hD hD) (PrimeRemainderGermPolynomial.denominator_floor_at_zero Q dQ D lq hD h₀) ha he

/-- Closed object derivation from the original centered chart data and its
explicit cubic-mesh threshold. -/
theorem computed_germ_mesh_derivative_bound_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 9
    ((length (var 0) ≐ succ (var 2)) ⋏ (length (var 1) ≐ succ (var 3)) ⋏
      coefficientBounds (var 0) (var 5) ⋏ coefficientBounds (var 1) (var 5) ⋏
      le one (var 6) ⋏ lower (evaluate (var 1) qzero) one (var 6) ⋏
      le (shiftDenominator (coefficientCap (var 5)) (var 6*var 6)) (pw (var 4) (num 3)) ⋏ le (var 8) (var 7) ⟶
      bounded (meshDerivative (var 0) (var 1) (var 2) (var 3) (var 4) (var 7) (var 8))
        (derivativeCap (coefficientCap (var 5)) (var 6*var 6) (var 7) (var 8)) one) := by
  refine closeUniv 9 (.impI ?_)
  ipra_rcases (Prf.hyp0 : _ ⊢[PRAAx] _) as ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  exact computed_germ_mesh_derivative_bound _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderGermDerivative
