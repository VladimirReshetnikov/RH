import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderGermPolynomial
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderShiftedQuotientJet

/-! Propagate the original center-chart coefficient and denominator bounds to
the actual canceled polynomials and their computed jet on the cubic mesh. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderGermDerivative

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianRationalHorner (horner horner_succ evaluate qzero qadd positive_product)
open GaussianRationalMetric (bounded subst_bounded)
open GaussianRationalReciprocal (bound_congr bounded_product_one bounded_difference_one)
open GaussianRationalPowerDifference (bounded_sum_one)
open GaussianCoefficientNameBounds (bounded_radius_mono_one)
open GaussianEuclideanResidualRadius (coefficientBounds coefficient_at subst_coefficientBounds)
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

private theorem shifted_rows (C M : PTm n) (h : Γ ⊢[PRAAx] coefficientBounds C M)
    (A : Fm PTm (n+1)) : A :: Γ.map Fm.shift ⊢[PRAAx] coefficientBounds (Syn.shift C) (Syn.shift M) := by
  simpa only [Fm.shift,Syn.shift,subst_coefficientBounds] using h.shift.wk

private theorem shifted_length (C L : PTm n) (h : Γ ⊢[PRAAx] length C ≐ L)
    (A : Fm PTm (n+1)) : A :: Γ.map Fm.shift ⊢[PRAAx] length (Syn.shift C) ≐ Syn.shift L := by
  simpa only [Fm.shift,Syn.shift,Fm.subst_eq,subst_length] using h.shift.wk

private theorem zero_prefix_row (C M i : PTm n) (h : Γ ⊢[PRAAx] coefficientBounds C M)
    (hi : Γ ⊢[PRAAx] lt i (length C)) : Γ ⊢[PRAAx] bounded (horner C qzero (succ i)) M one := by
  have e := (horner_succ (Γ := Γ) C qzero i).eqTrans (qadd_congr (qmul_zero_right _) (.eqRefl (entry C i)))
  exact bound_congr e.eqSymm (zero_add M) (.eqRefl _)
    (bounded_sum_one (zero_bounded zero one (le_refl one)) (coefficient_at C M i h hi))

private theorem zero_evaluation_bound (C d M : PTm n) (hL : Γ ⊢[PRAAx] length C ≐ succ d)
    (h : Γ ⊢[PRAAx] coefficientBounds C M) : Γ ⊢[PRAAx] bounded (evaluate C qzero) M one :=
  bound_congr (congrAp3 GaussianRationalHorner.hornerF hL (.eqRefl C) (.eqRefl qzero)).eqSymm (.eqRefl _) (.eqRefl _)
    (zero_prefix_row C M d h (lt_congr (.eqRefl _) hL.eqSymm (le_refl (succ d))))

private theorem zero_quotient_bounds (C d M : PTm n) (hL : Γ ⊢[PRAAx] length C ≐ succ d)
    (h : Γ ⊢[PRAAx] coefficientBounds C M) : Γ ⊢[PRAAx] coefficientBounds (quotient C qzero d) M := by
  refine .allI (.impI ?_)
  let sh (u : PTm n) := Syn.shift u
  let i : PTm (n+1) := var 0
  let A := lt i (length (quotient (sh C) qzero (sh d)))
  have k : A :: Γ.map Fm.shift ⊢[PRAAx] lt i (sh d) :=
    lt_congr (.eqRefl _) (quotient_length _ _ _) Prf.hyp0
  have hl : A :: Γ.map Fm.shift ⊢[PRAAx] length (sh C) ≐ succ (sh d) := by
    simpa only [sh,Syn.shift,PTm.subst_succ] using shifted_length C (succ d) hL A
  have live := lt_congr (.eqRefl i) hl.eqSymm (lt_of_lt_of_le k (le_succ_self (sh d)))
  simpa only [A,sh,i,Syn.shift,GaussianRationalSyntheticDivision.subst_quotient,GaussianRationalHorner.subst_qzero]
    using bound_congr (quotient_lookup (sh C) qzero (sh d) i k).eqSymm (.eqRefl _) (.eqRefl _)
      (zero_prefix_row (sh C) (sh M) i (shifted_rows C M h A) live)

private theorem leading_zeros_bound (C T M : PTm n) (h : Γ ⊢[PRAAx] coefficientBounds C M) :
    Γ ⊢[PRAAx] coefficientBounds (leftPad C T) M := by
  refine .allI (.impI ?_)
  let sh (u : PTm n) := Syn.shift u
  let i : PTm (n+1) := var 0
  let A := lt i (length (leftPad (sh C) (sh T)))
  let Δ := A :: Γ.map Fm.shift
  have cs := shifted_rows C M h A
  have hi : Δ ⊢[PRAAx] lt i (sh T+length (sh C)) := lt_congr (.eqRefl _) (pad_length _ _) Prf.hyp0
  have atEntry := pad_lookup (sh C) (sh T) i hi
  have bnd : Δ ⊢[PRAAx] bounded (entry (leftPad (sh C) (sh T)) i) (sh M) one := by
    refine .orE (lt_or_le i (sh T)) ?_ ?_
    · exact bound_congr (atEntry.wk.eqTrans (pad_coefficient_before _ _ _ Prf.hyp0)).eqSymm (.eqRefl _) (.eqRefl _)
        (zero_bounded _ _ (le_refl _))
    · let j := monus i (sh T)
      have e : le (sh T) i :: Δ ⊢[PRAAx] i ≐ sh T+j := eq_add_of_le Prf.hyp0
      have grow : le (sh T) i :: Δ ⊢[PRAAx] le (sh T+succ j) (sh T+length (sh C)) :=
        le_congr ((congrSucc e).eqTrans (by ipra_ring)) (.eqRefl _) hi.wk
      have live : le (sh T) i :: Δ ⊢[PRAAx] lt j (length (sh C)) := by
        apply le_of_eq_add (d := monus (sh T+length (sh C)) (sh T+succ j))
        exact add_left_cancel ((eq_add_of_le grow).eqTrans (by ipra_ring))
      exact bound_congr (atEntry.wk.eqTrans (pad_coefficient_after _ _ _ Prf.hyp0)).eqSymm (.eqRefl _) (.eqRefl _)
        (coefficient_at _ _ _ cs.wk live)
  simpa only [Δ,A,sh,i,Syn.shift,GaussianRationalPolynomialBuffers.subst_leftPad] using bnd

private theorem trailing_zero_bound (C M : PTm n) (h : Γ ⊢[PRAAx] coefficientBounds C M) :
    Γ ⊢[PRAAx] coefficientBounds (appendZero C) M := by
  refine .allI (.impI ?_)
  let sh (u : PTm n) := Syn.shift u
  let i : PTm (n+1) := var 0
  let A := lt i (length (appendZero (sh C)))
  let Δ := A :: Γ.map Fm.shift
  have hi : Δ ⊢[PRAAx] le i (length (sh C)) := Order.le_of_lt_succ
    (lt_congr (.eqRefl _) (append_length _) Prf.hyp0)
  have atEntry := append_lookup (sh C) i hi
  have bnd : Δ ⊢[PRAAx] bounded (entry (appendZero (sh C)) i) (sh M) one := by
    refine .orE (lt_or_le i (length (sh C))) ?_ ?_
    · exact bound_congr (atEntry.wk.eqTrans (padded_inside _ _ _ Prf.hyp0)).eqSymm (.eqRefl _) (.eqRefl _)
        (coefficient_at _ _ _ (shifted_rows C M h A).wk Prf.hyp0)
    · exact bound_congr (atEntry.wk.eqTrans (padded_outside _ _ _ Prf.hyp0)).eqSymm (.eqRefl _) (.eqRefl _)
        (zero_bounded _ _ (le_refl _))
  simpa only [Δ,A,sh,i,Syn.shift,GaussianRationalPolynomialBuffers.subst_appendZero] using bnd

private theorem scaled_bounds (C q M B : PTm n) (h : Γ ⊢[PRAAx] coefficientBounds C M)
    (hq : Γ ⊢[PRAAx] bounded q B one) : Γ ⊢[PRAAx] coefficientBounds (scaled C q) (B*M) := by
  refine .allI (.impI ?_)
  let sh (u : PTm n) := Syn.shift u
  let i : PTm (n+1) := var 0
  let A := lt i (length (scaled (sh C) (sh q)))
  let Δ := A :: Γ.map Fm.shift
  have cs := shifted_rows C M h A
  have qs : Δ ⊢[PRAAx] bounded (sh q) (sh B) one := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,subst_bounded,PTm.subst_succ,PTm.subst_zero] using hq.shift.wk
  have hi : Δ ⊢[PRAAx] lt i (length (sh C)) := lt_congr (.eqRefl _) (scaled_length _ _) Prf.hyp0
  simpa only [Δ,A,i,sh,Syn.shift,PTm.subst_mul,GaussianRationalCoefficientScaling.subst_scaled] using
    bound_congr (scaled_lookup (sh C) (sh q) i hi).eqSymm (.eqRefl _) (.eqRefl _)
      (bounded_product_one qs (coefficient_at _ _ _ cs hi))

private theorem added_bounds (C D L M B : PTm n)
    (lc : Γ ⊢[PRAAx] length C ≐ L) (ld : Γ ⊢[PRAAx] length D ≐ L)
    (hc : Γ ⊢[PRAAx] coefficientBounds C M) (hd : Γ ⊢[PRAAx] coefficientBounds D B) :
    Γ ⊢[PRAAx] coefficientBounds (added C D L) (M+B) := by
  refine .allI (.impI ?_)
  let sh (u : PTm n) := Syn.shift u
  let i : PTm (n+1) := var 0
  let A := lt i (length (added (sh C) (sh D) (sh L)))
  let Δ := A :: Γ.map Fm.shift
  have hi : Δ ⊢[PRAAx] lt i (sh L) := lt_congr (.eqRefl _) (added_length _ _ _) Prf.hyp0
  have cs := coefficient_at _ _ _ (shifted_rows C M hc A) (lt_congr (.eqRefl _) (shifted_length C L lc A).eqSymm hi)
  have ds := coefficient_at _ _ _ (shifted_rows D B hd A) (lt_congr (.eqRefl _) (shifted_length D L ld A).eqSymm hi)
  simpa only [Δ,A,i,sh,Syn.shift,PTm.subst_add,GaussianRationalPolynomialBuffers.subst_added] using
    bound_congr (added_lookup (sh C) (sh D) (sh L) i hi).eqSymm (.eqRefl _) (.eqRefl _) (bounded_sum_one cs ds)

private theorem difference_bounds (C D d M B : PTm n)
    (lc : Γ ⊢[PRAAx] length C ≐ succ d) (ld : Γ ⊢[PRAAx] length D ≐ succ d)
    (hc : Γ ⊢[PRAAx] coefficientBounds C M) (hd : Γ ⊢[PRAAx] coefficientBounds D B) :
    Γ ⊢[PRAAx] coefficientBounds (difference C D d) (M+B) := by
  refine .allI (.impI ?_)
  let sh (u : PTm n) := Syn.shift u
  let i : PTm (n+1) := var 0
  let A := lt i (length (difference (sh C) (sh D) (sh d)))
  let Δ := A :: Γ.map Fm.shift
  have hi : Δ ⊢[PRAAx] lt i (succ (sh d)) := lt_congr (.eqRefl _) (difference_length _ _ _) Prf.hyp0
  have Lc : Δ ⊢[PRAAx] length (sh C) ≐ succ (sh d) := by
    simpa only [sh,Syn.shift,PTm.subst_succ] using shifted_length C (succ d) lc A
  have Ld : Δ ⊢[PRAAx] length (sh D) ≐ succ (sh d) := by
    simpa only [sh,Syn.shift,PTm.subst_succ] using shifted_length D (succ d) ld A
  have cs := coefficient_at _ _ _ (shifted_rows C M hc A) (lt_congr (.eqRefl _) Lc.eqSymm hi)
  have ds := coefficient_at _ _ _ (shifted_rows D B hd A) (lt_congr (.eqRefl _) Ld.eqSymm hi)
  simpa only [Δ,A,i,sh,Syn.shift,PTm.subst_add,GaussianRationalGridCoefficientEquality.subst_difference] using
    bound_congr (difference_coefficient (sh C) (sh D) (sh d) i Ld (Order.le_of_lt_succ hi)).eqSymm
      (.eqRefl _) (.eqRefl _) (bounded_difference_one cs ds)


private theorem bounds_mono (C M B : PTm n) (h : Γ ⊢[PRAAx] coefficientBounds C M)
    (hm : Γ ⊢[PRAAx] le M B) : Γ ⊢[PRAAx] coefficientBounds C B := by
  refine .allI (.impI ?_)
  let i : PTm (n+1) := var 0
  let A := lt i (length (Syn.shift C))
  exact bounded_radius_mono_one (Order.shift_le hm).wk
    (coefficient_at _ _ i (shifted_rows C M h A) Prf.hyp0)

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
  have fLen : Γ ⊢[PRAAx] length F ≐ succ dQ :=
    (pad_length Q₁ one).eqTrans ((congrAdd (.eqRefl _) (quotient_length Q qzero dQ)).eqTrans (by ipra_ring))
  have aLen : Γ ⊢[PRAAx] length A ≐ succ (dP+dQ) :=
    (pad_length L _).eqTrans
      ((congrAdd (.eqRefl _) ((scaled_length P₁ _).eqTrans (quotient_length P qzero dP))).eqTrans (by ipra_ring))
  have bLen : Γ ⊢[PRAAx] length B ≐ succ (dP+dQ) :=
    (pad_length R _).eqTrans
      ((congrAdd (.eqRefl _) ((scaled_length E _).eqTrans (added_length F Q _))).eqTrans (by ipra_ring))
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
  have pLen : Γ ⊢[PRAAx] length P ≐ succ (succ dQ) :=
    (pad_length Q one).eqTrans ((congrAdd (.eqRefl _) lq).eqTrans (by ipra_ring))
  have rLen : Γ ⊢[PRAAx] length R ≐ succ (succ dQ) := (append_length Q).eqTrans (congrSucc lq)
  have eBounds := added_bounds P R (succ (succ dQ)) M M pLen rLen
    (leading_zeros_bound Q one M hq) (trailing_zero_bound Q M hq)
  have q0 := zero_evaluation_bound Q dQ M lq hq
  have b := scaled_bounds E (evaluate Q qzero) (M+M) M eBounds q0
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
        (derivativeCap (coefficientCap (var 5)) (var 6*var 6) (var 7) (var 8)) one) :=
  closeUniv 9 (.impI (computed_germ_mesh_derivative_bound _ _ _ _ _ _ _ _ _
    Prf.hyp0.andE₁ Prf.hyp0.andE₂.andE₁ Prf.hyp0.andE₂.andE₂.andE₁ Prf.hyp0.andE₂.andE₂.andE₂.andE₁
    Prf.hyp0.andE₂.andE₂.andE₂.andE₂.andE₁ Prf.hyp0.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
    Prf.hyp0.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁ Prf.hyp0.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderGermDerivative
