import IPRADerivations.Analysis.Euler.Integration.Incomplete.Cutoffs.GaussianEulerIncompleteFixedCutoff
import IPRADerivations.Analysis.Euler.CompactExhaustion.Grids.GaussianEulerCompactAlignment
import IPRADerivations.Analysis.Names.Arithmetic.GaussianNameRingLaws

/-!
# An original positive compact interval between two upper incomplete names

All three names keep their unchanged original programs. A common later
cutoff gives genuine compact additivity and exact denominator rescaling;
the original finite gap removes only that auxiliary cutoff and query.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianEulerIncompleteInterval

open_ipra
open GaussianGammaIntegralCutoffs (height etaDen top)
open GaussianEulerIncompleteName (upperF)
open GaussianEulerCompactAdditivity (nameF intervalSource)
open GaussianEulerIncompleteCutoff (splitPoint upperWidth denominator)
open GaussianNameArithmetic (addF addData)
open GaussianNameEquivalence (crossEquivalent cross_at)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_two_errors_same distance_triangle_same distance_symmetric)
open GaussianNamedInverseRate (rate_at rateNumerator rateDenominator)
open GaussianCoefficientNameBounds (unit unit_positive)

variable {ℓ : ℕ} {Γ : List (Fm PTm ℓ)}
local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)

def source (z R B A a C E T : PTm ℓ) : Fm PTm ℓ :=
  GaussianEulerIntegralGammaIdentification.source z R B A ⋏
    (le one a ⋏ (le one C ⋏ (le one E ⋏ le (a+C) (E*T))))
def leftData (z R B A a E : PTm ℓ) : PTm ℓ := GaussianEulerIncompleteName.data z R B A a E
def rightData (z R B A a C E : PTm ℓ) : PTm ℓ := GaussianEulerIncompleteName.data z R B A (a+C) E
def intervalData (z R B a C E T : PTm ℓ) : PTm ℓ := GaussianEulerCompactAdditivity.data z R B a C E T
def sumData (z R B A a C E T : PTm ℓ) : PTm ℓ := addData (intervalData z R B a C E T) (rightData z R B A a C E)
def cutoff (t a C E T : PTm ℓ) : PTm ℓ := T+GaussianEulerIncompleteCutoff.clock t a E+GaussianEulerIncompleteCutoff.clock t (a+C) E

def middleData (m z R B A a C E : PTm ℓ) : PTm ℓ :=
  GaussianEulerCompactAdditivity.data z R B (a*etaDen m A R) (C*etaDen m A R) (E*etaDen m A R) (top m A R)

ipra_subst source
ipra_subst leftData
ipra_subst rightData
ipra_subst intervalData
ipra_subst sumData

theorem original_interval_source (z R B A a C E T : PTm ℓ) (h : Γ ⊢[PRAAx] source z R B A a C E T) : Γ ⊢[PRAAx]
    intervalSource z R B a C E T :=
  .andI (.andI h.andE₁.andE₁.andE₂.andE₁.andE₁ (.andI h.andE₂.andE₂.andE₂.andE₁ h.andE₁.andE₁.andE₂.andE₁.andE₂))
    (.andI h.andE₂.andE₁ h.andE₂.andE₂.andE₂.andE₂)

theorem left_source (z R B A a C E T : PTm ℓ) (h : Γ ⊢[PRAAx] source z R B A a C E T) : Γ ⊢[PRAAx]
    GaussianEulerIncompleteCofinalRate.source z R B A a E :=
  .andI h.andE₁ (.andI h.andE₂.andE₁ h.andE₂.andE₂.andE₂.andE₁)
theorem right_source (z R B A a C E T : PTm ℓ) (h : Γ ⊢[PRAAx] source z R B A a C E T) : Γ ⊢[PRAAx]
    GaussianEulerIncompleteCofinalRate.source z R B A (a+C) E :=
  .andI h.andE₁ (.andI (le_trans h.andE₂.andE₁ (le_add_right _ _)) h.andE₂.andE₂.andE₂.andE₁)

theorem cutoff_left (t a C E T : PTm ℓ) : Γ ⊢[PRAAx] le (GaussianEulerIncompleteCutoff.clock t a E) (cutoff t a C E T) :=
  le_of_eq_add (d := T+GaussianEulerIncompleteCutoff.clock t (a+C) E) (by unfold cutoff; ipra_ring)
theorem cutoff_right (t a C E T : PTm ℓ) : Γ ⊢[PRAAx] le (GaussianEulerIncompleteCutoff.clock t (a+C) E) (cutoff t a C E T) := le_add_left _ _
theorem cutoff_top (t a C E T A R : PTm ℓ) : Γ ⊢[PRAAx] le T (top (cutoff t a C E T) A R) :=
  le_trans (b := height (cutoff t a C E T) A R)
    (le_of_eq_add (d := GaussianEulerIncompleteCutoff.clock t a E+GaussianEulerIncompleteCutoff.clock t (a+C) E+A+GaussianGammaIntegralCutoffs.tailCoefficient R+num 10)
      (by unfold height cutoff; ipra_ring)) (le_of_eq_add (d := height (cutoff t a C E T) A R) (by unfold top; ipra_ring))

theorem middle_alignment (t z R B A a C E T : PTm ℓ) (h : Γ ⊢[PRAAx] source z R B A a C E T) : Γ ⊢[PRAAx]
    crossEquivalent nameF nameF (intervalData z R B a C E T) (middleData (cutoff t a C E T) z R B A a C E) := by
  let m := cutoff t a C E T
  have old := original_interval_source z R B A a C E T h
  exact GaussianGammaCompactCutoffAlignment.cross_data_congr _ _ _ _ _ _ (.eqRefl _)
    (GaussianGammaCompactCutoffSplit.euler_data_congr z R B _ _ _ _ _ _ _ _ (by ipra_ring) (by ipra_ring) (by ipra_ring) (.eqRefl _))
    (GaussianEulerCompactAlignment.aligned_names z R B a C E T (top m A R) (etaDen m A R)
      (.andI old.andE₁ (.andI old.andE₂.andE₁ (.andI (GaussianGammaIntegralCutoffs.eta_den_positive m A R)
        (.andI old.andE₂.andE₂ (le_trans old.andE₂.andE₂ (le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_right E (cutoff_top t a C E T A R)))))))))

theorem later_additivity (t z R B A a C E T : PTm ℓ) (h : Γ ⊢[PRAAx] source z R B A a C E T) : Γ ⊢[PRAAx]
    crossEquivalent nameF (addF nameF nameF)
      (GaussianEulerIncompleteCutoffParts.upperData z R B (cutoff t a C E T) A a E)
      (addData (middleData (cutoff t a C E T) z R B A a C E)
        (GaussianEulerIncompleteCutoffParts.upperData z R B (cutoff t a C E T) A (a+C) E)) := by
  let m := cutoff t a C E T
  let F := etaDen m A R
  let x := a*F
  let V := C*F
  let U := upperWidth m A R (a+C) E
  let D := denominator m A R E
  let S := top m A R
  have hr : Γ ⊢[PRAAx] GaussianEulerIncompleteCutoff.source z R B A (a+C) E :=
    .andI h.andE₁.andE₁.andE₂.andE₁ (.andI h.andE₁.andE₁.andE₁
      (.andI (le_trans h.andE₂.andE₁ (le_add_right _ _)) h.andE₂.andE₂.andE₂.andE₁))
  have interior := GaussianEulerIncompleteCutoff.split_strict_interior t m A R (a+C) E
    hr.andE₂.andE₂.andE₁ hr.andE₂.andE₂.andE₂ hr.andE₂.andE₁ (cutoff_right t a C E T)
  have endpoint : Γ ⊢[PRAAx] x+(V+U) ≐ D*S :=
    (by dsimp only [x,V,F,splitPoint]; ipra_ring : Γ ⊢[PRAAx] x+(V+U) ≐ splitPoint m A R (a+C)+U).eqTrans
      (eq_add_of_le (le_of_lt interior.andE₂)).eqSymm
  have width : Γ ⊢[PRAAx] upperWidth m A R a E ≐ V+U :=
    (congrMonus endpoint.eqSymm (.eqRefl x)).eqTrans (add_monus' (V+U) x)
  exact GaussianGammaCompactCutoffAlignment.cross_data_congr _ _ _ _ _ _
    (GaussianGammaCompactCutoffSplit.euler_data_congr z R B _ _ _ _ _ _ _ _ (.eqRefl _) width.eqSymm (.eqRefl _) (.eqRefl _))
    (GaussianGammaCompactCutoffSplit.add_data_congr _ _ _ _ (.eqRefl _)
      (GaussianGammaCompactCutoffSplit.euler_data_congr z R B _ _ _ _ _ _ _ _ (by dsimp only [x,V,F,splitPoint]; ipra_ring) (.eqRefl _) (.eqRefl _) (.eqRefl _)))
    (GaussianEulerCompactAdditivity.name_additivity z R B x V U D S
      (.andI (.andI (GaussianEulerIncompleteCutoffParts.piece_sources t m z R B A (a+C) E hr (cutoff_right t a C E T)).andE₂.andE₁
        (.andI (positive_product _ _ h.andE₂.andE₁ (GaussianGammaIntegralCutoffs.eta_den_positive m A R)) (le_congr endpoint.eqSymm (.eqRefl _) (le_refl _))))
        (.andI (positive_product _ _ h.andE₂.andE₂.andE₁ (GaussianGammaIntegralCutoffs.eta_den_positive m A R))
          (GaussianGammaCompactCutoffGeometry.gap_positive _ _ interior.andE₂))))

private theorem cross_diagonal (F G : PR 2) (x y t : PTm ℓ) (he : Γ ⊢[PRAAx] crossEquivalent F G x y) : Γ ⊢[PRAAx]
    distanceBounded (ap2 F t x) (ap2 G t y) two (unit t) :=
  distance_two_errors_same (unit_positive t) (cross_at _ _ _ _ t t he)

private theorem cutoff_budget (t a C E T A R : PTm ℓ) : Γ ⊢[PRAAx]
    le (GaussianEulerCutoffCauchyComparison.combined A R*unit t) (unit (height (cutoff t a C E T) A R)) :=
  le_trans (AnalyticNumberTheory.PhiLower.le_mul_mono (le_refl _) (GaussianExponentialReference.unit_monotone (le_add_right t (num 4))))
    (GaussianEulerIncompleteCofinalRate.cutoff_budget t _ A R (le_trans (GaussianEulerIncompleteCutoff.clock_later t a E) (cutoff_left t a C E T)))

private theorem rate_diagonal (F G : PR 2) (x y K J t : PTm ℓ) (hJ : Γ ⊢[PRAAx] le one J)
    (budget : Γ ⊢[PRAAx] le (K*unit t) J) (hr : Γ ⊢[PRAAx] GaussianNamedInverseRate.independentRate F G x y K J) : Γ ⊢[PRAAx]
    distanceBounded (ap2 F t x) (ap2 G t y) (num 3) (unit t) :=
  distance_radius_mono _ _ _ _ _ _ (GaussianNamedInverseRate.denominator_positive J t t hJ) (unit_positive t)
    (by unfold rateNumerator rateDenominator; ipra_le (𝔞(unit t)*𝔞(unit t))*sl budget)
    (rate_at _ _ _ _ _ _ t t hr)

theorem original_diagonal (t z R B A a C E T : PTm ℓ) (h : Γ ⊢[PRAAx] source z R B A a C E T) : Γ ⊢[PRAAx]
    distanceBounded (ap2 upperF t (leftData z R B A a E))
      (ap2 (addF nameF upperF) t (sumData z R B A a C E T)) (num 16) (unit t) := by
  let m := cutoff t a C E T
  let X := GaussianEulerIncompleteCutoffParts.upperData z R B m A a E
  let Y := GaussianEulerIncompleteCutoffParts.upperData z R B m A (a+C) E
  let M := middleData m z R B A a C E
  let V := intervalData z R B a C E T
  let W := rightData z R B A a C E
  have ut := unit_positive (Γ := Γ) t
  have bud := cutoff_budget (Γ := Γ) t a C E T A R
  have jp := unit_positive (Γ := Γ) (height m A R)
  have midCross := middle_alignment t z R B A a C E T h
  exact distance_congr (.eqRefl _) (.eqRefl _) (by unfold GaussianNameRingLaws.three; ipra_ring) (.eqRefl _)
    (distance_triangle_same _ (ap2 nameF t X) _ _ _ _ ut
      (rate_diagonal _ _ _ _ _ _ _ jp bud (GaussianEulerIncompleteFixedCutoff.original_cutoff_rates t m z R B A a E
        (.andI (left_source z R B A a C E T h) (cutoff_left t a C E T))).andE₂)
      (distance_triangle_same _ (ap2 (addF nameF nameF) t (addData M Y)) _ _ _ _ ut
        (cross_diagonal _ _ _ _ t (later_additivity t z R B A a C E T h))
        (distance_triangle_same _ _ _ _ _ _ ut
          (GaussianNameRingLaws.add_sample_error nameF nameF M Y t
            (GaussianNameEquivalence.cross_trans _ _ _ _ _ _ (GaussianNameEquivalence.cross_symm _ _ _ _ midCross) midCross)
            (GaussianEulerCompactAdditivity.name_regular z R B _ _ _ _
              (GaussianEulerIncompleteCutoffParts.piece_sources t m z R B A (a+C) E
                (.andI h.andE₁.andE₁.andE₂.andE₁ (.andI h.andE₁.andE₁.andE₁
                  (.andI (le_trans h.andE₂.andE₁ (le_add_right _ _)) h.andE₂.andE₂.andE₂.andE₁))) (cutoff_right t a C E T)).andE₂))
          (distance_triangle_same _ _ _ _ _ _ ut
            (GaussianNameArithmetic.sum_distance _ _ _ _ two (num 3) (unit t) ut
              (distance_symmetric _ _ _ _ ut (cross_diagonal _ _ _ _ t midCross))
              (distance_symmetric _ _ _ _ ut (rate_diagonal _ _ _ _ _ _ _ jp bud
                (GaussianEulerIncompleteFixedCutoff.original_cutoff_rates t m z R B A (a+C) E
                  (.andI (right_source z R B A a C E T h) (cutoff_right t a C E T))).andE₂)))
            (distance_symmetric _ _ _ _ ut (GaussianNameRingLaws.add_sample_error nameF upperF V W t
              (GaussianEulerCompactAdditivity.name_regular z R B a C E T (original_interval_source z R B A a C E T h))
              (GaussianEulerIncompleteName.original_regular_names z R B A (a+C) E (right_source z R B A a C E T h)).andE₂))))))

theorem original_interval_decomposition (z R B A a C E T : PTm ℓ) (h : Γ ⊢[PRAAx] source z R B A a C E T) : Γ ⊢[PRAAx]
    crossEquivalent upperF (addF nameF upperF) (leftData z R B A a E) (sumData z R B A a C E T) := by
  have rate := GaussianNamedLipschitzRate.independent_rate upperF (addF nameF upperF)
    (leftData z R B A a E) (sumData z R B A a C E T) zero one (num 16) (le_refl one)
    (GaussianEulerIncompleteName.original_regular_names z R B A a E (left_source z R B A a C E T h)).andE₂
    (GaussianNameArithmetic.add_fast nameF upperF (intervalData z R B a C E T) (rightData z R B A a C E)
      (GaussianEulerCompactAdditivity.name_regular z R B a C E T (original_interval_source z R B A a C E T h))
      (GaussianEulerIncompleteName.original_regular_names z R B A (a+C) E (right_source z R B A a C E T h)).andE₂) (by
      have hs : Γ.map Fm.shift ⊢[PRAAx] source (Syn.shift z) (Syn.shift R) (Syn.shift B) (Syn.shift A)
          (Syn.shift a) (Syn.shift C) (Syn.shift E) (Syn.shift T) := by simpa [Fm.shift,Syn.shift] using h.shift
      refine .allI ?_
      simpa only [GaussianNamedLipschitzRate.diagonalEnvelope,subst_leftData,subst_sumData,
        ConciseIPRA.PTm.subst_zero,ConciseIPRA.PTm.subst_succ,PTm.subst_num,Syn.shift] using
        (show Γ.map Fm.shift ⊢[PRAAx] distanceBounded
            (ap2 upperF (var 0) (leftData (Syn.shift z) (Syn.shift R) (Syn.shift B) (Syn.shift A) (Syn.shift a) (Syn.shift E)))
            (ap2 (addF nameF upperF) (var 0) (sumData (Syn.shift z) (Syn.shift R) (Syn.shift B) (Syn.shift A) (Syn.shift a) (Syn.shift C) (Syn.shift E) (Syn.shift T)))
            (GaussianNamedLipschitzRate.diagonalNumerator zero one (num 16) (var 0))
            (GaussianNamedLipschitzRate.diagonalDenominator one (var 0)) from
          distance_congr (.eqRefl _) (.eqRefl _) (by unfold GaussianNamedLipschitzRate.diagonalNumerator; ipra_ring)
            (by unfold GaussianNamedLipschitzRate.diagonalDenominator; ipra_ring)
            (original_diagonal (var 0) (Syn.shift z) (Syn.shift R) (Syn.shift B) (Syn.shift A) (Syn.shift a) (Syn.shift C) (Syn.shift E) (Syn.shift T) hs)))
  have rs : (Γ.map Fm.shift).map Fm.shift ⊢[PRAAx] GaussianNamedInverseRate.independentRate upperF (addF nameF upperF)
      (Syn.shift (Syn.shift (leftData z R B A a E))) (Syn.shift (Syn.shift (sumData z R B A a C E T))) zero one := by
    simpa only [Fm.shift,GaussianNamedInverseRate.subst_independentRate,ConciseIPRA.PTm.subst_zero,ConciseIPRA.PTm.subst_succ,Syn.shift] using rate.shift.shift
  exact .allI (.allI (distance_congr (.eqRefl _) (.eqRefl _) (by unfold rateNumerator; ipra_ring)
    (by unfold rateDenominator; ipra_ring) (rate_at _ _ _ _ _ _ (var 1) (var 0) rs)))

theorem original_observations (p q z R B A a C E T : PTm ℓ) (h : Γ ⊢[PRAAx] source z R B A a C E T) : Γ ⊢[PRAAx]
    distanceBounded (ap2 upperF p (leftData z R B A a E))
      (ap2 (addF nameF upperF) q (sumData z R B A a C E T)) (unit p+unit q) (unit p*unit q) :=
  cross_at _ _ _ _ p q (original_interval_decomposition z R B A a C E T h)

theorem actual_original_upper_incomplete_interval_decomposition_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 8
    (source (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) ⟶
      crossEquivalent upperF (addF nameF upperF) (leftData (var 0) (var 1) (var 2) (var 3) (var 4) (var 6))
        (sumData (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7))) :=
  closeUniv 8 (.impI (original_interval_decomposition _ _ _ _ _ _ _ _ Prf.hyp0))

end LeanProofs.IPRA.Analysis.GaussianEulerIncompleteInterval
