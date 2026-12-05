import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.RawCharacterRightStripTail
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.RetainedTaylorRightEdgeMargin
import IPRADerivations.AnalyticNumberTheory.GRH.Certificates.Reports.GeneratedVertexNormSamples

/-! # A fixed margin at the original retained right strip -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedTaylorRightStripMargin

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianCoefficientNameBounds (unit)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalReciprocal (qone)
open GeneratedExponentTables (count)
open GeneratedVertexNormSamples (values)
open QuadraticRightBoxGrid (centeredVertex)
open RetainedTaylorRightEdgeMargin (stored_near_unit_of_raw lower_of_near_unit)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def value (q ordinal J k S H i j : PTm n) :=
  entry (values q J k (centeredVertex J S H i j)) (succ ordinal)

/-- The literal stored Taylor value is within three quarters of one
at every sufficiently late stage of the right-strip evaluation. -/
theorem stored_near_unit (r q ordinal J k S H i j : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hS : Γ ⊢[PRAAx] le one S) (hleft : Γ ⊢[PRAAx] le (two*S) i)
    (hright : Γ ⊢[PRAAx] le i (num 4*S)) (hj : Γ ⊢[PRAAx] le j (two*(S*H)))
    (hJ : Γ ⊢[PRAAx] le H (J+num 8)) (hr : Γ ⊢[PRAAx] le (num 8) r)
    (hk : Γ ⊢[PRAAx] le (RetainedTaylorEvaluationName.clock r) k) :
    Γ ⊢[PRAAx] distanceBounded (value q ordinal J k S H i j) qone (num 3) (num 4) := by
  let s := r+num 26
  have leftGuard : Γ ⊢[PRAAx] le S (num 32*i) :=
    le_trans (le_trans (le_of_eq_add (d := S) (by ipra_ring)) hleft)
      (le_of_eq_add (d := num 31*i) (by ipra_ring))
  have hraw : Γ ⊢[PRAAx] RawCharacterStridedName.source q ordinal i S j (S*H) S H (num 16) :=
    .andI hq (.andI ho (.andI hS (.andI (le_congr (.eqRefl _) (by ipra_ring) leftGuard) (.andI hS
      (.andI (RetainedWideVertexAgreement.vertex_ordinate_bound S H j hS hj) (Common.one_le_succ (num 15)))))))
  have hr256 : Γ ⊢[PRAAx] le (num 256) (unit r) :=
    le_congr (pw_numeral 2 8) (.eqRefl _) (GaussianExponentialReference.unit_monotone hr)
  exact stored_near_unit_of_raw r q ordinal J k S H i j (num 425) (num 576) (num 2304) (num 27) (num 1700)
    hq ho hS leftGuard hright hj hJ hk
    (RawCharacterRightStripTail.named_against_first s q ordinal i S j (S*H) S H (num 16)
      hraw hleft (le_add_left (num 26) r))
    (Common.one_le_succ (num 2303)) (Common.one_le_succ (num 575))
    (le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_left (num 27) hr256))
    (le_of_eq_add (d := zero) (by ipra_ring)) (le_of_eq_add (d := num 4) (by ipra_ring))

/-- The original stored nonprincipal Taylor value has norm at least one
quarter at each right-strip vertex with the stated report height. -/
theorem stored_lower (r q ordinal J k S H i j : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hS : Γ ⊢[PRAAx] le one S) (hleft : Γ ⊢[PRAAx] le (two*S) i)
    (hright : Γ ⊢[PRAAx] le i (num 4*S)) (hj : Γ ⊢[PRAAx] le j (two*(S*H)))
    (hJ : Γ ⊢[PRAAx] le H (J+num 8)) (hr : Γ ⊢[PRAAx] le (num 8) r)
    (hk : Γ ⊢[PRAAx] le (RetainedTaylorEvaluationName.clock r) k) :
    Γ ⊢[PRAAx] GaussianRationalLowerBounds.lower (value q ordinal J k S H i j) one (num 4) := by
  exact lower_of_near_unit _ (stored_near_unit r q ordinal J k S H i j hq ho hS hleft hright hj hJ hr hk)

theorem stored_lower_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 9
    ((le one (var 1) ⋏ lt (var 2) (count (var 1)) ⋏ le one (var 5) ⋏
      le (two*var 5) (var 7) ⋏ le (var 7) (num 4*var 5) ⋏
      le (var 8) (two*(var 5*var 6)) ⋏ le (var 6) (var 3+num 8) ⋏ le (num 8) (var 0) ⋏
      le (RetainedTaylorEvaluationName.clock (var 0)) (var 4)) ⟶
    GaussianRationalLowerBounds.lower
      (value (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) (var 8)) one (num 4)) :=
  closeUniv 9 (.impI (stored_lower _ _ _ _ _ _ _ _ _ Prf.hyp0.andE₁ Prf.hyp0.andE₂.andE₁ Prf.hyp0.andE₂.andE₂.andE₁
    Prf.hyp0.andE₂.andE₂.andE₂.andE₁ Prf.hyp0.andE₂.andE₂.andE₂.andE₂.andE₁
    Prf.hyp0.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁ Prf.hyp0.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
    Prf.hyp0.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁ Prf.hyp0.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedTaylorRightStripMargin
