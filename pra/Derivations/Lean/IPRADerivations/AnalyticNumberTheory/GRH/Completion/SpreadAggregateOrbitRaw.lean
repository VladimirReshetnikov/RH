import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadAggregateOrbitRequirements

/-! Choose the height to be a multiple of the target dimension. Then integer division in the moment allowance costs nothing, and the input bound involves only the original rational entries. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadAggregateOrbit

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalMetric (comparison_of_cleared)
open RationalIntegerNormalization (normalize normalize_preserves_value subst_normalize)
open RationalArgmin (rationalLE subst_rationalLE transitive)
open SpreadTranslatedArray (cost funded)
open SpreadTranslatedMoment (fourth limit subst_limit)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def raw (T : PTm 3) (G v d y A H : PTm n) :=
  rationalLE (total T G v d y) (normalize (ZT.ofNat (G*limit G d A H)) v)

ipra_subst raw

theorem clears (G v d A R h : PTm n) (hv : Γ ⊢[PRAAx] le one v) :
    let H := v*h+v*h
    Γ ⊢[PRAAx] le (fourth R*(G*limit G d A H))
      (G*quo (limit G d A (R*R*H)) v*v) := by
  intro H
  let W := G*d*d*A*(A+one)*(R*R*(h+h))*(R*R*H)
  have cut : Γ ⊢[PRAAx] le (v*W) (limit G d A (R*R*H)) := by
    unfold limit W H
    exact le_congr (.eqRefl _) (by ipra_ring) (le_refl _)
  have pay := Division.le_quo_of_mul_le (Common.pos_of_one_le hv) cut
  refine le_congr ?_ (.eqRefl _) (mul_le_mul_right v (mul_le_mul_left G pay))
  unfold W H limit fourth
  ipra_ring

theorem budget_of_raw (T : PTm 3) (G v d y A h : PTm n)
    (hv : Γ ⊢[PRAAx] le one v)
    (b : Γ ⊢[PRAAx] raw T G v d y A (v*h+v*h)) :
    Γ ⊢[PRAAx] budget T G v d y A (v*h+v*h) := by
  let H := v*h+v*h
  let R := cost T G v d y
  have hr := funded (Γ := Γ) T G v d y
  have h2 := Common.one_le_mul _ _ hr hr
  have h4 : Γ ⊢[PRAAx] le one (fourth R) := Common.one_le_mul _ _ h2 h2
  refine transitive b ?_
  exact comparison_of_cleared _ _ (G*limit G d A H) (G*allowance T G v d y A H)
    v (fourth R) hv h4 (normalize_preserves_value _ _ hv) (normalize_preserves_value _ _ h4)
    (clears G v d A R h hv)

#print axioms clears
#print axioms budget_of_raw

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadAggregateOrbit
