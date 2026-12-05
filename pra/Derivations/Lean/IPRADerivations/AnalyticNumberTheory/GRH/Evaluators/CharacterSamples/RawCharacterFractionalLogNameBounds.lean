import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.RawCharacterFractionalLogName

/-! Uniform bounds for the original named Dirichlet moments at every
numerical order and observation precision. -/

set_option autoImplicit false
set_option maxHeartbeats 510000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RawCharacterFractionalLogNameBounds

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit subst_unit unit_positive bounded_radius_mono_den bounded_radius_mono_one)
open GaussianExponentialReference (unit_monotone)
open GaussianRationalHorner (qzero qmul_canonical)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalReconstruction (qsub_zero_right)
open GaussianRationalDistanceOrder (distance_congr distance_triangle_same)
open GaussianRationalFiniteSum (sum sum_index_congr sum_canonical)
open RawCharacterFractionalLogWeight (stride subst_stride term term_bound body body_at)
open RawCharacterFractionalLogTail (stage strideBudget subst_strideBudget finite_tail)
open RawCharacterFractionalLogName (source observationClock characterClock tailIndex nameF sample_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def radius (k b : PTm n) : PTm n :=
  two*strideBudget k b+pw (stride k b) k*num 17

ipra_subst radius [subst_strideBudget,subst_stride,pw,two,PTm.subst_num,PTm.subst_succ,PTm.subst_zero]

private theorem stage_zero (k b : PTm n) : Γ ⊢[PRAAx] stage zero k b ≐ one :=
  (congrAp2 powF (zero_mul (stride k b)) (.eqRefl two)).eqTrans (pw_zero two)

/-- The radius is independent of the phase and logarithm clocks, the
imaginary coordinate, the modulus and the retained ordinal. -/
theorem name_bound (s q o a b u v den k : PTm n) (hs : Γ ⊢[PRAAx] source q o a b den) :
    Γ ⊢[PRAAx] bounded (ap2 nameF s (RawCharacterFractionalLogName.data q o a b u v den k)) (radius k b) one := by
  let r := tailIndex s k b
  let M := stage r k b
  let g := observationClock s k b
  let c := characterClock g
  let x := RawCharacterFractionalLogWeight.data q o c g g g a b u v den k
  let A := pw (stride k b) k*num 17
  have hq := hs.andE₁
  have ho := hs.andE₂.andE₁
  have hb := hs.andE₂.andE₂.andE₁
  have ha := hs.andE₂.andE₂.andE₂.andE₁
  have hd := hs.andE₂.andE₂.andE₂.andE₂
  let rowsCost := M*RawCharacterFractionalLogRetiming.rowBudget (r*stride k b) k
  have h7 : Γ ⊢[PRAAx] le (num 7) g :=
    le_trans (le_add_right (num 7) rowsCost) (le_add_left (num 7+rowsCost) (succ s))
  have h552 : Γ ⊢[PRAAx] le (num 552) c := le_add_right _ _
  have src : Γ ⊢[PRAAx] RetainedPrimePowerEulerLine.source q o c g den :=
    .andI hq (.andI ho (.andI h552 (.andI h7 hd)))
  have start : Γ ⊢[PRAAx] le (stage zero k b) M :=
    unit_monotone (mul_le_mul_right _ (zero_le r))
  have tail := finite_tail M zero q o c g g g a b u v den k src hb ha start
  have eqOne : Γ ⊢[PRAAx] sum body (stage zero k b) x ≐ term q o c g g g one a b u v den k :=
    (sum_index_congr body (stage_zero k b) (.eqRefl x)).eqTrans
      (GaussianRationalFiniteSum.sum_singleton body x (body_at q o c g g g a b u v den k zero hq) (qmul_canonical _ _))
  have first := term_bound q o c g g g one a b u v den zero k zero hq ho h552 h7 hb ha hd
    (le_congr (stage_zero k b).eqSymm (.eqRefl _) (le_refl one)) (unit_positive zero) (zero_le _)
  have scale : Γ ⊢[PRAAx] le one (num 16*(one*unit zero)) :=
    GaussianRationalHorner.positive_product _ _ (Common.one_le_succ (num 15))
      (le_congr (.eqRefl _) (one_mul _).eqSymm (unit_positive zero))
  have base : Γ ⊢[PRAAx] bounded (sum body (stage zero k b) x) A one :=
    bound_congr eqOne.eqSymm (.eqRefl _) (.eqRefl _) (bounded_radius_mono_den (le_refl one) scale first)
  have firstDist : Γ ⊢[PRAAx] distanceBounded (sum body (stage zero k b) x) qzero A one :=
    bound_congr (qsub_zero_right _ (sum_canonical _ _ _)).eqSymm (.eqRefl _) (.eqRefl _) base
  have both := distance_triangle_same _ _ _ _ _ _ (le_refl one)
    (distance_congr (.eqRefl _) (.eqRefl _) (.eqRefl _) (pw_zero two) tail) firstDist
  have norm : Γ ⊢[PRAAx] bounded (sum body M x) (radius k b) one :=
    bound_congr (qsub_zero_right _ (sum_canonical _ _ _)) (.eqRefl _) (.eqRefl _) both
  exact bound_congr (sample_at s q o a b u v den k).eqSymm (.eqRefl _) (.eqRefl _) norm

private theorem radius_mono (j k b : PTm n) (hb : Γ ⊢[PRAAx] le one b) (hj : Γ ⊢[PRAAx] le j k) :
    Γ ⊢[PRAAx] le (radius j b) (radius k b) := by
  have step : Γ ⊢[PRAAx] le (stride j b) (stride k b) :=
    mul_le_mul_right b (Order.succ_le_succ hj)
  have positive : Γ ⊢[PRAAx] le one (stride k b) :=
    GaussianRationalHorner.positive_product _ _ (Common.one_le_succ k) hb
  have power := le_trans (pw_le_pw j step) (pw_le_pw_exp positive hj)
  have head := mul_le_mul_right (num 17) power
  exact Common.add_le_add (mul_le_mul_left two (Common.mul_le_mul head (unit_monotone step))) head

/-- One radius bounds all named moments through a given numerical
order, at arbitrary observation precision. -/
theorem name_bound_through (s q o a b u v den j k : PTm n)
    (hs : Γ ⊢[PRAAx] source q o a b den) (hj : Γ ⊢[PRAAx] le j k) :
    Γ ⊢[PRAAx] bounded (ap2 nameF s (RawCharacterFractionalLogName.data q o a b u v den j)) (radius k b) one :=
  bounded_radius_mono_one (radius_mono j k b hs.andE₂.andE₂.andE₁ hj) (name_bound s q o a b u v den j hs)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RawCharacterFractionalLogNameBounds
