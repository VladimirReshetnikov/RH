import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.RawCharacterFractionalLogName

/-! Quantitative comparison with an independently scheduled logarithmic prefix. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RawCharacterFractionalLogPrefixAgreement

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalFiniteSum (sum)
open GaussianRationalDistanceOrder (distance_radius_mono)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open RawCharacterFractionalLogName (tailIndex observationClock characterClock)
open RawCharacterFractionalLogTail (stage strideBudget)
open RawCharacterFractionalLogWeight (stride body data)
open RawCharacterFractionalLogRetiming (clocks rowBudget two_cutoff_at_refined_clocks)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem budget_clock (s L : PTm n) : Γ ⊢[PRAAx] le (L*unit s) (unit (s+L)) :=
  le_congr (mul_comm _ _) (pw_add two s L).eqSymm
    (mul_le_mul_left (unit s) (le_trans (le_succ_self L) (RationalClosure.succ_le_two_pow L)))

/-- The actual finite logarithmic prefix compares to its Cauchy name
even when a different schedule chooses its cutoff and clocks. -/
theorem prefix_against_name (s M q o c K p l a b u v den k : PTm n)
    (hs : Γ ⊢[PRAAx] RawCharacterFractionalLogName.source q o a b den)
    (hs' : Γ ⊢[PRAAx] RetainedPrimePowerEulerLine.source q o c p den)
    (hM : Γ ⊢[PRAAx] le (stage (tailIndex s k b) k b) M)
    (hC : Γ ⊢[PRAAx] le (characterClock (observationClock s k b)) c)
    (hK : Γ ⊢[PRAAx] le (observationClock s k b) K)
    (hP : Γ ⊢[PRAAx] le (observationClock s k b) p)
    (hL : Γ ⊢[PRAAx] le (observationClock s k b) l) :
    Γ ⊢[PRAAx] distanceBounded (sum body M (data q o c K p l a b u v den k))
      (RawCharacterFractionalLogName.sample s q o a b u v den k) one (unit s) := by
  let r := tailIndex s k b
  let U := unit r
  let g := observationClock s k b
  let V := unit g
  let A := stage r k b
  let C := num 4*strideBudget k b
  let D := A*rowBudget (r*stride k b) k
  let hDeadline : PTm n := phasePrecisionFloor g
  have hFloor : Γ ⊢[PRAAx] le hDeadline (characterClock g) := le_add_left _ _
  have hClocks : Γ ⊢[PRAAx] clocks g (characterClock g) c g K g p g l :=
    .andI hFloor (.andI hC (.andI (le_refl _) (.andI hK (.andI (le_refl _)
      (.andI hP (.andI (le_refl _) hL))))))
  have hSeven : Γ ⊢[PRAAx] le (num 7) g :=
    le_trans (le_add_right (num 7) D) (le_add_left (num 7+D) (succ s))
  have hEuler : Γ ⊢[PRAAx] RetainedPrimePowerEulerLine.source q o (characterClock g) g den :=
    .andI hs.andE₁ (.andI hs.andE₂.andE₁ (.andI (le_add_right _ _) (.andI hSeven hs.andE₂.andE₂.andE₂.andE₂)))
  have cmp := two_cutoff_at_refined_clocks M A r q o (characterClock g) c g K g p g l
    a b u v den k g hEuler hs' hs.andE₂.andE₂.andE₁ hs.andE₂.andE₂.andE₂.andE₁ hClocks hM (le_refl _)
  have payC : Γ ⊢[PRAAx] le (C*unit (succ s)) U := budget_clock (succ s) C
  have payD : Γ ⊢[PRAAx] le (D*unit (succ s)) V :=
    le_trans (mul_le_mul_right (unit (succ s)) (le_add_left D (num 7)))
      (budget_clock (succ s) (num 7+D))
  have pay : Γ ⊢[PRAAx] le ((C*V+D*U)*unit (succ s)) (two*(U*V)) :=
    le_congr (by ipra_ring) (by ipra_ring)
      (Common.add_le_add (mul_le_mul_right V payC) (mul_le_mul_right U payD))
  have near := distance_radius_mono _ _ _ _ _ _ (positive_product U V (unit_positive r) (unit_positive g))
    (unit_positive (succ s)) pay cmp
  exact distance_radius_mono _ _ _ _ _ _ (unit_positive (succ s)) (unit_positive s)
      (le_congr (.eqRefl _) ((mul_comm two (unit s)).eqTrans ((pw_succ two s).eqSymm.eqTrans (one_mul _).eqSymm))
        (le_refl (two*unit s))) near

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RawCharacterFractionalLogPrefixAgreement
