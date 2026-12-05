import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.RawCharacterFractionalLogName

/-! Quantitative comparison with an independently scheduled logarithmic prefix. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RawCharacterFractionalLogPrefixAgreement

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianExponentialReference (unit_monotone)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalFiniteSum (sum)
open GaussianRationalDistanceOrder (distance_radius_mono)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open RawCharacterFractionalLogName (tailIndex observationClock characterClock)
open RawCharacterFractionalLogTail (stage strideBudget)
open RawCharacterFractionalLogWeight (stride body data)
open RawCharacterDyadicRate (gap)
open RawCharacterFractionalLogRetiming (clocks rowBudget two_cutoff_at_refined_clocks_at_gap)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem budget_clock (s L : PTm n) : Γ ⊢[PRAAx] le (L*unit s) (unit (s+L)) :=
  le_congr (mul_comm _ _) (pw_add two s L).eqSymm
    (mul_le_mul_left (unit s) (le_trans (le_succ_self L) (RationalClosure.succ_le_two_pow L)))

private theorem row_budget_mono {B C : PTm n} (k : PTm n) (h : Γ ⊢[PRAAx] le B C) :
    Γ ⊢[PRAAx] le (rowBudget B k) (rowBudget C k) := by
  unfold rowBudget GaussianRationalPowerDifference.budget
  exact Common.add_le_add
    (mul_le_mul_right _ (mul_le_mul_right _ (mul_le_mul_left k (pw_le_pw (pred k) h))))
    (mul_le_mul_right _ (pw_le_pw k h))

/-- Only the explicit finite cutoff uses the independent certified gap.
The target is the unchanged literal sample of the original name. -/
theorem prefix_against_name_at_gap (s M q o c K p l a b d u v den k : PTm n)
    (hs : Γ ⊢[PRAAx] RawCharacterFractionalLogName.source q o a b den)
    (hs' : Γ ⊢[PRAAx] RetainedPrimePowerEulerLine.source q o c p den)
    (hd : Γ ⊢[PRAAx] le one d) (hdB : Γ ⊢[PRAAx] le d b) (hgap : Γ ⊢[PRAAx] gap d a b)
    (hM : Γ ⊢[PRAAx] le (stage (tailIndex s k d) k d) M)
    (hC : Γ ⊢[PRAAx] le (characterClock (observationClock s k b)) c)
    (hK : Γ ⊢[PRAAx] le (observationClock s k b) K)
    (hP : Γ ⊢[PRAAx] le (observationClock s k b) p)
    (hL : Γ ⊢[PRAAx] le (observationClock s k b) l) :
    Γ ⊢[PRAAx] distanceBounded (sum body M (data q o c K p l a b u v den k))
      (RawCharacterFractionalLogName.sample s q o a b u v den k) one (unit s) := by
  let r := tailIndex s k d
  let rName := tailIndex s k b
  let U := unit r
  let g := observationClock s k b
  let V := unit g
  let A := stage r k d
  let AName := stage rName k b
  let C := num 4*strideBudget k d
  let D := A*rowBudget (r*stride k d) k
  let DName := AName*rowBudget (rName*stride k b) k
  have strideOrder : Γ ⊢[PRAAx] le (stride k d) (stride k b) :=
    mul_le_mul_left (succ k) hdB
  have costOrder : Γ ⊢[PRAAx] le (strideBudget k d) (strideBudget k b) :=
    Common.mul_le_mul (mul_le_mul_right (num 17) (pw_le_pw k strideOrder)) (unit_monotone strideOrder)
  have rOrder : Γ ⊢[PRAAx] le r rName := add_le_add_left (succ s) (mul_le_mul_left (num 4) costOrder)
  have exponentOrder := Common.mul_le_mul rOrder strideOrder
  have cutoffOrder : Γ ⊢[PRAAx] le A AName := unit_monotone exponentOrder
  have rowCostOrder : Γ ⊢[PRAAx] le D DName :=
    Common.mul_le_mul cutoffOrder (row_budget_mono k exponentOrder)
  let hDeadline : PTm n := phasePrecisionFloor g
  have hFloor : Γ ⊢[PRAAx] le hDeadline (characterClock g) := le_add_left _ _
  have hClocks : Γ ⊢[PRAAx] clocks g (characterClock g) c g K g p g l :=
    .andI hFloor (.andI hC (.andI (le_refl _) (.andI hK (.andI (le_refl _)
      (.andI hP (.andI (le_refl _) hL))))))
  have hSeven : Γ ⊢[PRAAx] le (num 7) g :=
    le_trans (le_add_right (num 7) DName) (le_add_left (num 7+DName) (succ s))
  have hEuler : Γ ⊢[PRAAx] RetainedPrimePowerEulerLine.source q o (characterClock g) g den :=
    .andI hs.andE₁ (.andI hs.andE₂.andE₁ (.andI (le_add_right _ _) (.andI hSeven hs.andE₂.andE₂.andE₂.andE₂)))
  have cmp := two_cutoff_at_refined_clocks_at_gap M AName r q o (characterClock g) c g K g p g l
    a b d u v den k g hEuler hs' hs.andE₂.andE₂.andE₁ hd hgap hClocks hM cutoffOrder
  have payC : Γ ⊢[PRAAx] le (C*unit (succ s)) U := budget_clock (succ s) C
  have payD : Γ ⊢[PRAAx] le (D*unit (succ s)) V :=
    le_trans (mul_le_mul_right (unit (succ s)) (le_trans rowCostOrder (le_add_left DName (num 7))))
      (budget_clock (succ s) (num 7+DName))
  have pay : Γ ⊢[PRAAx] le ((C*V+D*U)*unit (succ s)) (two*(U*V)) :=
    le_congr (by ipra_ring) (by ipra_ring)
      (Common.add_le_add (mul_le_mul_right V payC) (mul_le_mul_right U payD))
  have near := distance_radius_mono _ _ _ _ _ _ (positive_product U V (unit_positive r) (unit_positive g))
    (unit_positive (succ s)) pay cmp
  exact distance_radius_mono _ _ _ _ _ _ (unit_positive (succ s)) (unit_positive s)
      (le_congr (.eqRefl _) ((mul_comm two (unit s)).eqTrans ((pw_succ two s).eqSymm.eqTrans (one_mul _).eqSymm))
        (le_refl (two*unit s))) near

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
  have hb := hs.andE₂.andE₂.andE₁
  have ha := hs.andE₂.andE₂.andE₂.andE₁
  have hgap : Γ ⊢[PRAAx] gap b a b :=
    .andI (le_trans (le_succ_self b) ha)
      (le_congr (mul_comm b (succ b)) (.eqRefl _) (mul_le_mul_left b ha))
  exact prefix_against_name_at_gap s M q o c K p l a b b u v den k hs hs'
    hb (le_refl _) hgap hM hC hK hP hL

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RawCharacterFractionalLogPrefixAgreement
