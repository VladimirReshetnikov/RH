import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderTwoRadiusChain

/-!
# Eight exact translations of one polynomial

`PrimeRemainderTwoRadiusChain.eight_shifts` propagates accuracy through eight neighbouring charts
that are given as an arbitrary indexed family with supplied overlap errors. This module
instantiates it on the exact translations of a single polynomial `P` of degree `d`, in the chart
coordinate in which the disks of the chain have radii `1/2`, `1` and `2` and consecutive centers
are `1/2` apart:

  if `|P| ≤ Mo` on the disk `|w| ≤ 6` and `|P| ≤ 2^-q` on the disk `|w| ≤ 1/2`, where
  `q = inputPrecision Mo (clock Mo k 8)` is the backward clock of the chain, then
  `|P(4 + v)| ≤ 2^-k` for `|v| ≤ 1`                                      (`shifted_disk_at`).

The chart at index `j` is the translation of `P` to the center `(8 - j)/2` (`chartBody`); its
length, the canonicity of its coefficients, the overlap with the previous chart (with error zero)
and its outer bound are proved for free `j < 8`, so the eight rows are one object formula
(`chain_rows`).
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.FinitePolePilotChain

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit bounded_radius_mono)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded radius_congr subst_radiusPoint)
open GaussianEulerIncompleteFactorialDenominator (radius_add_same)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono_same)
open GaussianRationalHorner (evaluate qadd qmul subst_qadd)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalPowerDifference (bounded_sum_same distance_refl_zero)
open GaussianRationalReciprocal (bound_congr bounded_product_one_right)
open GaussianRationalSyntheticDivision (qadd_congr)
open GaussianRationalTranslation
  (translated subst_translated translated_length translated_coefficient_canonical translation_evaluation evaluate_congr)
open PrimeRemainderCauchyScaledCircle (unitCircle evaluatedCircle subst_unitCircle)
open PrimeRemainderLaplaceCauchyDiskCaps (canonicalCoefficients)
open PrimeRemainderTwoRadiusChain (chart clock subst_clock stepReady chainRows eight_shifts)
open PrimeRemainderTwoRadiusOverlap (middleDisk middle_at overlap)
open PrimeRemainderTwoRadiusPropagation (inputPrecision subst_inputPrecision)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- `|P(w)| ≤ A/D` for every `w` with `|w| ≤ R/S`. -/
def diskCap (P R S A D : PTm n) : Fm PTm n := .all
  (bounded (var 0) (Syn.shift R) (Syn.shift S) ⟶
    bounded (evaluate (Syn.shift P) (var 0)) (Syn.shift A) (Syn.shift D))
ipra_subst diskCap [Syn.shift_subst,Syn.subst_shift]

theorem disk_cap_at (P R S A D w : PTm n) (h : Γ ⊢[PRAAx] diskCap P R S A D)
    (hw : Γ ⊢[PRAAx] bounded w R S) : Γ ⊢[PRAAx] bounded (evaluate P w) A D := by
  ipra_elim h at w with [hw] using [diskCap]

/-! ### Properties of one exact translation -/

theorem translated_canonical_coefficients (P N σ d J : PTm n) (hN : Γ ⊢[PRAAx] N ≐ d) :
    Γ ⊢[PRAAx] canonicalCoefficients (translated P N σ) d J := by
  unfold canonicalCoefficients
  ipra_enter [hin] with [hN]
  exact translated_coefficient_canonical _ _ _ _ (le_congr (.eqRefl _) hN.eqSymm (Common.monus_le_self _ _))

/-- Two translations of the same polynomial whose centers differ by `s` agree exactly after the
shift by `s`. -/
theorem translated_overlap (P N σ τ s p : PTm n) (hLen : Γ ⊢[PRAAx] length P ≐ succ N)
    (hσ : Γ ⊢[PRAAx] qadd τ s ≐ σ) :
    Γ ⊢[PRAAx] overlap (translated P N τ) (translated P N σ) s p := by
  unfold overlap
  ipra_enter [live] with [hLen, hσ]
  exact distance_congr
    ((translation_evaluation _ _ _ (var 0) hLen).eqTrans
      ((evaluate_congr (.eqRefl _)
        ((qadd_congr hσ.eqSymm (.eqRefl _)).eqTrans (GaussianRationalSumAlgebra.qadd_associative _ _ _))).eqTrans
        (translation_evaluation _ _ _ (qadd (Syn.shift s) (var 0)) hLen).eqSymm)).eqSymm
    (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (distance_radius_mono_same (unit_positive (Syn.shift p)) (zero_le one)
      (distance_refl_zero (evaluate (translated (Syn.shift P) (Syn.shift N) (Syn.shift τ))
        (qadd (Syn.shift s) (var 0))) (unit (Syn.shift p)) (unit_positive (Syn.shift p))))

/-- A translation to a center of norm at most four is bounded on its circle of radius two by a
bound for the polynomial on the disk of radius six. -/
theorem translated_outer (P N σ Mo : PTm n) (hLen : Γ ⊢[PRAAx] length P ≐ succ N)
    (hσ : Γ ⊢[PRAAx] bounded σ (num 4) one) (outer : Γ ⊢[PRAAx] diskCap P (num 6) one Mo one) :
    Γ ⊢[PRAAx] evaluatedCircle (translated P N σ) (radiusPoint two one) Mo one := by
  unfold evaluatedCircle
  ipra_enter [hz] with [hLen, hσ, outer]
  let w := qmul (radiusPoint two one) (var 0 : PTm (n+1))
  exact bound_congr (translation_evaluation _ _ _ w hLen).eqSymm (.eqRefl _) (.eqRefl _)
    (disk_cap_at _ _ _ _ _ _ outer
      (bound_congr (.eqRefl _) (by ipra_ring) (.eqRefl _)
        (bounded_sum_same (Syn.shift σ) w (num 4) two one (le_refl one) hσ
          (bound_congr (.eqRefl _) (Common.mul_one_right two) (.eqRefl _)
            (bounded_product_one_right (le_refl one) (radius_bounded two one (le_refl one))
              (GaussianRationalPowerAlgebra.unit_bounded (var 0) hz))))))

/-- A translation to a center of norm zero inherits on its circle of radius one half a bound for
the polynomial on the disk of radius one half. -/
theorem translated_inner (P N σ q : PTm n) (hLen : Γ ⊢[PRAAx] length P ≐ succ N)
    (hσ : Γ ⊢[PRAAx] bounded σ zero two) (inner : Γ ⊢[PRAAx] diskCap P one two one (unit q)) :
    Γ ⊢[PRAAx] evaluatedCircle (translated P N σ) (radiusPoint one two) one (unit q) := by
  unfold evaluatedCircle
  ipra_enter [hz] with [hLen, hσ, inner]
  let w := qmul (radiusPoint one two) (var 0 : PTm (n+1))
  exact bound_congr (translation_evaluation _ _ _ w hLen).eqSymm (.eqRefl _) (.eqRefl _)
    (disk_cap_at _ _ _ _ _ _ inner
      (bound_congr (.eqRefl _) (zero_add one) (.eqRefl _)
        (bounded_sum_same (Syn.shift σ) w zero one two Common.one_le_two hσ
          (bound_congr (.eqRefl _) (Common.mul_one_right one) (.eqRefl _)
            (bounded_product_one_right Common.one_le_two (radius_bounded one two Common.one_le_two)
              (GaussianRationalPowerAlgebra.unit_bounded (var 0) hz))))))

/-! ### The eight charts -/

/-- The center `(8 - j)/2` of the chart at index `j`. -/
def center (j : PTm n) : PTm n := radiusPoint (monus (num 8) j) two

/-- The chart at index `j = var 0` of the polynomial `P = var 1`: its translation to `center j`. -/
def chartBody : PTm 2 := translated (var 1) (pred (length (var 1))) (center (var 0))

/-- The constant shift `1/2` between consecutive centers. -/
def shiftBody : PTm 2 := radiusPoint one two

theorem chart_at (P j : PTm n) : chart chartBody P j = translated P (pred (length P)) (center j) := by
  simp [chart,inst2,chartBody,center,subst_translated,subst_length,subst_radiusPoint]

theorem shift_at (P j : PTm n) : chart shiftBody P j = radiusPoint one two := by
  simp [chart,inst2,shiftBody,subst_radiusPoint]

theorem center_bound (j : PTm n) : Γ ⊢[PRAAx] bounded (center j) (num 4) one :=
  bounded_radius_mono _ _ _ _ _ Common.one_le_two (le_refl one)
    (le_congr (Common.mul_one_right _).eqSymm (by ipra_ring) (Common.monus_le_self (num 8) j))
    (radius_bounded (monus (num 8) j) two Common.one_le_two)

theorem center_step (j : PTm n) (hj : Γ ⊢[PRAAx] lt j (num 8)) :
    Γ ⊢[PRAAx] qadd (center (succ j)) (radiusPoint one two) ≐ center j :=
  (radius_add_same (monus (num 8) (succ j)) one two Common.one_le_two).eqTrans
    (radius_congr ((show Γ ⊢[PRAAx] monus (num 8) (succ j)+one ≐ succ (monus (num 8) (succ j)) by ipra_ring).eqTrans
      (Common.monus_succ_of_lt hj).eqSymm) (.eqRefl two))

private theorem degree_read (P d : PTm n) (hP : Γ ⊢[PRAAx] length P ≐ succ d) :
    Γ ⊢[PRAAx] (pred (length P) ≐ d) ⋏ (length P ≐ succ (pred (length P))) :=
  let hN := (congrPred hP).eqTrans (pred_succ d)
  .andI hN (hP.eqTrans (congrSucc hN).eqSymm)

/-- The row of the chain at a free index `j < 8`. -/
theorem step_ready (P d Mo k j : PTm n) (hP : Γ ⊢[PRAAx] length P ≐ succ d)
    (outer : Γ ⊢[PRAAx] diskCap P (num 6) one Mo one) (hj : Γ ⊢[PRAAx] lt j (num 8)) :
    Γ ⊢[PRAAx] stepReady chartBody shiftBody d P Mo k j := by
  let N := pred (length P)
  have read := degree_read P d hP
  unfold stepReady
  simp only [chart_at,shift_at]
  exact .andI ((translated_length P N _).eqTrans (congrSucc read.andE₁))
    (.andI (translated_canonical_coefficients P N _ d (succ d) read.andE₁)
      (.andI (radius_bounded one two Common.one_le_two)
        (.andI (translated_overlap P N (center j) (center (succ j)) (radiusPoint one two) _ read.andE₂ (center_step j hj))
          (translated_outer P N (center j) Mo read.andE₂ (center_bound j) outer))))

/-- The eight rows of the chain as one object formula. -/
theorem chain_rows (P d Mo k : PTm n) (hP : Γ ⊢[PRAAx] length P ≐ succ d)
    (outer : Γ ⊢[PRAAx] diskCap P (num 6) one Mo one) :
    Γ ⊢[PRAAx] chainRows chartBody shiftBody d P Mo k (num 8) := by
  unfold chainRows
  ipra_enter [hin] with [hP, outer]
  exact step_ready _ _ _ _ (var 0) hP outer hin

/-- If `|P| ≤ Mo` on `|w| ≤ 6` and `|P| ≤ 2^-q` on `|w| ≤ 1/2` with the backward clock
`q = inputPrecision Mo (clock Mo k 8)`, then `|P(4 + v)| ≤ 2^-k` for `|v| ≤ 1`. -/
theorem shifted_disk_at (P d Mo k v : PTm n) (hP : Γ ⊢[PRAAx] length P ≐ succ d)
    (outer : Γ ⊢[PRAAx] diskCap P (num 6) one Mo one)
    (inner : Γ ⊢[PRAAx] diskCap P one two one (unit (inputPrecision Mo (clock Mo k (num 8)))))
    (hv : Γ ⊢[PRAAx] bounded v one one) :
    Γ ⊢[PRAAx] bounded (evaluate P (qadd (radiusPoint (num 8) two) v)) one (unit k) :=
  let N := pred (length P)
  let read := degree_read P d hP
  let middle := eight_shifts chartBody shiftBody d P Mo k (chain_rows P d Mo k hP outer)
    (by rw [chart_at]; exact (translated_length P N _).eqTrans (congrSucc read.andE₁))
    (by rw [chart_at]; exact translated_canonical_coefficients P N _ d (succ d) read.andE₁)
    (by
      rw [chart_at]
      exact translated_inner P N _ _ read.andE₂
        (bound_congr (.eqRefl _) (monus_self (num 8)) (.eqRefl _)
          (radius_bounded (monus (num 8) (num 8)) two Common.one_le_two))
        inner)
    (by rw [chart_at]; exact translated_outer P N _ Mo read.andE₂ (center_bound (num 8)) outer)
  bound_congr ((translation_evaluation P N (center zero) v read.andE₂).eqTrans
    (evaluate_congr (.eqRefl P) (qadd_congr (radius_congr (monus_zero (num 8)) (.eqRefl two)) (.eqRefl v))))
    (.eqRefl _) (.eqRefl _) (by simpa only [chart_at] using middle_at (chart chartBody P zero) k v middle hv)

#print axioms shifted_disk_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.FinitePolePilotChain
