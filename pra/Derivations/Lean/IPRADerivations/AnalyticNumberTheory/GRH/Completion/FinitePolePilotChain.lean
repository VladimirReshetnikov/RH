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
  ipra_enter [hin] with [hN] using [subst_translated]
  exact translated_coefficient_canonical _ _ _ _ (le_congr (.eqRefl _) hN.eqSymm (Common.monus_le_self _ _))

/-- Two translations of the same polynomial whose centers differ by `s` agree exactly after the
shift by `s`. -/
theorem translated_overlap (P N σ τ s p : PTm n) (hLen : Γ ⊢[PRAAx] length P ≐ succ N)
    (hσ : Γ ⊢[PRAAx] qadd τ s ≐ σ) :
    Γ ⊢[PRAAx] overlap (translated P N τ) (translated P N σ) s p := by
  unfold overlap
  ipra_enter [live] with [hLen,hσ] using [subst_length,subst_translated,subst_qadd]
  let z : PTm (n+1) := var 0
  let Δ := bounded z one two :: Γ.map Fm.shift
  have new := translation_evaluation (Γ := Δ) (Syn.shift P) (Syn.shift N) (Syn.shift σ) z hLen
  have old := translation_evaluation (Γ := Δ) (Syn.shift P) (Syn.shift N) (Syn.shift τ) (qadd (Syn.shift s) z) hLen
  have point : Δ ⊢[PRAAx] qadd (Syn.shift σ) z ≐ qadd (Syn.shift τ) (qadd (Syn.shift s) z) :=
    (qadd_congr hσ.eqSymm (.eqRefl z)).eqTrans (GaussianRationalSumAlgebra.qadd_associative _ _ _)
  have same := new.eqTrans ((evaluate_congr (.eqRefl (Syn.shift P)) point).eqTrans old.eqSymm)
  have hb : Δ ⊢[PRAAx] le one (unit (Syn.shift p)) := unit_positive (Syn.shift p)
  have zero := distance_radius_mono_same hb (zero_le one)
    (distance_refl_zero (evaluate (translated (Syn.shift P) (Syn.shift N) (Syn.shift τ)) (qadd (Syn.shift s) z))
      (unit (Syn.shift p)) hb)
  exact distance_congr same.eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _) zero

/-- A translation to a center of norm at most four is bounded on its circle of radius two by a
bound for the polynomial on the disk of radius six. -/
theorem translated_outer (P N σ Mo : PTm n) (hLen : Γ ⊢[PRAAx] length P ≐ succ N)
    (hσ : Γ ⊢[PRAAx] bounded σ (num 4) one) (outer : Γ ⊢[PRAAx] diskCap P (num 6) one Mo one) :
    Γ ⊢[PRAAx] evaluatedCircle (translated P N σ) (radiusPoint two one) Mo one := by
  unfold evaluatedCircle
  ipra_enter [hz] with [hLen,hσ,outer] using [subst_length,subst_translated,subst_diskCap,subst_unitCircle,subst_radiusPoint]
  let z : PTm (n+1) := var 0
  let Δ := unitCircle z :: Γ.map Fm.shift
  let w := qmul (radiusPoint two one) z
  have ev := translation_evaluation (Γ := Δ) (Syn.shift P) (Syn.shift N) (Syn.shift σ) w hLen
  have hw : Δ ⊢[PRAAx] bounded w two one :=
    bound_congr (.eqRefl _) (Common.mul_one_right two) (.eqRefl _)
      (bounded_product_one_right (le_refl one) (radius_bounded two one (le_refl one))
        (GaussianRationalPowerAlgebra.unit_bounded z hz))
  have sum := bounded_sum_same (Syn.shift σ) w (num 4) two one (le_refl one) hσ hw
  have six : Δ ⊢[PRAAx] bounded (qadd (Syn.shift σ) w) (num 6) one :=
    bound_congr (.eqRefl _) (by ipra_ring) (.eqRefl _) sum
  exact bound_congr ev.eqSymm (.eqRefl _) (.eqRefl _) (disk_cap_at _ _ _ _ _ _ outer six)

/-- A translation to a center of norm zero inherits on its circle of radius one half a bound for
the polynomial on the disk of radius one half. -/
theorem translated_inner (P N σ q : PTm n) (hLen : Γ ⊢[PRAAx] length P ≐ succ N)
    (hσ : Γ ⊢[PRAAx] bounded σ zero two) (inner : Γ ⊢[PRAAx] diskCap P one two one (unit q)) :
    Γ ⊢[PRAAx] evaluatedCircle (translated P N σ) (radiusPoint one two) one (unit q) := by
  unfold evaluatedCircle
  ipra_enter [hz] with [hLen,hσ,inner] using [subst_length,subst_translated,subst_diskCap,subst_unitCircle,
    subst_radiusPoint,subst_unit]
  let z : PTm (n+1) := var 0
  let Δ := unitCircle z :: Γ.map Fm.shift
  let w := qmul (radiusPoint one two) z
  have ev := translation_evaluation (Γ := Δ) (Syn.shift P) (Syn.shift N) (Syn.shift σ) w hLen
  have hw : Δ ⊢[PRAAx] bounded w one two :=
    bound_congr (.eqRefl _) (Common.mul_one_right one) (.eqRefl _)
      (bounded_product_one_right Common.one_le_two (radius_bounded one two Common.one_le_two)
        (GaussianRationalPowerAlgebra.unit_bounded z hz))
  have sum := bounded_sum_same (Syn.shift σ) w zero one two Common.one_le_two hσ hw
  have half : Δ ⊢[PRAAx] bounded (qadd (Syn.shift σ) w) one two :=
    bound_congr (.eqRefl _) (zero_add one) (.eqRefl _) sum
  exact bound_congr ev.eqSymm (.eqRefl _) (.eqRefl _) (disk_cap_at _ _ _ _ _ _ inner half)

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
    Γ ⊢[PRAAx] (pred (length P) ≐ d) ⋏ (length P ≐ succ (pred (length P))) := by
  have hN : Γ ⊢[PRAAx] pred (length P) ≐ d := (congrPred hP).eqTrans (pred_succ d)
  exact .andI hN (hP.eqTrans (congrSucc hN).eqSymm)

/-- The row of the chain at a free index `j < 8`. -/
theorem step_ready (P d Mo k j : PTm n) (hP : Γ ⊢[PRAAx] length P ≐ succ d)
    (outer : Γ ⊢[PRAAx] diskCap P (num 6) one Mo one) (hj : Γ ⊢[PRAAx] lt j (num 8)) :
    Γ ⊢[PRAAx] stepReady chartBody shiftBody d P Mo k j := by
  let N := pred (length P)
  have read := degree_read P d hP
  have hN : Γ ⊢[PRAAx] N ≐ d := read.andE₁
  have hLen : Γ ⊢[PRAAx] length P ≐ succ N := read.andE₂
  unfold stepReady
  simp only [chart_at,shift_at]
  exact .andI ((translated_length P N _).eqTrans (congrSucc hN))
    (.andI (translated_canonical_coefficients P N _ d (succ d) hN)
      (.andI (radius_bounded one two Common.one_le_two)
        (.andI (translated_overlap P N (center j) (center (succ j)) (radiusPoint one two) _ hLen (center_step j hj))
          (translated_outer P N (center j) Mo hLen (center_bound j) outer))))

/-- The eight rows of the chain as one object formula. -/
theorem chain_rows (P d Mo k : PTm n) (hP : Γ ⊢[PRAAx] length P ≐ succ d)
    (outer : Γ ⊢[PRAAx] diskCap P (num 6) one Mo one) :
    Γ ⊢[PRAAx] chainRows chartBody shiftBody d P Mo k (num 8) := by
  unfold chainRows
  ipra_enter [hin] with [hP,outer] using [subst_length,subst_diskCap]
  exact step_ready _ _ _ _ (var 0) hP outer hin

/-- If `|P| ≤ Mo` on `|w| ≤ 6` and `|P| ≤ 2^-q` on `|w| ≤ 1/2` with the backward clock
`q = inputPrecision Mo (clock Mo k 8)`, then `|P(4 + v)| ≤ 2^-k` for `|v| ≤ 1`. -/
theorem shifted_disk_at (P d Mo k v : PTm n) (hP : Γ ⊢[PRAAx] length P ≐ succ d)
    (outer : Γ ⊢[PRAAx] diskCap P (num 6) one Mo one)
    (inner : Γ ⊢[PRAAx] diskCap P one two one (unit (inputPrecision Mo (clock Mo k (num 8)))))
    (hv : Γ ⊢[PRAAx] bounded v one one) :
    Γ ⊢[PRAAx] bounded (evaluate P (qadd (radiusPoint (num 8) two) v)) one (unit k) := by
  let N := pred (length P)
  have read := degree_read P d hP
  have hN : Γ ⊢[PRAAx] N ≐ d := read.andE₁
  have hLen : Γ ⊢[PRAAx] length P ≐ succ N := read.andE₂
  have zeroCenter : Γ ⊢[PRAAx] bounded (center (num 8)) zero two :=
    bound_congr (.eqRefl _) (monus_self (num 8)) (.eqRefl _)
      (radius_bounded (monus (num 8) (num 8)) two Common.one_le_two)
  have h0 : Γ ⊢[PRAAx] length (chart chartBody P (num 8)) ≐ succ d := by
    rw [chart_at]; exact (translated_length P N _).eqTrans (congrSucc hN)
  have can0 : Γ ⊢[PRAAx] canonicalCoefficients (chart chartBody P (num 8)) d (succ d) := by
    rw [chart_at]; exact translated_canonical_coefficients P N _ d (succ d) hN
  have inner0 : Γ ⊢[PRAAx] evaluatedCircle (chart chartBody P (num 8)) (radiusPoint one two) one
      (unit (inputPrecision Mo (clock Mo k (num 8)))) := by
    rw [chart_at]; exact translated_inner P N _ _ hLen zeroCenter inner
  have outer0 : Γ ⊢[PRAAx] evaluatedCircle (chart chartBody P (num 8)) (radiusPoint two one) Mo one := by
    rw [chart_at]; exact translated_outer P N _ Mo hLen (center_bound (num 8)) outer
  have middle := eight_shifts chartBody shiftBody d P Mo k (chain_rows P d Mo k hP outer) h0 can0 inner0 outer0
  have final := middle_at (chart chartBody P zero) k v middle hv
  rw [chart_at] at final
  have last : Γ ⊢[PRAAx] center (zero : PTm n) ≐ radiusPoint (num 8) two :=
    radius_congr (monus_zero (num 8)) (.eqRefl two)
  exact bound_congr ((translation_evaluation P N (center zero) v hLen).eqTrans
    (evaluate_congr (.eqRefl P) (qadd_congr last (.eqRefl v)))) (.eqRefl _) (.eqRefl _) final

#print axioms shifted_disk_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.FinitePolePilotChain
