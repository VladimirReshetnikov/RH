import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryEulerRealWeight
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.RetainedCharacterTablePrecision
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.RawCharacterWeightPrecision
import IPRADerivations.Core.LogicTactics

/-! Compare the actual factorial-Euler prime rows with a common real-axis
weight and character precision, at a paid dyadic error. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryEulerRealRetiming

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono_one)
open GaussianExponentialReference (unit_monotone)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalHorner (qmul)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono_den distance_symmetric)
open GaussianNameArithmetic (product_distance)
open GaussianRationalRiemannRefinement (term_distance_at)
open GaussianRationalRoundedPower (multiply_distance_bound)
open GeneratedExponentTables (block count)
open CharacterRootPhaseCutoffs (phasePrecisionFloor productBudget)
open ChangedLevelCharacterSamples (sample table_sample_at)
open ChangedLevelPrimeFactor (primeSample)
open CharacterMeanZeroTable (rowBody row_body_at)
open NonprincipalExponentCoefficient (valueTable)
open ComplexQuarticVariation (weight)
open RawCharacterWeightPrecision (weight_later)
open OrdinaryEulerRealWeight (weight_reciprocal_bound retained_weight_at_real weighted_phase_at_real)
open PrincipalRightUnitArithmetic (unitDirichletRow)
open PrincipalTaylorCommonHead (unitSample)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem char_later (q o c d N u : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (ho : Γ ⊢[PRAAx] lt o (count q)) (hc : Γ ⊢[PRAAx] le (phasePrecisionFloor u) c)
    (hcd : Γ ⊢[PRAAx] le c d) :
    Γ ⊢[PRAAx] distanceBounded (sample q o d N) (sample q o c N) productBudget (unit u) := by
  let A := entry (block q) o
  let f := valueTable (sndT A) q (fstT A) d
  let g := valueTable (sndT A) q (fstT A) c
  let i := rem N q
  have pos := Common.pos_of_one_le hq
  have live := Multiplicative.rem_lt' pos N
  have row := term_distance_at rowBody rowBody q f g productBudget (unit u) i
    (RetainedCharacterTablePrecision.retained_table_distance q o c d u pos ho hc hcd) live
  rw [row_body_at, row_body_at] at row
  exact distance_congr (table_sample_at q o d N pos) (table_sample_at q o c N pos) (.eqRefl _) (.eqRefl _) row

theorem char_retiming (q o c d N u : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (ho : Γ ⊢[PRAAx] lt o (count q)) (hc : Γ ⊢[PRAAx] le (phasePrecisionFloor u) c)
    (hd : Γ ⊢[PRAAx] le (phasePrecisionFloor u) d) :
    Γ ⊢[PRAAx] distanceBounded (sample q o c N) (sample q o d N) productBudget (unit u) := by
  ipra_rcases (le_total d c) as forward | reverse with [hq, ho, hc, hd]
  · exact char_later q o d c N u hq ho hd forward
  · exact distance_symmetric _ _ _ _ (unit_positive _) (char_later q o c d N u hq ho hc reverse)

private theorem weight_retiming (K L a b N u : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (hK : Γ ⊢[PRAAx] le u K) (hL : Γ ⊢[PRAAx] le u L) :
    Γ ⊢[PRAAx] distanceBounded (weight K a b N) (weight L a b N) one (unit u) := by
  ipra_rcases (le_total L K) as forward | reverse with [hb, hK, hL]
  · exact distance_radius_mono_den (unit_positive _) (unit_monotone hL) (weight_later L K a b N hb forward)
  · exact distance_symmetric _ _ _ _ (unit_positive _)
      (distance_radius_mono_den (unit_positive _) (unit_monotone hK) (weight_later K L a b N hb reverse))

theorem retained_retiming (q o c d K L p a b den N u : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hN : Γ ⊢[PRAAx] le one N) (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] le b a)
    (hden : Γ ⊢[PRAAx] le one den) (hu : Γ ⊢[PRAAx] le (num 14) u)
    (hc : Γ ⊢[PRAAx] le (phasePrecisionFloor u) c) (hd : Γ ⊢[PRAAx] le (phasePrecisionFloor u) d)
    (hK : Γ ⊢[PRAAx] le u K) (hL : Γ ⊢[PRAAx] le u L) :
    Γ ⊢[PRAAx] distanceBounded (primeSample q o c K p N a b zero zero den)
      (qmul (sample q o d N) (weight L a b N)) (productBudget+two) (unit u) := by
  have floor : Γ ⊢[PRAAx] le (RetainedCharacterDyadicRadius.phaseClock zero) d := by
    unfold RetainedCharacterDyadicRadius.phaseClock phasePrecisionFloor at *
    exact le_trans (le_congr (by ipra_ring) (.eqRefl _) (add_le_add_right (num 526) hu)) hd
  have raw := RetainedCharacterDyadicRadius.sample_bound q o d N zero (Common.pos_of_one_le hq) ho floor
  have hUnit := pw_zero (Γ := Γ) two
  have capChar : Γ ⊢[PRAAx] bounded (sample q o d N) two one :=
    bound_congr (.eqRefl _) ((congrAdd hUnit (.eqRefl _)).eqTrans (by ipra_ring)) hUnit raw
  have capWeight : Γ ⊢[PRAAx] bounded (weight K a b N) one one :=
    GaussianCoefficientNameBounds.bounded_radius_mono _ _ _ _ _ hN (le_refl one)
      (le_congr (one_mul one).eqSymm (one_mul N).eqSymm hN)
      (weight_reciprocal_bound K a b N hN hb ha)
  have compared := product_distance _ _ _ _ productBudget one (unit u) one two (unit_positive u)
    (char_retiming q o c d N u hq ho hc hd) (weight_retiming K L a b N u hb hK hL)
    capWeight capChar
  exact distance_congr (retained_weight_at_real q o c K p a b den N hden).eqSymm
    (.eqRefl _) (by ipra_ring) (.eqRefl _) compared

theorem principal_retiming (q K L p a b den N u : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hden : Γ ⊢[PRAAx] le one den)
    (hK : Γ ⊢[PRAAx] le u K) (hL : Γ ⊢[PRAAx] le u L) :
    Γ ⊢[PRAAx] distanceBounded (unitDirichletRow q K p N a b zero zero den)
      (qmul (unitSample q N) (weight L a b N)) one (unit u) := by
  have unitBound : Γ ⊢[PRAAx] bounded (unitSample q N) one one :=
    bounded_radius_mono_one (Common.eqb_le_one _ _)
      (GaussianDominantPairAlgebra.radius_bounded _ _ (le_refl one))
  have read : Γ ⊢[PRAAx] unitDirichletRow q K p N a b zero zero den ≐
      qmul (unitSample q N) (weight K a b N) :=
    GaussianRationalSyntheticDivision.qmul_congr (.eqRefl _) (weighted_phase_at_real K p a b den N hden)
  exact distance_congr read.eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (multiply_distance_bound _ _ _ _ _ (unit_positive u) unitBound (weight_retiming K L a b N u hb hK hL))

#print axioms retained_retiming
#print axioms principal_retiming

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryEulerRealRetiming
