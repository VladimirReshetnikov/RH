import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiInverseDisplacement
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiLateQuotientSchedule

/-! In the signed quotient of native chart values, the physical
displacement can be observed at an independently late CM snapshot. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiExternalStepQuotient

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianNameReciprocal (inverse_bound)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_symmetric distance_triangle_scaled_left
  norm_from_distance_same)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalReciprocal (reciprocal bounded_product_one bounded_negative bound_congr)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRootSchedule (binaryLength binary_length_correct)
open MetricTactics (bounded_sum_same)
open TerminalVacuumJacobiAcrossQuotient (minimumIndex)
open TerminalVacuumJacobiAcrossWindow (errorCap)
open TerminalVacuumJacobiCoefficient (numerator denominator coefficient_range)
open TerminalVacuumJacobiGaugeNameQuotient (quotient_from_names valueAccuracy value_against_name)
open TerminalVacuumJacobiGaugeNormalized (holomorphicValue)
open TerminalVacuumJacobiGaugeValueName (nameF data)
open TerminalVacuumJacobiHorizontalRate (maxFrequency)
open TerminalVacuumJacobiInverseDisplacement (inverse_later)
open TerminalVacuumJacobiJointQuotientSchedule (Schedule)
open TerminalVacuumJacobiNormalizedVerticalQuotient (observationFloor)
open TerminalVacuumJacobiNormalizedGaugeCofinal (ready)
open TerminalVacuumJacobiOrigin (normalizer)
open TerminalVacuumJacobiOriginApartUniform (cap cap_positive apart_at)
open TerminalVacuumJacobiSignedGeometry (displacement size)
open TerminalVacuumJacobiVerticalIncrement (extent)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def valueCap (d : PTm n) := one+cap d*TerminalVacuumJacobiGaugeBound.cap

def clock (d A E : PTm n) := binaryLength ((num 32*A*(two*valueCap d))*E)

private theorem name_bound (p q g k N d h H K L E j : PTm n) (a b : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (hE : Γ ⊢[PRAAx] le one E) (late : Γ ⊢[PRAAx] le E (unit j))
    (paid : Γ ⊢[PRAAx] ready p q g k h N d H K L E) :
    Γ ⊢[PRAAx] bounded (ap2 nameF j (data N d H a b)) (valueCap d) one := by
  let c := numerator d h
  let e := denominator h
  let X := holomorphicValue p q g k N c e H K L a b
  let Y := ap2 nameF j (data N d H a b)
  let C := cap d
  let R := TerminalVacuumJacobiGaugeBound.cap (n := n)
  have coeff := coefficient_range d h hd
  have he := coeff.andE₁
  have hc : Γ ⊢[PRAAx] le e c := le_trans (by ipra_le!) coeff.andE₂.andE₁
  have raw := paid.andE₁
  have hz := apart_at d h g k L hd paid.andE₂.andE₂.andE₁ paid.andE₂.andE₂.andE₂
  have inv := inverse_bound (normalizer g k c e (succ L)) C (cap_positive d) hz
  have ht := TerminalVacuumJacobiGaugeCofinal.head_positive (Γ := Γ) (TerminalVacuumJacobiNormalizedGaugeCofinal.cost d*E)
  have window := TerminalVacuumJacobiGaugeBound.uniform_bound p q N c e H K a b hN he hc
    (le_trans ht raw.andE₁) raw.andE₂.andE₂.andE₂.andE₂
  have base : Γ ⊢[PRAAx] bounded X (C*R) one := bounded_product_one inv window
  have nameNear := value_against_name p q g k N d h H K L E j a b hN hd hE late paid
  have swapped := distance_symmetric X Y one E hE nameNear
  have near := distance_radius_mono Y X one E one one hE (le_refl one)
    (le_congr (by ipra_ring) (one_mul E).eqSymm hE) swapped
  exact norm_from_distance_same (le_refl one) near base

private theorem independent_snapshot (d A E N r s X Y : PTm n) (u v : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le (num 5) d) (hE : Γ ⊢[PRAAx] le one E)
    (step : Γ ⊢[PRAAx] le one (size u v)) (relative : Γ ⊢[PRAAx] le N (A*size u v))
    (hr : Γ ⊢[PRAAx] le (clock d A E) r) (hs : Γ ⊢[PRAAx] le (clock d A E) s)
    (hX : Γ ⊢[PRAAx] bounded X (valueCap d) one) (hY : Γ ⊢[PRAAx] bounded Y (valueCap d) one) :
    Γ ⊢[PRAAx] distanceBounded (qmul (reciprocal (displacement d r N u v)) (qsub Y X))
      (qmul (reciprocal (displacement d s N u v)) (qsub Y X)) one E := by
  let T := clock d A E
  let R := reciprocal (displacement d r N u v)
  let S := reciprocal (displacement d s N u v)
  let W := qsub Y X
  have weight : Γ ⊢[PRAAx] bounded W (two*valueCap d) one :=
    bound_congr (.eqRefl _) (by ipra_ring) (.eqRefl _)
      (bounded_sum_same (le_refl one) hY (bounded_negative X (valueCap d) one (le_refl one) hX))
  have raw := inverse_later d r s N A T u v hN hd step relative hr hs
  have mix := distance_mul_left_one (unit_positive T) weight raw
  have paid := (binary_length_correct (Γ := Γ) ((num 32*A*(two*valueCap d))*E)).andE₁
  have fit : Γ ⊢[PRAAx] le (((two*valueCap d)*(num 32*A))*E) (one*unit T) :=
    le_congr (by ipra_ring) (one_mul _).eqSymm paid
  exact distance_radius_mono _ _ _ _ _ _ (unit_positive T) hE fit
    (distance_congr (qmul_commutative W R) (qmul_commutative W S) (.eqRefl _) (.eqRefl _) mix)

/-- Transport an existing derivative estimate to an independently
observed displacement, paying one additional reciprocal accuracy unit. -/
theorem transport (S : Schedule n) (N d H A E i j r D R : PTm n) (a b u v : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (hA : Γ ⊢[PRAAx] le one A) (hE : Γ ⊢[PRAAx] le one E)
    (step : Γ ⊢[PRAAx] le one (size u v)) (relative : Γ ⊢[PRAAx] le N (A*size u v))
    (hI : Γ ⊢[PRAAx] le (valueAccuracy A E) (unit i)) (hJ : Γ ⊢[PRAAx] le (valueAccuracy A E) (unit j))
    (hr : Γ ⊢[PRAAx] le (clock d A E) r) (hs : Γ ⊢[PRAAx] le (clock d A E) S.coefficient)
    (values : Γ ⊢[PRAAx] ready S.phase S.radial S.originPhase S.originRadial S.coefficient N d H
      (succ S.lastMode) S.originIndex (valueAccuracy A E))
    (base : Γ ⊢[PRAAx] distanceBounded
      (qmul (reciprocal (displacement d S.coefficient N u v))
        (qsub (ap2 nameF j (data N d H (a+u) (b+v))) (ap2 nameF i (data N d H a b))))
      D (R*E+two*(num 7*N)) ((num 7*N)*E)) :
    Γ ⊢[PRAAx] distanceBounded
      (qmul (reciprocal (displacement d r N u v))
        (qsub (ap2 nameF j (data N d H (a+u) (b+v))) (ap2 nameF i (data N d H a b))))
      D (R*E+num 3*(num 7*N)) ((num 7*N)*E) := by
  let K := succ S.lastMode
  let V := valueAccuracy A E
  have hV : Γ ⊢[PRAAx] le one V :=
    Common.one_le_mul _ _ (Common.one_le_mul _ _ (by ipra_le!) hA) hE
  have xb := name_bound S.phase S.radial S.originPhase S.originRadial N d S.coefficient H K S.originIndex V i
    a b hN hd hV hI values
  have yb := name_bound S.phase S.radial S.originPhase S.originRadial N d S.coefficient H K S.originIndex V j
    (a+u) (b+v) hN hd hV hJ values
  have perturbation := independent_snapshot d A E N r S.coefficient _ _ u v hN hd hE step relative hr hs xb yb
  have hDen := Common.one_le_mul _ _ (by ipra_le! : Γ ⊢[PRAAx] le one (num 7)) hN
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (distance_triangle_scaled_left hE hDen perturbation base)

/-- The actual quotient may use any sufficiently late CM observation
of the signed displacement. The external observation need not agree
with the value and derivative comparison clock. -/
theorem quotient (S : Schedule n) (N d H B A E i j l r : PTm n) (a b u v : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le (num 5) d) (hA : Γ ⊢[PRAAx] le one A)
    (step : Γ ⊢[PRAAx] le one (size u v)) (short : Γ ⊢[PRAAx] lt (zabs v) N)
    (early : Γ ⊢[PRAAx] le (zabs b) H) (late : Γ ⊢[PRAAx] le (zabs (b+v)) H)
    (band : Γ ⊢[PRAAx] le (zabs b) (N*B))
    (relative : Γ ⊢[PRAAx] le N (A*size u v)) (hE : Γ ⊢[PRAAx] le one E)
    (hI : Γ ⊢[PRAAx] le (valueAccuracy A E) (unit i))
    (hJ : Γ ⊢[PRAAx] le (valueAccuracy A E) (unit j)) (hL : Γ ⊢[PRAAx] le E (unit l))
    (hR : Γ ⊢[PRAAx] le (clock d A E) r)
    (small : Γ ⊢[PRAAx] le (extent d*maxFrequency B (succ S.lastMode)*size u v) N)
    (clocks : Γ ⊢[PRAAx]
      TerminalVacuumJacobiNormalizedGaugeCofinal.ready S.phase S.radial S.originPhase S.originRadial
        S.coefficient N d H (succ S.lastMode) S.originIndex (valueAccuracy A E) ⋏
      TerminalVacuumJacobiNormalizedDerivativeCofinal.ready S.phase S.radial S.originPhase S.originRadial
        S.coefficient N d H B (succ S.lastMode) S.originIndex E ⋏
      le (minimumIndex A) S.lastMode ⋏
      le (phasePrecisionFloor (observationFloor N (succ S.lastMode))) S.phase ⋏
      le (observationFloor N (succ S.lastMode)) S.coefficient ⋏
      le (observationFloor N (succ S.lastMode)) S.radial ⋏ le (num 6*succ S.lastMode) S.radial ⋏
      le (clock d A E) S.coefficient) :
    let X := ap2 nameF i (data N d H a b)
    let Y := ap2 nameF j (data N d H (a+u) (b+v))
    let D := ap2 TerminalVacuumJacobiDerivativeName.nameF l (TerminalVacuumJacobiDerivativeName.data N d H B a b)
    let R := (num 4*(cap d*errorCap d B))*size u v
    Γ ⊢[PRAAx] distanceBounded (qmul (reciprocal (displacement d r N u v)) (qsub Y X))
      D (R*E+num 3*(num 7*N)) ((num 7*N)*E) := by
  intro X Y D R
  ipra_obtain ⟨values,derivative,high,hp,hh,hq,tail,extra⟩ := clocks
  have base := quotient_from_names S.phase S.radial S.originPhase S.originRadial N d S.coefficient H B
    S.lastMode S.originIndex A E i j l a b u v hN hd hA step short early late band
    hp hh hq tail values.andE₂.andE₂.andE₁ values.andE₂.andE₂.andE₂ small high relative hE hI hJ hL values derivative
  exact transport S N d H A E i j r D R a b u v hN hd hA hE step relative hI hJ hR extra values base

#print axioms transport
#print axioms quotient

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiExternalStepQuotient
