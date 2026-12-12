import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiGaugeValueName
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiNamedSignedQuotient
import IPRADerivations.Analysis.Euler.CompactExhaustion.ParameterBounds.GaussianEulerExponentCompactBounds

/-! Differences of independently observed native Jacobi values can
replace the finite endpoints in the signed Fourier quotient. The
extra value precision compensates for the reciprocal displacement. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiGaugeNameQuotient

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open GaussianCoefficientNameBounds (unit)
open GaussianEulerExponentCompactBounds (negative_distance)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_symmetric distance_triangle_scaled_left)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (distanceBounded qsub)
open GaussianRationalReciprocal (reciprocal)
open GaussianRationalRoundedPower (distance_mul_left)
open QSumTactics (qsum_distance_add_same)
open TerminalVacuumJacobiAcrossQuotient (minimumIndex)
open TerminalVacuumJacobiAcrossWindow (errorCap)
open TerminalVacuumJacobiCoefficient (numerator denominator)
open TerminalVacuumJacobiGaugeNormalized (holomorphicValue)
open TerminalVacuumJacobiGaugeValueName (nameF data name_at)
open TerminalVacuumJacobiGaugeValueSchedule (paid ready_mono)
open TerminalVacuumJacobiHorizontalRate (maxFrequency)
open TerminalVacuumJacobiNamedSignedQuotient (quotient_against_name)
open TerminalVacuumJacobiNormalizedGaugeCofinal (ready)
open TerminalVacuumJacobiNormalizedSignedQuotient (relative_cutoff_paid)
open TerminalVacuumJacobiNormalizedVerticalQuotient (observationFloor)
open TerminalVacuumJacobiNormalizer (phaseFloor gaussianClock)
open TerminalVacuumJacobiOriginApartUniform (cap)
open TerminalVacuumJacobiSignedGeometry (displacement displacement_lower size)
open TerminalVacuumJacobiVerticalIncrement (extent)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)

def valueAccuracy (A E : PTm n) := num 8*A*E

/-- At any paid accuracy, the native chart value agrees with an
independently late literal normalized Fourier observation. -/
theorem value_against_name (p q g k N d h H K L E j : PTm n) (a b : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (hE : Γ ⊢[PRAAx] le one E) (late : Γ ⊢[PRAAx] le E (unit j))
    (old : Γ ⊢[PRAAx] ready p q g k h N d H K L E) :
    Γ ⊢[PRAAx] distanceBounded
      (holomorphicValue p q g k N (numerator d h) (denominator h) H K L a b)
      (ap2 nameF j (data N d H a b)) one E := by
  have later := ready_mono _ _ _ _ _ N d H _ _ E (unit j) late (paid N d H (unit j))
  have both := TerminalVacuumJacobiNormalizedGaugeCofinal.cofinal p _ q _ g _ k _ h _ N d H K _ L _ E zero
    a b hN hd hE old later
  exact distance_congr (.eqRefl _) (name_at j N d H a b).eqSymm (.eqRefl _) (.eqRefl _) both

private theorem quotient_perturbation (d h N A E X Y X' Y' : PTm n) (u v : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le (num 5) d) (hA : Γ ⊢[PRAAx] le one A)
    (hE : Γ ⊢[PRAAx] le one E) (step : Γ ⊢[PRAAx] le one (size u v))
    (relative : Γ ⊢[PRAAx] le N (A*size u v))
    (left : Γ ⊢[PRAAx] distanceBounded X' X one (valueAccuracy A E))
    (right : Γ ⊢[PRAAx] distanceBounded Y' Y one (valueAccuracy A E)) :
    let Z := reciprocal (displacement d h N u v)
    Γ ⊢[PRAAx] distanceBounded (qmul Z (qsub Y' X')) (qmul Z (qsub Y X)) one E := by
  intro Z
  let m := size u v
  let C := num 4*N
  let V := valueAccuracy A E
  have hC : Γ ⊢[PRAAx] le one C := Common.one_le_mul _ _ (by ipra_le!) hN
  have hV : Γ ⊢[PRAAx] le one V :=
    Common.one_le_mul _ _ (Common.one_le_mul _ _ (by ipra_le!) hA) hE
  have norm := GaussianRationalLowerBounds.inverse_bound (displacement d h N u v) m C step hC
    (displacement_lower d h N u v hd hN)
  have diff := qsum_distance_add_same hV right (negative_distance X' X one V hV left)
  have quot := distance_mul_left step hV norm diff
  have fit : Γ ⊢[PRAAx] le ((C*(one+one))*E) (one*(m*V)) := by
    unfold C V valueAccuracy
    ipra_le 8*𝔞 E*sl relative
  exact distance_radius_mono _ _ _ _ _ _ (Common.one_le_mul _ _ step hV) hE fit quot

/-- The quotient of two native chart value observations agrees with
the independently observed native derivative up to the signed
physical step error and two accuracy units. -/
theorem quotient_from_names (p q g k N d h H B M L A E i j l : PTm n) (a b u v : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le (num 5) d) (hA : Γ ⊢[PRAAx] le one A)
    (step : Γ ⊢[PRAAx] le one (size u v)) (short : Γ ⊢[PRAAx] lt (zabs v) N)
    (early : Γ ⊢[PRAAx] le (zabs b) H) (late : Γ ⊢[PRAAx] le (zabs (b+v)) H)
    (band : Γ ⊢[PRAAx] le (zabs b) (N*B))
    (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor (observationFloor N (succ M))) p)
    (hh : Γ ⊢[PRAAx] le (observationFloor N (succ M)) h)
    (clock : Γ ⊢[PRAAx] le (observationFloor N (succ M)) q)
    (qTail : Γ ⊢[PRAAx] le (num 6*succ M) q)
    (hg : Γ ⊢[PRAAx] le (phaseFloor n) g)
    (hk : Γ ⊢[PRAAx] le (gaussianClock (numerator d h) (denominator h) L) (unit k))
    (small : Γ ⊢[PRAAx] le (extent d*maxFrequency B (succ M)*size u v) N)
    (high : Γ ⊢[PRAAx] le (minimumIndex A) M)
    (relative : Γ ⊢[PRAAx] le N (A*size u v))
    (hE : Γ ⊢[PRAAx] le one E)
    (hI : Γ ⊢[PRAAx] le (valueAccuracy A E) (unit i))
    (hJ : Γ ⊢[PRAAx] le (valueAccuracy A E) (unit j))
    (hL : Γ ⊢[PRAAx] le E (unit l))
    (valuePaid : Γ ⊢[PRAAx] ready p q g k h N d H (succ M) L (valueAccuracy A E))
    (derivPaid : Γ ⊢[PRAAx] TerminalVacuumJacobiNormalizedDerivativeCofinal.ready p q g k h N d H B (succ M) L E) :
    let X := ap2 nameF i (data N d H a b)
    let Y := ap2 nameF j (data N d H (a+u) (b+v))
    let R := (num 4*(cap d*errorCap d B))*size u v
    Γ ⊢[PRAAx] distanceBounded (qmul (reciprocal (displacement d h N u v)) (qsub Y X))
      (ap2 TerminalVacuumJacobiDerivativeName.nameF l (TerminalVacuumJacobiDerivativeName.data N d H B a b))
      (R*E+two*(num 7*N)) ((num 7*N)*E) := by
  intro X Y R
  let V := valueAccuracy A E
  have hV : Γ ⊢[PRAAx] le one V :=
    Common.one_le_mul _ _ (Common.one_le_mul _ _ (by ipra_le!) hA) hE
  have hD : Γ ⊢[PRAAx] le one (num 7*N) := Common.one_le_mul _ _ (by ipra_le!) hN
  have left := value_against_name p q g k N d h H (succ M) L V i a b hN hd hV hI valuePaid
  have right := value_against_name p q g k N d h H (succ M) L V j (a+u) (b+v) hN hd hV hJ valuePaid
  have perturb := quotient_perturbation d h N A E _ _ X Y u v hN hd hA hE step relative
    (distance_symmetric _ _ _ _ hV left) (distance_symmetric _ _ _ _ hV right)
  have cut := relative_cutoff_paid A N M u v high relative
  have localQuotient := quotient_against_name p q g k N d h H B M L E l a b u v hN hd step short early late band
    hp hh clock qTail hg hk small cut.andE₁ cut.andE₂ hE hL derivPaid
  exact distance_congr (.eqRefl _) (.eqRefl _) (by unfold R; ipra_ring) (.eqRefl _)
    (distance_triangle_scaled_left hE hD perturb localQuotient)

#print axioms value_against_name
#print axioms quotient_from_names

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiGaugeNameQuotient
