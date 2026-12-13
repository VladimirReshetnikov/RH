import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaParityPayment

/-! Use one computed origin reciprocal for the entire fixed Jacobi lattice. All addresses are compared to their normalized name at the requested precision. -/

set_option autoImplicit false
set_option maxHeartbeats 170000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParityQuotient

open_ipra
open LeanProofs.IPRA.Analysis
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianExponentialReference (unit_monotone)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (distanceBounded bounded)
open TerminalVacuumJacobiCoefficient (numerator denominator coefficient_range)
open TerminalVacuumJacobiNormalizedCofinal (ready cost)
open TerminalVacuumJacobiNormalizedLaw (value scale)
open TerminalVacuumJacobiNormalizer (phaseFloor gaussianClock)
open TerminalVacuumJacobiScheduled (coefficient tail)
open TerminalVacuumJacobiSigmaParityBudget (extent self_bound)
open TerminalVacuumJacobiChartOverlap (jF jData)
open TerminalVacuumJacobiNormalizedCofinal (inverseCap windowCap cost_positive)
open TerminalVacuumJacobiOriginApartUniform (apart_at cap_positive)
open TerminalVacuumJacobiWindow (window)
open TerminalVacuumJacobiSigmaParityPayment (index angular radial scheduled)
open GaussianRationalReciprocal (bounded_product_one)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def rawWindow (N d T m h : PTm n) (a b : ZT n) :=
  let k := index N d m h
  window (angular k) (radial d T m k) N (numerator d k) (denominator k) (extent T) a b

def reciprocal (N d T m h : PTm n) :=
  let k := index N d m h
  scale (angular k) (radial d T m k) (numerator d k) (denominator k) (tail d (unit m))

def normalized (N d T m h : PTm n) (a b : ZT n) :=
  qmul (reciprocal N d T m h) (rawWindow N d T m h a b)

theorem close (N d T m h : PTm n) (a b : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (ht : Γ ⊢[PRAAx] le (tail d (unit m)) T) :
    Γ ⊢[PRAAx] distanceBounded (ap2 jF m (jData N d a b)) (normalized N d T m h a b) one (unit m) := by
  have src := TerminalVacuumJacobiScheduled.paid (Γ := Γ) N d (unit m)
  have dst := scheduled N d T m h ht
  have err := TerminalVacuumJacobiNormalizedCofinal.cofinal _ _ _ _ _ _ _ _ _ _ N d _ _ _ _ (unit m)
    zero a b hN hd (unit_positive _) src dst
  exact distance_congr (TerminalVacuumJacobiPointName.name_at m N d a b).eqSymm (.eqRefl _)
    (.eqRefl _) (.eqRefl _) err

theorem reciprocal_bound (N d T m h : PTm n)
    (hd : Γ ⊢[PRAAx] le (num 5) d) (ht : Γ ⊢[PRAAx] le (tail d (unit m)) T) :
    Γ ⊢[PRAAx] bounded (reciprocal N d T m h) (inverseCap d) one := by
  have z := (scheduled N d T m h ht).andE₂.andE₂
  have ap := apart_at d _ _ _ _ hd z.andE₁ z.andE₂
  exact GaussianNameReciprocal.inverse_bound _ _ (cap_positive d) ap

theorem normalized_bound (N d T m h : PTm n) (a b : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (ht : Γ ⊢[PRAAx] le (tail d (unit m)) T) :
    Γ ⊢[PRAAx] bounded (normalized N d T m h a b) (inverseCap d*windowCap) one := by
  have row := (scheduled N d T m h ht).andE₁
  have scale := coefficient_range d (index N d m h) hd
  have hF := Common.one_le_mul _ _ (cost_positive (Γ := Γ) d) (unit_positive m)
  have z := TerminalVacuumJacobiWindowBound.uniform_bound (angular (index N d m h)) _ N _ _ _ a b
    hN scale.andE₁ (le_trans (by ipra_le!) scale.andE₂.andE₁)
    (le_trans (TerminalVacuumJacobiCofinal.head_mono one _ hF) row.andE₁) row.andE₂.andE₂.andE₂.andE₂
  exact bounded_product_one (reciprocal_bound N d T m h hd ht) z

#print axioms close
#print axioms reciprocal_bound
#print axioms normalized_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParityQuotient
