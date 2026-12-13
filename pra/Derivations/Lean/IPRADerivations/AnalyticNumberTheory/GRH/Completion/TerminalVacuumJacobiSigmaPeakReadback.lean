import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaPeakSeparation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaHalfUnit

/-! A zero of the normalized Jacobi name forces the raw window to be small even after advancing its phase clock. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaPeakReadback

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianNameEquivalence (crossEquivalent cross_diagonal_at)
open GaussianNameRingLaws (zeroF zero_at)
open GaussianRationalDistanceOrder (distance_congr distance_triangle_same)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (bounded)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalReciprocal (bounded_product_one_left bound_congr)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianReciprocalHorner (qmul_associative qmul_one_right)
open GaussianRootSchedule (binaryLength binary_length_correct)
open TerminalVacuumJacobiCoefficient (numerator denominator coefficient_range)
open TerminalVacuumJacobiCofinal (head_mono)
open TerminalVacuumJacobiNormalizedCofinal (cost cost_positive cofinal ready)
open TerminalVacuumJacobiNormalizedLaw (scale value)
open TerminalVacuumJacobiNormalizer (scheduled_reciprocal)
open TerminalVacuumJacobiOrigin (normalizer)
open TerminalVacuumJacobiPointName (nameF data name_at)
open TerminalVacuumJacobiScheduled (tail phase gaussian coefficient paid)
open TerminalVacuumJacobiSigmaCoordinates (halfAddress)
open TerminalVacuumJacobiSigmaPeakSeparation (threshold clock separation)
open TerminalVacuumJacobiWindow (window body)
open TerminalVacuumJacobiWindowBound (uniform_bound cap)
open private gaussian_origin from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiScheduled

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem recover (p q N d E : PTm n) (a b : ZT n)
    (hd : Γ ⊢[PRAAx] le (num 5) d) :
    let L := tail d E
    let r := coefficient N d E
    let c := numerator d r
    let e := denominator r
    let z := normalizer (phase N d E) (gaussian N d E) c e (succ L)
    Γ ⊢[PRAAx] qmul z (value p q (phase N d E) (gaussian N d E) N c e (succ L) L a b) ≐
      window p q N c e (succ L) a b := by
  intro L r c e z
  let w := window p q N c e (succ L) a b
  let u := scale (phase N d E) (gaussian N d E) c e L
  have h := coefficient_range d r hd
  have inv := scheduled_reciprocal _ _ c e L h.andE₁ h.andE₂.andE₁
    (paid (Γ := Γ) N d E).andE₂.andE₂.andE₁ (gaussian_origin N d E)
  exact (qmul_associative z u w).eqSymm.eqTrans ((qmul_congr inv (.eqRefl w)).eqTrans
    ((qmul_commutative _ w).eqTrans (qmul_one_right w (GaussianRationalFiniteSum.sum_canonical body _ _))))

theorem small (j N d s x : PTm n) (a b : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (hz : Γ ⊢[PRAAx] crossEquivalent nameF zeroF (data N d a b) x) :
    let E := unit j
    let r := coefficient N d E
    Γ ⊢[PRAAx] bounded (window (phase N d E+s) (gaussian N d E) N
      (numerator d r) (denominator r) (succ (tail d E)) a b) (cap*(one+two)) E := by
  intro E r
  let L := tail d E
  let p := phase N d E
  let q := gaussian N d E
  let c := numerator d r
  let e := denominator r
  have hE := unit_positive (Γ := Γ) j
  have h := paid (Γ := Γ) N d E
  have advanced : Γ ⊢[PRAAx] ready (p+s) q p q r N d (succ L) L E :=
    .andI (.andI h.andE₁.andE₁ (.andI (le_trans h.andE₁.andE₂.andE₁ (le_add_right _ _))
      h.andE₁.andE₂.andE₂)) h.andE₂
  have near := cofinal (p+s) p q q p p q q r r N d (succ L) (succ L) L L E zero a b hN hd hE advanced h
  have obs := distance_congr (name_at j N d a b) (zero_at j x) (.eqRefl _) (.eqRefl _) (cross_diagonal_at j hz)
  have little := MetricTactics.bounded_of_distance_zero hE (distance_triangle_same _ _ _ _ _ _ hE near obs)
  have range := coefficient_range d r hd
  have hF := Common.one_le_mul _ _ (cost_positive d) hE
  have base := h.andE₂.andE₁
  have norm := uniform_bound p q one c e (succ L) (ZT.ofNat zero) (ZT.ofNat zero) (le_refl _) range.andE₁
    (le_trans (by ipra_le!) range.andE₂.andE₁)
    (le_trans (head_mono _ _ hF) base.andE₁) base.andE₂.andE₂.andE₂.andE₂
  exact bound_congr (recover (p+s) q N d E a b hd) (.eqRefl _) (.eqRefl _)
    (bounded_product_one_left hE norm little)

#print axioms small

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaPeakReadback
