import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaPunctured

/-! A single derivative neighborhood works for all refinements.
Every nonzero signed step in it has an effective reciprocal for
the unweighted normalized sigma value itself. -/

set_option autoImplicit false
set_option maxHeartbeats 220000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaIsolated

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianBoundedInverseApartness (lower_under_half_error weaken_denominator)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianEuclideanDistanceName (pointCN)
open GaussianExponentialReference (unit_monotone)
open GaussianNameArithmetic (multiplyF multiplyData)
open GaussianNameBounds (U_positive)
open GaussianNameEquivalence (crossEquivalent point_at_later)
open GaussianNameReciprocal (apart anchor nameF nameData product_one)
open GaussianNameRingLaws (oneF)
open GaussianRationalDistanceOrder (distance_symmetric)
open GaussianRationalLowerBounds (lower)
open GaussianRootSchedule (binaryLength binary_length_correct)
open TerminalVacuumJacobiSigmaChartRate (radius clock)
open TerminalVacuumJacobiSigmaNormalize (sigmaF sigma sigma_name)
open TerminalVacuumJacobiSigmaPunctured (sample bound sigma_lower)
open TerminalVacuumJacobiSignedGeometry (size)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def budget (B : PTm n) := binaryLength ((two*B)*two)

private theorem to_apart (f : PR 2) (x B k : PTm n) (hB : Γ ⊢[PRAAx] le one B)
    (hf : Γ ⊢[PRAAx] pointCN f x) (late : Γ ⊢[PRAAx] le (anchor (budget B)) k)
    (h : Γ ⊢[PRAAx] lower (ap2 f k x) one B) :
    Γ ⊢[PRAAx] apart f (budget B) x := by
  let p := anchor (budget B)
  have hu := unit_positive (Γ := Γ) p
  have hc : Γ ⊢[PRAAx] le ((two*B)*two) (unit (budget B)) := (binary_length_correct _).andE₁
  have pay := le_trans hc (unit_monotone (Γ := Γ) (le_add_right (budget B) two))
  have near := distance_symmetric _ _ _ _ hu (point_at_later f x p k hf late)
  have low := lower_under_half_error _ _ _ _ _ _ hB hu h near
    (le_congr (.eqRefl _) (one_mul _).eqSymm pay)
  have h₂ := Common.one_le_mul _ _ Common.one_le_two hB
  have den : Γ ⊢[PRAAx] le (two*B) (unit (budget B)) :=
    le_trans (le_congr (Common.mul_one_right _) (.eqRefl _) (mul_le_mul_left _ Common.one_le_two)) hc
  exact weaken_denominator _ _ _ _ h₂ den low

def height (m d H : PTm n) (u v : ZT n) := budget (bound m d H u v)

theorem sigma_apart (m d H : PTm n) (u v : ZT n)
    (hm : Γ ⊢[PRAAx] le one m) (hd : Γ ⊢[PRAAx] le (num 5) d) (hH : Γ ⊢[PRAAx] le one H)
    (step : Γ ⊢[PRAAx] le one (size u v))
    (small : Γ ⊢[PRAAx] le (unit (radius d H one)*size u v) m) :
    Γ ⊢[PRAAx] apart sigmaF (height m d H u v) (sigma m d H u v) := by
  let p := anchor (height m d H u v)
  let j := p+clock m d H one u v
  have hb : Γ ⊢[PRAAx] le one (bound m d H u v) :=
    Common.one_le_mul _ _ (Common.one_le_mul _ _ Common.one_le_two (U_positive _ _)) (U_positive _ _)
  have late : Γ ⊢[PRAAx] le p (sample m d H j u v) :=
    le_trans (le_add_right _ _) (le_trans (le_add_right _ _) (le_add_right _ _))
  exact to_apart _ _ _ _ hb (sigma_name m d H u v hm hd) late
    (sigma_lower m d H j u v hm hd hH step small (le_add_left _ _))

theorem sigma_reciprocal (m d H : PTm n) (u v : ZT n)
    (hm : Γ ⊢[PRAAx] le one m) (hd : Γ ⊢[PRAAx] le (num 5) d) (hH : Γ ⊢[PRAAx] le one H)
    (step : Γ ⊢[PRAAx] le one (size u v))
    (small : Γ ⊢[PRAAx] le (unit (radius d H one)*size u v) m) :
    let x := sigma m d H u v
    let y := nameData (height m d H u v) x
    Γ ⊢[PRAAx] crossEquivalent (multiplyF sigmaF (nameF sigmaF)) oneF
      (multiplyData sigmaF (nameF sigmaF) x y) x :=
  product_one _ _ _ (sigma_name m d H u v hm hd) (sigma_apart m d H u v hm hd hH step small)

#print axioms sigma_apart
#print axioms sigma_reciprocal

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaIsolated
