import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.SmallCharacterPeriods
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.TwoResidueCharacterName
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.RetainedNearRealAxisReport

/-! The positive-width certified band across the critical strip for
all three moduli with exactly two unit residues. -/

set_option autoImplicit false
namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SmallCharacterNearRealReport

open_ipra
open OneSidedReportScaleTerms (reportJT reportLT)
open CountedGridResolutionTerm (resolutionT)
open RetainedReportVertexMinimum (minimumAt)
open RetainedNearRealAxisReport (width minimum_from_axis)
open PrincipalPoleOrdinateFloor (height)
variable {n : ℕ} {Γ : List (Fm PTm n)}

def claim (q y N S i j : PTm n) : Prop :=
  let J := reportJT q y
  let H := J+num 8
  (Γ ⊢[PRAAx] le one S) → (Γ ⊢[PRAAx] le S (two*i)) → (Γ ⊢[PRAAx] le i (num 4*S)) →
  (Γ ⊢[PRAAx] le j (two*(S*H))) → (Γ ⊢[PRAAx] le (width q J*height j (S*H)) S) →
  (Γ ⊢[PRAAx] minimumAt q J (resolutionT q (reportLT N) H) S H i j)

theorem minimum (q r : ℕ) (period : TwoResidueCharacterAxis.periodLaw q r)
    (hq : Γ ⊢[PRAAx] le one (num q : PTm n)) (hr : Γ ⊢[PRAAx] le two (num r : PTm n))
    (y N S i j : PTm n) : claim (Γ := Γ) (num q) y N S i j := by
  intro hS half right row band
  let J := reportJT (num q) y
  let H := J+num 8
  apply minimum_from_axis (num q) y N S i j hq hS (by ipra_le sl half + 30*sl (zero_le i)) right row band
  intro live paid
  exact TwoResidueCharacterName.stored_lower q r period hq.wk hr.wk _ J S H i (S*H) _ live
    hS.wk half.wk right.wk (.eqRefl _) (le_refl _) paid

theorem three (y N S i j : PTm n) : claim (Γ := Γ) (num 3) y N S i j :=
  minimum 3 2 SmallCharacterPeriods.three (Common.one_le_succ two) (le_refl two) y N S i j

theorem four (y N S i j : PTm n) : claim (Γ := Γ) (num 4) y N S i j :=
  minimum 4 3 SmallCharacterPeriods.four (Common.one_le_succ (num 3)) (le_succ_self two) y N S i j

theorem six (y N S i j : PTm n) : claim (Γ := Γ) (num 6) y N S i j :=
  minimum 6 5 SmallCharacterPeriods.six (Common.one_le_succ (num 5))
    (le_of_eq_add (d := num 3) (by ipra_ring)) y N S i j

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SmallCharacterNearRealReport
