import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.PrimeWindowRealReciprocalMargin
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Kernel.RetainedRealAxisCenter

/-! A fixed lower margin at the exact named real-axis center. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowRealAxisCenter

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianExponentialReference (unit_monotone)
open GaussianNameReciprocal (anchor apart)
open GaussianRationalHorner (positive_product)
open GaussianRationalLowerBounds (lower)
open GaussianRootSchedule (binaryLength binary_length_correct)
open GeneratedExponentTables (count)
open GeneratedRealCharacterDigits (squarePrincipal)
open GeneratedRealCharacterMargin (lower_of_numerator)
open PrimeWindowPeriodicCharacter (quotient_le)
open PrimeWindowRealReciprocalMargin (fixed_margin)
open PrincipalRawPoleSample (lower_weaken)
open RetainedRealAxisCenter (centerCutoff centerData centerMarginClock center_cutoff_large center_lower_from_prefix)
open RetainedTaylorEvaluationName (nameF)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private abbrev four : PTm n := two*two

/-- Every sufficiently precise observation of the genuine real-character
Taylor name at one has norm at least (1/(4 M^2)). -/
theorem fixed_center_lower (M k o J s : PTm n)
    (hM : Γ ⊢[PRAAx] le two M) (h4 : Γ ⊢[PRAAx] dvd four M) (hk : Γ ⊢[PRAAx] le two k)
    (ho : Γ ⊢[PRAAx] lt o (count (pw M k))) (h : Γ ⊢[PRAAx] squarePrincipal (pw M k) o)
    (hs : Γ ⊢[PRAAx] le (centerMarginClock (pw M k) (M*M)) s) :
    let P := pw M k
    Γ ⊢[PRAAx] lower (ap2 nameF s (centerData P o J)) two (num 8*(M*M)) := by
  let P := pw M k
  let Q := M*M
  let Y := centerCutoff P s
  have hM' := le_of_lt hM
  have hP := Common.pos_of_one_le (pw_one_le hM' k)
  have hQ := Common.one_le_mul M M hM' hM'
  have order := quotient_le M k hM' hk
  have sq : Γ ⊢[PRAAx] le (Q*Q) (P*P) :=
    le_trans (mul_le_mul_right Q order) (mul_le_mul_left P order)
  have hY := le_trans (mul_le_mul_left (num 4) sq) (center_cutoff_large P s)
  have pos : Γ ⊢[PRAAx] le one (num 8*Q) := positive_product _ _ (Common.one_le_succ (num 7)) hQ
  exact center_lower_from_prefix P o J s Q hP ho h hQ hs
    (lower_of_numerator P o Y (num 8*Q) pos (fixed_margin M k o Y hM h4 hk ho h hY))

/-- The observable apartness clock pays for the original evaluator and
the fixed conductor margin. -/
def fixedApartClock (M k : PTm n) : PTm n :=
  centerMarginClock (pw M k) (M*M)+binaryLength (num 8*(M*M))

theorem fixed_center_apart (M k o J : PTm n)
    (hM : Γ ⊢[PRAAx] le two M) (h4 : Γ ⊢[PRAAx] dvd four M) (hk : Γ ⊢[PRAAx] le two k)
    (ho : Γ ⊢[PRAAx] lt o (count (pw M k))) (h : Γ ⊢[PRAAx] squarePrincipal (pw M k) o) :
    Γ ⊢[PRAAx] apart nameF (fixedApartClock M k) (centerData (pw M k) o J) := by
  let Q := M*M
  let B := num 8*Q
  let clock := fixedApartClock M k
  let t := anchor clock
  have hM' := le_of_lt hM
  have hb : Γ ⊢[PRAAx] le one B :=
    positive_product _ _ (Common.one_le_succ (num 7)) (Common.one_le_mul M M hM' hM')
  have ht : Γ ⊢[PRAAx] le (centerMarginClock (pw M k) Q) t :=
    le_trans (le_add_right _ _) (le_add_right _ _)
  have den : Γ ⊢[PRAAx] le B (unit clock) :=
    le_trans (binary_length_correct B).andE₁ (unit_monotone (le_add_left _ _))
  exact lower_weaken _ one (unit clock) two B (unit_positive _) hb
    (le_congr (one_mul _).eqSymm (.eqRefl _)
      (le_trans den (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right _ (Common.one_le_succ one)))))
    (fixed_center_lower M k o J t hM h4 hk ho h ht)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowRealAxisCenter
