import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderCofinalPlaces
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.PrincipalLevelComputedNorm
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.PrincipalLevelModulus

/-! Principal levels on the same cofinal scales and place list used
by the original one-sided comparison. -/

set_option autoImplicit false
set_option maxHeartbeats 950000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderCofinalPrincipalLevel

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH (blog le_of_pw_two_le le_of_pw_two_lt_succ lt_blog_all)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_of_eq' dvd_trans')
open LeanProofs.IPRA.Foundations.DyadicGain (amplitude_absorb)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open PrimeRemainderAdmissibleConductor (conductor selected_conductor)
open PrimeRemainderAdmissibleMultiple (weightBase weight_base_window)
open PrimeRemainderAdmissibleRanks (place_ratio_payment)
open PrimeRemainderCofinalNearScale (atNear cofinal_guards cutoffFloor nearExponent)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces fixedPlaces fixed_place_ratio totalPlaceCount radix_room)
open PrimeRemainderPairedNearBound (selectedCutoff)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeRemainderPrincipalPrimeWindows (selected_window_room)
open PrimeRemainderPairedIntegerWindow (paired_integer_window)
open PrimeRemainderCenterName (source)
open PrincipalLevelComputedNorm (classCount class_count_eq computed_principal_norm normData)
open PrincipalLevelModulus (modulus_within_window_power progression_guards progressionModulus twist_residue windowPower)
open PrincipalLevelPrimeWindowScan (allAvailable)

variable {Γ : List (Fm PTm 1)}

/-- Enlarge the cofinal floor to pay the twist discriminant in the
same dyadic scale used to build the place list. -/
def cutoffWithPrincipal (s : Inputs) (t : PTm 1) : PTm 1 :=
  cutoffWithPlaces s t+pw two (nearExponent t*(s.twist+one))

def cofinalBase (s : Inputs) (x t : PTm 1) : PTm 1 :=
  weightBase (conductor s.leftModulus x)
    (selectedCutoff (atNear s x t) (length (fixedPlaces s x t)) (totalPlaceCount x))

def windowWidth (s : Inputs) (x t : PTm 1) : PTm 1 :=
  pw (atNear s x t).geometry.scale two

/-- The size of the twist is paid by the enlarged floor, independently
of the primes to be found in the windows. -/
theorem field_count_fits (s : Inputs) (x t : PTm 1)
    (large : Γ ⊢[PRAAx] le (cutoffWithPrincipal s t) x) :
    Γ ⊢[PRAAx] le (s.twist+one) (atNear s x t).geometry.scale := by
  let k := nearExponent t
  have hk : Γ ⊢[PRAAx] le one k := le_trans (Common.one_le_succ (num 62500)) (le_add_right _ _)
  have extra : Γ ⊢[PRAAx] le (pw two (k*(s.twist+one))) x :=
    le_trans (le_add_left _ _) large
  have budget := le_of_pw_two_lt_succ (lt_of_le_of_lt extra (lt_blog_all (Γ := Γ) x))
  have bits := Division.le_quo_of_mul_le (Common.pos_of_one_le hk) budget
  exact le_trans (amplitude_absorb (s.twist+one)) (pw_le_pw_exp Common.one_le_two bits)

/-- The actual near exponent pays a common fixed power of the window
width for the source progression modulus. -/
theorem cofinal_modulus_bound (s : Inputs) (x t : PTm 1)
    (large : Γ ⊢[PRAAx] le (cutoffFloor s t) x) :
    Γ ⊢[PRAAx] le (progressionModulus s.leftModulus s.twist x)
      (pw (windowWidth s x t) (windowPower s.leftModulus s.twist (nearExponent t))) := by
  let k := nearExponent t
  let j := quo (blog x) k
  have guard := cofinal_guards s x t large
  have aTwo : Γ ⊢[PRAAx] le two (pw two j) := le_trans
    (le_of_eq_add (d := num 62499) (by ipra_ring)) guard.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
  have hj := le_of_pw_two_le (le_congr (pw_one two).eqSymm (.eqRefl _) aTwo)
  exact modulus_within_window_power s.leftModulus s.twist x k j hj (le_of_lt guard.andE₁.andE₂)

/-- All arithmetic guards of principal level selection at the
cofinal base. The sole prime-distribution input is the supplied
window existence statement at that base. -/
theorem principal_norm_at_cofinal_base (s : Inputs) (x t : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPrincipal s t) x)
    (sixteen : Γ ⊢[PRAAx] dvd (num 16) s.leftModulus)
    (twistDivides : Γ ⊢[PRAAx] dvd s.leftModulus (two*(s.twist+one)))
    (supply : let Q := progressionModulus s.leftModulus s.twist x
      let b := cofinalBase s x t
      let W := windowWidth s x t
      Γ ⊢[PRAAx] allAvailable Q b W (classCount s.twist Q b W)) :
    Γ ⊢[PRAAx] normData s.twist (progressionModulus s.leftModulus s.twist x)
      (cofinalBase s x t) (windowWidth s x t) := by
  let config := atNear s x t
  let a := config.geometry.scale
  let u := length (fixedPlaces s x t)
  let c := totalPlaceCount x
  let N := selectedCutoff config u c
  let q := conductor s.leftModulus x
  let d := s.twist
  let Q := progressionModulus s.leftModulus d x
  let b := cofinalBase s x t
  let W := windowWidth s x t
  have placesLarge : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x := le_trans (le_add_right _ _) large
  have baseLarge : Γ ⊢[PRAAx] le (cutoffFloor s t) x := le_trans (le_add_right _ _) placesLarge
  have guards := cofinal_guards s x t baseLarge
  have ha : Γ ⊢[PRAAx] le one a :=
    le_trans (Common.one_le_succ (num 62500)) guards.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
  have ratio := fixed_place_ratio s x t baseLarge (radix_room s x t placesLarge)
  have place := place_ratio_payment a a u c s.leftModulus (le_refl a) ratio.andE₂ guards.andE₂.andE₂.andE₂.andE₁
  have far : Γ ⊢[PRAAx] le (pw two (pw a two)) N :=
    (paired_integer_window config u c srcF srcG guards.andE₂.andE₁ ratio.andE₁ place).andE₁.andE₁
  have hN := le_trans (pw_one_le Common.one_le_two _) far
  have qSize := selected_conductor s x t u c a srcF srcG baseLarge ratio.andE₁ (le_refl a) ratio.andE₂
  have hb : Γ ⊢[PRAAx] le one b := le_trans (pw_one_le Common.one_le_two _)
    (weight_base_window q N qSize.andE₁ hN qSize.andE₂).andE₂.andE₁
  have h4 := Common.pos_of_one_le (Common.one_le_mul (Γ := Γ) two two Common.one_le_two Common.one_le_two)
  have h16 : Γ ⊢[PRAAx] num 16 ≐ succ (pred (num 16)) := Common.succ_pos (num 15)
  have four : Γ ⊢[PRAAx] dvd (two*two) s.leftModulus :=
    dvd_trans' h4 h16 (dvd_of_eq' h4 (show Γ ⊢[PRAAx] num 16 ≐ (two*two)*(two*two) by ipra_ring)) sixteen
  have dCong := twist_residue s.leftModulus d srcF.andE₁ sixteen twistDivides
  have hD : Γ ⊢[PRAAx] le one d := le_trans Common.one_le_two srcF.andE₂.andE₁.andE₁
  have QLive := progression_guards s.leftModulus d x srcF.andE₁ hD four
  have count := le_congr (class_count_eq d Q b W dCong).eqSymm (.eqRefl a) (field_count_fits s x t large)
  have countMax := le_trans count (le_base_pw (Γ := Γ) (Common.one_le_succ (num 9)) (a := a))
  have room := selected_window_room a (classCount d Q b W) q N ha countMax qSize.andE₁ hN qSize.andE₂ far
  exact computed_principal_norm d Q b W srcF.andE₂.andE₁ dCong QLive.andE₁ QLive.andE₂ hb
    (pw_one_le ha two) room supply

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderCofinalPrincipalLevel
