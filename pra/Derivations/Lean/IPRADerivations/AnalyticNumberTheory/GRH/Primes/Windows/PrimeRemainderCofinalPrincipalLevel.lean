import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderCofinalPlaces
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.PrincipalLevelComputedNorm
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.PrincipalLevelModulus
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrincipalLevelWindowRange
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Core.OrderTactics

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
open PrimeRemainderPrincipalPrimeWindows (lower selected_window_room upper)
open PrimeRemainderPairedIntegerWindow (paired_integer_window)
open PrimeRemainderCenterName (source)
open PrincipalLevelComputedNorm (classCount class_count_eq computed_principal_norm normData)
open PrincipalLevelModulus (modulus_within_window_power progression_guards progressionModulus twist_residue windowPower)
open PrincipalLevelPrimeWindowScan (allAvailable)
open PrincipalLevelWindowRange (integer_window_range)

variable {Γ : List (Fm PTm 1)}

/-- Enlarge the cofinal floor to pay the twist discriminant in the
same dyadic scale used to build the place list. -/
def cutoffWithPrincipal (s : Inputs) (t : PTm 1) : PTm 1 :=
  cutoffWithPlaces s t+pw two (nearExponent t*(s.twist+one))

/-- The selected far cutoff for the same cofinal place list. -/
def farCutoff (s : Inputs) (x t : PTm 1) : PTm 1 :=
  selectedCutoff (atNear s x t) (length (fixedPlaces s x t)) (totalPlaceCount x)

def cofinalBase (s : Inputs) (x t : PTm 1) : PTm 1 :=
  weightBase (conductor s.leftModulus x) (farCutoff s x t)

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
  ipra_rcases cofinal_guards s x t large as ⟨⟨_, hlt⟩, _, _, _, _, h62501, _⟩
  have aTwo : Γ ⊢[PRAAx] le two (pw two j) := le_trans (by ipra_le!) h62501
  have hj := le_of_pw_two_le (le_congr (pw_one two).eqSymm (.eqRefl _) aTwo)
  exact modulus_within_window_power s.leftModulus s.twist x k j hj (le_of_lt hlt)

/-- Both physical far-cutoff endpoints on the original computed
place list, together with the conductor payment. -/
theorem cofinal_cutoff_bounds (s : Inputs) (x t : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x) :
    let a := (atNear s x t).geometry.scale
    let N := farCutoff s x t
    let q := conductor s.leftModulus x
    Γ ⊢[PRAAx] le (num 62501) a ⋏ le one q ⋏ le q N ⋏
      le (pw two (pw a two)) N ⋏ le N (pw (num 9) (pw a (num 4))) := by
  let config := atNear s x t
  let a := config.geometry.scale
  let u := length (fixedPlaces s x t)
  let c := totalPlaceCount x
  have baseLarge : Γ ⊢[PRAAx] le (cutoffFloor s t) x := le_trans (le_add_right _ _) large
  ipra_rcases cofinal_guards s x t baseLarge as ⟨_, hFloor, _, hMod, _, aLarge, _⟩
  ipra_rcases fixed_place_ratio s x t baseLarge (radix_room s x t large) as ⟨hr1, hr2⟩
  have far := (paired_integer_window config u c srcF srcG hFloor hr1
    (place_ratio_payment a a u c s.leftModulus (le_refl a) hr2 hMod)).andE₁
  ipra_rcases selected_conductor s x t u c a srcF srcG baseLarge hr1 (le_refl a) hr2 as ⟨hq1, hq2⟩
  exact .andI aLarge (.andI hq1 (.andI hq2 far))

private theorem base_guards (s : Inputs) (x t : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPrincipal s t) x)
    (dCong : Γ ⊢[PRAAx] rem s.twist (num 8) ≐ num 7) :
    let a := (atNear s x t).geometry.scale
    let q := conductor s.leftModulus x
    let N := farCutoff s x t
    let Q := progressionModulus s.leftModulus s.twist x
    let b := cofinalBase s x t
    let W := windowWidth s x t
    Γ ⊢[PRAAx] le (num 62501) a ⋏ le one q ⋏ le one N ⋏ le q N ⋏
      le N (pw (num 9) (pw a (num 4))) ⋏
      le (pw two ((two*classCount s.twist Q b W+two)*W)) b := by
  intro a q N Q b W
  let d := s.twist
  let Q := progressionModulus s.leftModulus d x
  ipra_rcases cofinal_cutoff_bounds s x t srcF srcG (le_trans (le_add_right _ _) large) as
    ⟨aLarge, hq, qLe, hLo, hHi⟩
  have ha : Γ ⊢[PRAAx] le one a := le_trans (Common.one_le_succ (num 62500)) aLarge
  have hN := le_trans (pw_one_le Common.one_le_two _) hLo
  have count := le_congr (class_count_eq d Q b W dCong).eqSymm (.eqRefl a) (field_count_fits s x t large)
  have room := selected_window_room a (classCount d Q b W) q N ha
    (le_trans count (le_base_pw (Γ := Γ) (Common.one_le_succ (num 9)) (a := a))) hq hN qLe hLo
  exact .andI aLarge (.andI hq (.andI hN (.andI qLe (.andI hHi room))))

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
  let d := s.twist
  let Q := progressionModulus s.leftModulus d x
  let b := cofinalBase s x t
  let W := windowWidth s x t
  dsimp only [source] at srcF
  ipra_rcases srcF as ⟨sf1, hPrime, _⟩
  have h4 := Common.pos_of_one_le (by ipra_pos : Γ ⊢[PRAAx] le one (two*two))
  have four : Γ ⊢[PRAAx] dvd (two*two) s.leftModulus :=
    dvd_trans' h4 (Common.succ_pos (num 15))
      (dvd_of_eq' h4 (show Γ ⊢[PRAAx] num 16 ≐ (two*two)*(two*two) by ipra_ring)) sixteen
  have dCong := twist_residue s.leftModulus d sf1 sixteen twistDivides
  ipra_rcases progression_guards s.leftModulus d x sf1 (le_trans Common.one_le_two hPrime.andE₁) four as ⟨q1, q2⟩
  ipra_rcases base_guards s x t srcF srcG large dCong as ⟨b1, b2, b3, b4, _, b6⟩
  have hb : Γ ⊢[PRAAx] le one b :=
    le_trans (by ipra_pos) (weight_base_window _ _ b2 b3 b4).andE₂.andE₁
  exact computed_principal_norm d Q b W hPrime dCong q1 q2 hb
    (pw_one_le (le_trans (Common.one_le_succ (num 62500)) b1) two) b6 supply


/-- Read the admissible range of each original principal window in
integer powers of two, before asking for a prime in it. -/
theorem cofinal_window_range (s : Inputs) (x t i : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPrincipal s t) x)
    (sixteen : Γ ⊢[PRAAx] dvd (num 16) s.leftModulus)
    (twistDivides : Γ ⊢[PRAAx] dvd s.leftModulus (two*(s.twist+one)))
    (hi : Γ ⊢[PRAAx] le i (classCount s.twist (progressionModulus s.leftModulus s.twist x)
      (cofinalBase s x t) (windowWidth s x t))) :
    let b := cofinalBase s x t
    let W := windowWidth s x t
    Γ ⊢[PRAAx] le (pw two W) (lower b W i) ⋏ le (upper b W i) (pw two (pw W (num 13))) := by
  ipra_rcases base_guards s x t srcF srcG large
    (twist_residue s.leftModulus s.twist srcF.andE₁ sixteen twistDivides) as ⟨b1, b2, b3, b4, b5, b6⟩
  exact integer_window_range _ _ _ _ i b1 b2 b3 b4 b5 b6 hi

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderCofinalPrincipalLevel
