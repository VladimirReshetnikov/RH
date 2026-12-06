import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderCofinalPlaces
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.BehrendSparsePlaces
import IPRADerivations.AnalyticNumberTheory.PrimeNumberTheorem.Moduli.PsiModulus

/-! The fixed-place list used by the paired near cutoff satisfies
the original sparse-place condition at its computed field rank. -/

set_option autoImplicit false
set_option maxHeartbeats 925000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderCofinalPlaceSparsity

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.PsiModulus (le_fact)
open LeanProofs.IPRA.Foundations.DyadicGain (amplitude_absorb)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH (blog blog_le_of_succ le_of_pw_two_le le_of_pw_two_lt_succ lt_blog_all)
open BehrendOriginalPlaces (place_list_length q1)
open BehrendSelectedOriginalPlaces (selected_place_count)
open BehrendShellScale (side)
open BehrendSignedPlaceRatio (signedRatio primeComplement)
open BehrendSparsePlaces (prime_sparse)
open PrimeRemainderAdmissibleRanks
  (fieldExponent field_exponent_log_bound placePeriod placePeriodExponent sparsityCutoff sparsity_order_room)
open PrimeRemainderAdmissibleScale (cutoff_log_dyadic_bounds)
open PrimeRemainderCofinalNearScale (atNear cofinal_guards cutoffFloor nearExponent)
open PrimeRemainderCofinalPlaces (width fixedPlaces cutoffWithPlaces field_fit radix_room)
open PrimeRemainderHarmonicBound (logNum)
open PrimeRemainderPairedSourceConfiguration (Inputs)

variable {Γ : List (Fm PTm 1)}

/-- A finite harmonic observation at the ordinary near cutoff, with
enough denominator to pay the dyadic rounding error there. -/
def nearLogDenominator (M n : PTm 1) : PTm 1 := fact (two*(M*n))

/-- The original near scale gives both harmonic bounds used in the
strict sparsity order estimate, at a computed positive denominator. -/
theorem near_harmonic_bounds (s : Inputs) (n t M : PTm 1)
    (large : Γ ⊢[PRAAx] le (cutoffFloor s t) n) (hM : Γ ⊢[PRAAx] le one M) :
    let F := nearLogDenominator M n
    let V := logNum M F n
    Γ ⊢[PRAAx] le one F ⋏ le (fieldExponent n*F) (num 32*V) ⋏ le (num 1000000*V) (n*F) := by
  intro F V
  let k := nearExponent t
  let j := quo (blog n) k
  let a := (atNear s n t).geometry.scale
  let T := j*succ k
  have guard := cofinal_guards s n t large
  have aLarge := guard.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
  have aTwo : Γ ⊢[PRAAx] le two a :=
    le_trans (le_of_eq_add (d := num 62499) (by ipra_ring)) aLarge
  have ha := le_trans Common.one_le_two aTwo
  have low := guard.andE₁.andE₁
  have hn := le_trans (pw_one_le ha k) low
  have bit : Γ ⊢[PRAAx] le (num 8) (blog n) := by
    have kEight : Γ ⊢[PRAAx] le (num 8) k :=
      le_trans (le_of_eq_add (d := num 62493) (by ipra_ring)) (le_add_right (num 62501) (num 214*t))
    have size := le_trans (pw_le_pw (num 8) aTwo) (le_trans (pw_le_pw_exp ha kEight) low)
    exact le_of_pw_two_lt_succ (lt_of_le_of_lt size (lt_blog_all n))
  have span : Γ ⊢[PRAAx] le (two*(M*pw two (blog n))) (two*(M*n)) :=
    mul_le_mul_left two (mul_le_mul_left M (blog_le_of_succ (Common.pos_of_one_le hn)))
  have denom : Γ ⊢[PRAAx] le (two*(M*n)) F := le_fact (two*(M*n))
  have fPos : Γ ⊢[PRAAx] le one F :=
    le_trans (Common.one_le_mul _ _ Common.one_le_two (Common.one_le_mul _ _ hM hn)) denom
  have field := field_exponent_log_bound n M F hM bit hn (le_trans span denom)
  have cutUpper : Γ ⊢[PRAAx] le n (pw two T) :=
    le_congr (.eqRefl _) (pw_pow two j (succ k)) (le_of_lt guard.andE₁.andE₂)
  have logUpper := (cutoff_log_dyadic_bounds M F n (blog n) T hM
    (blog_le_of_succ (Common.pos_of_one_le hn)) cutUpper).andE₂
  have headroom := guard.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂
  have jk : Γ ⊢[PRAAx] le (num 1000000*T) (a*j) := by
    refine le_congr ?_ (.eqRefl _) (mul_le_mul_right j headroom)
    dsimp only [T]
    ipra_ring
  have tj : Γ ⊢[PRAAx] le j a := amplitude_absorb j
  have kTwo : Γ ⊢[PRAAx] le two k :=
    le_trans (le_of_eq_add (d := num 62499) (by ipra_ring)) (le_add_right (num 62501) (num 214*t))
  have payment := le_trans jk (le_trans (mul_le_mul_left a tj)
    (le_trans (le_congr (Common.pw_two a) (.eqRefl _) (pw_le_pw_exp ha kTwo)) low))
  have weighted : Γ ⊢[PRAAx] le (num 1000000*V) ((num 1000000*T)*F) :=
    le_congr (.eqRefl _) (by ipra_ring) (mul_le_mul_left (num 1000000) logUpper)
  exact .andI fPos (.andI field (le_trans weighted (mul_le_mul_right F payment)))

/-- The actual near and auxiliary ranks meet the strict order-size
guard required for sparse places. -/
theorem order_size_guard (s : Inputs) (n t : PTm 1)
    (large : Γ ⊢[PRAAx] le (cutoffFloor s t) n) :
    Γ ⊢[PRAAx] lt (two*placePeriod (fieldExponent n)*(sparsityCutoff n+one))
      (pw two (fieldExponent n)) := by
  let F := nearLogDenominator one n
  let a := (atNear s n t).geometry.scale
  have guard := cofinal_guards s n t large
  have haTwo : Γ ⊢[PRAAx] le two a := le_trans
    (le_of_eq_add (d := num 62499) (by ipra_ring)) guard.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
  have hn := le_trans (pw_one_le (le_trans Common.one_le_two haTwo) (nearExponent t)) guard.andE₁.andE₁
  have aToOrder := (field_fit s n t large).andE₂.andE₂.andE₁
  have hExp : Γ ⊢[PRAAx] le one (fieldExponent n) :=
    le_of_pw_two_le (le_congr (pw_one two).eqSymm (.eqRefl _) (le_trans haTwo aToOrder))
  have logRoom := near_harmonic_bounds s n t one large (le_refl one)
  exact sparsity_order_room n one F hn hExp logRoom.andE₁ logRoom.andE₂.andE₁ logRoom.andE₂.andE₂

/-- The actual fixed markings used by the cofinal paired near
comparison exclude the two signed ratios at each live prime. -/
theorem fixed_places_sparse (s : Inputs) (n t ℓ i j r w v : PTm 1)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) n)
    (hq : Γ ⊢[PRAAx] le one s.leftModulus)
    (fourDiv : Γ ⊢[PRAAx] dvd (two*two) s.leftModulus)
    (ellPrime : Γ ⊢[PRAAx] prime ℓ)
    (ellBound : Γ ⊢[PRAAx] le ℓ (sparsityCutoff n))
    (hi : Γ ⊢[PRAAx] le one i) (hij : Γ ⊢[PRAAx] lt i j)
    (hj : Γ ⊢[PRAAx] lt j (placePeriod (fieldExponent n)))
    (hr : Γ ⊢[PRAAx] lt r (length (fixedPlaces s n t)))
    (hw : Γ ⊢[PRAAx] lt w (length (fixedPlaces s n t)))
    (hv : Γ ⊢[PRAAx] lt v (length (fixedPlaces s n t))) :
    let P := fixedPlaces s n t
    let S := fieldExponent n
    let D := primeComplement ℓ (q1 s.leftModulus (placePeriodExponent S) S)
    Γ ⊢[PRAAx] neg (signedRatio ℓ i (entry P r) (entry P w) D ⋏
      signedRatio ℓ j (entry P r) (entry P v) D) := by
  intro P S D
  let N := width t
  let W := (atNear s n t).geometry.scale
  let H := side (pw two S) N W
  let d := placePeriodExponent S
  let q := s.leftModulus
  have base : Γ ⊢[PRAAx] le (cutoffFloor s t) n := le_trans (le_add_right _ _) large
  have scale := field_fit s n t base
  have ready := selected_place_count N W q S scale.andE₂.andE₁ scale.andE₁
    scale.andE₂.andE₂.andE₁ scale.andE₂.andE₂.andE₂ (radix_room s n t large)
  have read := place_list_length (Γ := Γ) N H q d S
  exact prime_sparse ℓ (sparsityCutoff n) i j N H q d S r w v ellPrime ellBound
    (Common.pos_of_one_le hq) fourDiv ready.andE₁ hi hij hj ready.andE₂.andE₁
    (order_size_guard s n t base)
    (lt_congr (.eqRefl _) read hr) (lt_congr (.eqRefl _) read hw) (lt_congr (.eqRefl _) read hv)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderCofinalPlaceSparsity
