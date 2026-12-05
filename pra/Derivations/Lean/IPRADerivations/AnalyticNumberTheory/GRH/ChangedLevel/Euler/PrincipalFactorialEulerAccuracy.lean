import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Euler.PrincipalFactorialEulerProduct

/-! At any requested dyadic accuracy, refine the factorial cutoff before
the comparison cutoff. This controls the product of the original principal
Dirichlet head and the actual finite Euler correction at all ordinates. -/

set_option autoImplicit false
namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalFactorialEulerAccuracy

open_ipra
open LeanProofs.IPRA.Analysis
open Products (fact)
open GaussianRationalHorner (qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalReciprocal (qone)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianExponentialReference (unit_monotone)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_symmetric distance_triangle_same)
open GaussianRootSchedule (binaryLength binary_length_correct)
open GaussianDyadicRowTail (cutoff)
open PrincipalPrimeFactorTable (clocks)
open FactorialLevelEulerProduct (modulus modulus_positive)
open PrincipalTaylorCommonRowError (rawHead)
open PrincipalPrimeProduct (cost mask_product)
open PrincipalFactorialEulerProduct (correction_eq unit_prefix target)
open RawCharacterDyadicRate (gap)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def shortStage (r R : PTm n) := r+binaryLength (num 8*R)
def minimum (r R : PTm n) := cutoff R (shortStage r R)
def stage (r M R : PTm n) := shortStage r R+(r+binaryLength (cost (fact M) R))
def length (r M R : PTm n) := cutoff R (stage r M R)
def phase (r M R : PTm n) := stage r M R+binaryLength (length r M R*num 316)+num 7

private theorem error_paid (C r t : PTm n) (h : Γ ⊢[PRAAx] le (r+binaryLength C) t) :
    Γ ⊢[PRAAx] le (C*unit r) (one*unit t) := by
  have pay : Γ ⊢[PRAAx] le (unit r*C) (unit (r+binaryLength C)) :=
    le_congr (.eqRefl _) (pw_add two r (binaryLength C)).eqSymm (mul_le_mul_left (unit r) (binary_length_correct C).andE₁)
  exact le_congr (mul_comm _ _) (one_mul _).eqSymm (le_trans pay (unit_monotone h))

/-- The comparison length can be extended to satisfy an independently
specified terminal Taylor cutoff. The later phase and root floors then
use that actual length. -/
theorem product_near_at (r q M L K p a b tp tn den R : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hb : Γ ⊢[PRAAx] le one b) (hn : Γ ⊢[PRAAx] le one den)
    (hr : Γ ⊢[PRAAx] le one R) (hg : Γ ⊢[PRAAx] gap R a b)
    (hM : Γ ⊢[PRAAx] le (minimum r R) M) (hlong : Γ ⊢[PRAAx] le (length r M R) L)
    (hp : Γ ⊢[PRAAx] le (stage r M R+binaryLength (L*num 316)+num 7) p)
    (hK : Γ ⊢[PRAAx] le (clocks (modulus q M) L p a b tp tn den) K) :
    Γ ⊢[PRAAx] distanceBounded
      (qmul (rawHead L q K p a b tp tn den) (target q M K p a b tp tn den)) qone two (unit r) := by
  let Q := modulus q M
  let t := stage r M R
  let u := shortStage r R
  let v := rawHead L q K p a b tp tn den
  let y := rawHead L Q K p a b tp tn den
  let z := target q M K p a b tp tn den
  have hp₇ : Γ ⊢[PRAAx] le (num 7) p := le_trans (le_add_left _ _) hp
  have hu : Γ ⊢[PRAAx] le u t := le_add_right _ _
  have hl : Γ ⊢[PRAAx] le (cutoff R u) L := le_trans (unit_monotone (mul_le_mul_right R hu)) hlong
  have hQ := modulus_positive q M hq
  have raw := PrincipalPrimeFactor.head_tail Q L M K p a b tp tn den R u hQ hp₇ hb hn hr hg hl hM
  have tail := distance_congr (.eqRefl _) (unit_prefix q M K p a b tp tn den hq (le_trans (unit_positive _) hM))
    (.eqRefl _) (.eqRefl _) raw
  have e₀ : Γ ⊢[PRAAx] distanceBounded y qone one (unit r) := distance_radius_mono _ _ _ _ _ _ (unit_positive u)
    (unit_positive r) (error_paid (num 8*R) r u (le_refl _)) tail
  have hm := Common.one_le_of_pos (Primes.fact_pos (Γ := Γ) M)
  have folded := mask_product q (fact M) L K p a b tp tn den R t hq hm hp₇ hb hn hr hg hlong hK
    (le_trans (le_add_right _ _) hp)
  have fold := distance_congr (.eqRefl _) (qmul_congr (.eqRefl v) (correction_eq q (fact M) K p a b tp tn den hq hm))
    (.eqRefl _) (.eqRefl _) folded
  have e₁ : Γ ⊢[PRAAx] distanceBounded y (qmul v z) one (unit r) := distance_radius_mono _ _ _ _ _ _ (unit_positive t)
    (unit_positive r) (error_paid (cost (fact M) R) r t (le_add_left _ _)) fold
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (distance_triangle_same _ y _ _ _ _ (unit_positive r) (distance_symmetric _ _ _ _ (unit_positive r) e₁) e₀)

/-- Once M pays the requested precision at radius R, the caller may
use any larger phase and weight clock for both the head and correction. -/
theorem product_near (r q M K p a b tp tn den R : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hb : Γ ⊢[PRAAx] le one b) (hn : Γ ⊢[PRAAx] le one den)
    (hr : Γ ⊢[PRAAx] le one R) (hg : Γ ⊢[PRAAx] gap R a b)
    (hM : Γ ⊢[PRAAx] le (minimum r R) M) (hp : Γ ⊢[PRAAx] le (phase r M R) p)
    (hK : Γ ⊢[PRAAx] le (clocks (modulus q M) (length r M R) p a b tp tn den) K) :
    Γ ⊢[PRAAx] distanceBounded
      (qmul (rawHead (length r M R) q K p a b tp tn den) (target q M K p a b tp tn den)) qone two (unit r) := by
  exact product_near_at r q M (length r M R) K p a b tp tn den R hq hb hn hr hg hM (le_refl _) hp hK

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalFactorialEulerAccuracy
