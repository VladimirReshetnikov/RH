import IPRADerivations.Core.LogicTactics
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaGaussStabilizer
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderLegendreValidity
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Tables.RetainedCharacterColumn
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.CrtResidueDecode
import IPRADerivations.Analysis.Trigonometry.Cyclic.ExponentialRoots.GaussianRationalDyadicOrbit

/-! When a frequency vanishes on the quadratic prime factor, the
native Gauss coefficient cancels using an explicit CRT unit. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaGaussQuadraticFrequency

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.CrtBijection (crt_reduced_inv rem_small)
open LeanProofs.IPRA.AnalyticNumberTheory.PowerResidue (gcd_one_left)
open LeanProofs.IPRA.AnalyticNumberTheory.Multiplicative (gcd_rem rem_lt')
open LeanProofs.IPRA.DiophantineNumberTheory.ModularCertificate (rem_mul_congr2)
open LeanProofs.IPRA.Foundations.ChineseRemainder (crt_unique_at)
open LeanProofs.IPRA.DiophantineNumberTheory.GcdNormalize (congrGcd)
open CharacterCyclicRootMultiplication (cyclicProductBudget)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open CrtResidueDecode (decode decode_coordinates)
open GaussianCoefficientNameBounds (unit)
open GaussianRationalDyadicOrbit (negative_one_chord)
open GaussianRationalLowerBounds (lower lower_congr)
open GaussianRationalMatrixFiniteSums (minusOne)
open GaussianRationalMetric (qsub bounded)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalSyntheticDivision (qone qsub_congr qmul_congr)
open GaussianReciprocalHorner (qmul_one_right)
open GeneratedExponentTables (count)
open JacobiCharacter (prime_parts congr_argument)
open PrimeRemainderLegendreValidity (negativeResidue negative_residue_parts)
open RetainedCharacterColumn (sample_at_identity_residue)
open TwistThetaCandidateReadback (primeCharacter)
open TwistThetaGaussFrequency (frequencySum)
open TwistThetaGaussStabilizer (stabilized_frequency_bound)
open TwistThetaPairExpansion (signedPoint)
open TwistThetaResidueClasses (nativeTwist)

variable {n : ℕ} {Γ : List (Fm PTm n)}

export GaussianSignedPoint (signed_negative_one)

/-- A unit that fixes a frequency on each coprime factor fixes it on
the full twist modulus. -/
theorem fixes_frequency_product (q d k u : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hd : Γ ⊢[PRAAx] d ≐ succ (pred d))
    (hcop : Γ ⊢[PRAAx] gcd q d ≐ one)
    (left : Γ ⊢[PRAAx] rem (k*u) q ≐ rem k q) (right : Γ ⊢[PRAAx] rem (k*u) d ≐ rem k d) :
    Γ ⊢[PRAAx] rem (k*u) (q*d) ≐ rem k (q*d) := by
  have both := crt_unique_at hq hd left right
  have mod : Γ ⊢[PRAAx] q*quo d (gcd q d) ≐ q*d :=
    congrMul (.eqRefl q) ((congrAp2 quoF (.eqRefl d) hcop).eqTrans
      (Division.quo_eq_mul (.eqRefl one) (one_mul d).eqSymm))
  exact (congrAp2 remF (.eqRefl (k*u)) mod.eqSymm).eqTrans (both.eqTrans (congrAp2 remF (.eqRefl k) mod))

private theorem fixes_frequency (q d k u : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hd : Γ ⊢[PRAAx] d ≐ succ (pred d))
    (hcop : Γ ⊢[PRAAx] gcd q d ≐ one) (hu : Γ ⊢[PRAAx] rem u q ≐ rem one q)
    (hk : Γ ⊢[PRAAx] rem k d ≐ zero) : Γ ⊢[PRAAx] rem (k*u) (q*d) ≐ rem k (q*d) := by
  have left := (rem_mul_congr2 hq (.eqRefl (rem k q)) hu).eqTrans
    (congrAp2 remF (Common.mul_one_right k) (.eqRefl q))
  have right := (rem_mul_congr2 hd (hk.eqTrans (rem_zero d).eqSymm) (.eqRefl (rem u d))).eqTrans
    ((congrAp2 remF (zero_mul u) (.eqRefl d)).eqTrans ((rem_zero d).eqTrans hk.eqSymm))
  exact fixes_frequency_product q d k u hq hd hcop left right

/-- Every frequency divisible by the odd quadratic prime is small in
the native finite transform, with no conductor witness needed on `q`. -/
theorem prime_multiple_frequency_bound (q o d c p k s : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hd : Γ ⊢[PRAAx] Primes.prime d) (hodd : Γ ⊢[PRAAx] par d ≐ one)
    (hcop : Γ ⊢[PRAAx] gcd q d ≐ one) (hk : Γ ⊢[PRAAx] rem k d ≐ zero)
    (hc : Γ ⊢[PRAAx] le (phasePrecisionFloor s) c) :
    Γ ⊢[PRAAx] bounded (frequencySum q o d c p k) (q*d*(pw (num 3) (num 8)*cyclicProductBudget)) (unit s) := by
  let r := negativeResidue d
  let u := decode q d (rem one q) r
  have dpos := Common.pos_of_two_le hd.andE₁
  ipra_rcases negative_residue_parts d hd hodd as ⟨hr, hunit, plus, minus⟩
  have read := decode_coordinates q d (rem one q) r hq hd.andE₁ hcop (rem_lt' hq one) hr
  have uq := read.andE₂.andE₁
  have ud := read.andE₂.andE₂
  have cq := (congrGcd uq (.eqRefl q)).eqTrans ((gcd_rem hq one).eqTrans (gcd_one_left q))
  have cd := (congrGcd ud (.eqRefl d)).eqTrans hunit
  have hU := crt_reduced_inv hq dpos cq cd
  have mask := congr_argument dpos (ud.eqTrans (rem_small dpos hr).eqSymm)
  have bits := prime_parts d r hd
  have sign : Γ ⊢[PRAAx] primeCharacter d u ≐ signedPoint zero one :=
    GaussianSignedPoint.signed_congr_parts (mask.andE₁.eqTrans (bits.andE₁.eqTrans plus))
      (mask.andE₂.eqTrans (bits.andE₂.eqTrans minus))
  have coeff : Γ ⊢[PRAAx] nativeTwist q o d c u ≐ minusOne :=
    (qmul_congr sign (sample_at_identity_residue q o c u hq ho uq)).eqTrans
      ((qmul_one_right _ (RationalGaussianEmbedding.embed_canonical _)).eqTrans signed_negative_one)
  have apart : Γ ⊢[PRAAx] lower (qsub (nativeTwist q o d c u) qone) one one :=
    lower_congr (qsub_congr coeff (.eqRefl _)).eqSymm (.eqRefl _) (.eqRefl _) negative_one_chord
  exact bound_congr (.eqRefl _) (Common.mul_one_right _) (.eqRefl _)
    (stabilized_frequency_bound q o d c p k u s one hq ho hd hodd hU (fixes_frequency q d k u hq dpos hcop uq hk)
      hc (le_refl one) apart)

#print axioms prime_multiple_frequency_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaGaussQuadraticFrequency
