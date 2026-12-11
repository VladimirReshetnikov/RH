import IPRADerivations.Core.LogicTactics
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaGaussStabilizer
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderLegendreValidity
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Tables.RetainedCharacterColumn
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Arithmetic.CrtResidueDecode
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
open LeanProofs.IPRA.AnalyticNumberTheory.SievePairSum (subst_gcd')
open CharacterCyclicRootMultiplication (cyclicProductBudget)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open CrtResidueDecode (decode decode_coordinates)
open GaussianCoefficientNameBounds (unit)
open GaussianRationalDyadicOrbit (negative_one_chord)
open GaussianRationalHorner (qmul canonical_unique represents_congr ofGaussian_represents)
open GaussianRationalLowerBounds (lower lower_congr)
open GaussianRationalMatrixFiniteSums (minusOne)
open GaussianRationalMetric (qsub bounded qnegative_canonical qnegative_represents)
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
open TwistThetaPairExpansion (signedPoint subst_signedPoint)
open TwistThetaResidueClasses (nativeTwist)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem signed_negative_one : Γ ⊢[PRAAx] (signedPoint zero one : PTm n) ≐ minusOne := by
  let t : ZT n := ⟨zero, one⟩
  let g := RationalGaussianEmbedding.native t
  let u : PTm n := ComplexLogarithmRemainder.oneCode
  let v := ComplexLogarithmRemainder.neg u
  have original := RationalGaussianEmbedding.embed_from_representation (Γ := Γ) _ t one
    (RationalIntegerNormalization.normalize_preserves_value t one (le_refl one))
  have negative := qnegative_represents (Γ := Γ) qone u one (ofGaussian_represents u one (le_refl one))
  have coords : Γ ⊢[PRAAx] GaussianRootAlgebra.equal g v := by
    apply GaussianRootAlgebra.equal_of_values
    · change ZT.toZ Γ (ComplexLogarithmRemainder.re (ComplexLogarithmRemainder.code t (ZT.ofNat zero))) =
        ZT.toZ Γ (ComplexLogarithmRemainder.re (ComplexLogarithmRemainder.neg u))
      rw [ComplexLogarithmRemainder.eval_re_code, GaussianRootAlgebra.re_neg]
      have one_real : ZT.toZ Γ (ComplexLogarithmRemainder.re u) = 1 := GaussianRootAlgebra.re_one
      rw [one_real]
      simp only [t, ZT.toZ, Q.mk_zero, map_zero, Q.mk_one, map_one, zero_sub]
    · change ZT.toZ Γ (ComplexLogarithmRemainder.im (ComplexLogarithmRemainder.code t (ZT.ofNat zero))) =
        ZT.toZ Γ (ComplexLogarithmRemainder.im (ComplexLogarithmRemainder.neg u))
      rw [ComplexLogarithmRemainder.eval_im_code, GaussianRootAlgebra.im_neg]
      simp only [u, GaussianRootAlgebra.im_one, ZT.toZ_ofNat, Q.mk_zero, map_zero, neg_zero]
  exact canonical_unique _ _ _ one (RationalGaussianEmbedding.embed_canonical _) (qnegative_canonical qone)
    (le_refl one) (represents_congr (.eqRefl _) coords (.eqRefl _) original) negative

private theorem gcd_congr (u v m : PTm n) (h : Γ ⊢[PRAAx] u ≐ v) :
    Γ ⊢[PRAAx] gcd u m ≐ gcd v m := by
  simpa only [inst2, subst_gcd', Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one] using
    congrInst2 (gcd (var 0) (var 1) : PTm 2) h (.eqRefl m)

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
  have cq := (gcd_congr (rem u q) (rem one q) q uq).eqTrans ((gcd_rem hq one).eqTrans (gcd_one_left q))
  have cd := (gcd_congr (rem u d) r d ud).eqTrans hunit
  have hU := crt_reduced_inv hq dpos cq cd
  have mask := congr_argument dpos (ud.eqTrans (rem_small dpos hr).eqSymm)
  have bits := prime_parts d r hd
  have sign : Γ ⊢[PRAAx] primeCharacter d u ≐ signedPoint zero one := by
    unfold primeCharacter
    ipra_congr (signedPoint (var 0) (var 1) : PTm 2) with
      [mask.andE₁.eqTrans (bits.andE₁.eqTrans plus), mask.andE₂.eqTrans (bits.andE₂.eqTrans minus)]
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
