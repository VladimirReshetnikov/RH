import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaResidueClasses
import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Characters.RetainedPrimitivePacket
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderLegendreSampleReadback
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.GaussianScalarDifferenceEmbedding

/-! The literal coefficients of the tested twisted table and the primitive
coefficients of the original theta detector share the same quadratic sign.
The unit mask accounts for the primes removed at the imprimitive level. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaTableCoefficientReadback

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_one sel_zero)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianEuclideanDistanceName (fraction fraction_represents)
open GaussianRationalHorner (canonical_unique ofGaussian_canonical ofGaussian_represents qmul qzero)
open GaussianRationalMetric (distanceBounded qsub)
open GaussianRationalSyntheticDivision (qmul_congr qsub_congr)
open GaussianCoefficientNameBounds (unit_positive)
open GaussianRationalDistanceOrder
  (distance_congr distance_radius_mono_same distance_symmetric distance_triangle_same)
open GaussianRationalPowerAlgebra (qmul_commutative)
open RationalGaussianEmbedding (embed embed_canonical embed_from_representation native embed_congr)
open RationalArithmetic (add negative)
open RationalRepresentations (represents_add represents_negative)
open RationalIntegerNormalization (normalize normalize_preserves_value)
open StandardGaussianFiniteFolds (naturalPoint)
open JacobiCharacter (prime_parts)
open CharacterCyclicRootMultiplication (cyclicProductBudget)
open ChangedLevelCharacterSamples (sample)
open GeneratedExponentTables (count)
open RetainedCharacterColumnReindex (augmented_sample_retained augmented_sample_principal)
open RetainedPrimitivePacket (conductor primitiveOrdinal induces selected_induces selected_sample)
open PrimeRemainderLegendreSampleReadback (signedQuadraticValue twistPhaseClock twist_sample_signed)
open PrimeRemainderTwistOrdinal (table)
open TwistThetaCandidateReadback (primeCharacter)
open TwistThetaPairExpansion (signedPoint subst_signedPoint)
open TwistThetaResidueClasses (nativeTwist)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk Γ t)

private theorem natural_as_fraction (a : PTm n) : Γ ⊢[PRAAx] naturalPoint a ≐ embed (fraction a one) :=
  canonical_unique _ _ (native (ZT.ofNat a)) one (ofGaussian_canonical _ _ (le_refl one))
    (embed_canonical _) (le_refl one) (ofGaussian_represents _ _ (le_refl one))
    (embed_from_representation _ _ _ (fraction_represents _ _ (le_refl one)))

private theorem signed_as_difference (a b : PTm n) :
    Γ ⊢[PRAAx] signedPoint a b ≐ qsub (naturalPoint a) (naturalPoint b) := by
  let A := fraction a one
  let B := fraction b one
  let z : ZT n := ⟨a,b⟩
  have rep := represents_add (Γ := Γ) A (negative B) _ _ one one (fraction_represents a one (le_refl one))
    (represents_negative B _ _ (fraction_represents b one (le_refl one)))
  have code : Γ ⊢[PRAAx] add A (negative B) ≐ normalize z one := by
    refine RationalFiniteSum.canonical_equal _ _ _ _ _ _ (RationalArithmetic.add_guard _ _)
      (RationalNormalForm.normalize_well_formed _ _ (le_refl one)) rep
      (normalize_preserves_value z one (le_refl one)) (RationalAlgebra.positive_product (le_refl one) (le_refl one))
      (le_refl one) ?_
    apply ZT.derive
    simp only [ZT.toZ_mul, ZT.toZ_add, ZT.toZ_neg, ZT.toZ_ofNat]
    change (𝔞 a*𝔞 one + -𝔞 b*𝔞 one)*𝔞 one = (𝔞 a-𝔞 b)*𝔞(one*one)
    ipra_simps; ring
  exact (embed_congr code).eqSymm.eqTrans ((GaussianScalarDifferenceEmbedding.embed_difference A B).eqTrans
    (qsub_congr (natural_as_fraction a).eqSymm (natural_as_fraction b).eqSymm))

/-- The detector's exact Jacobi coefficient at a prime is the signed
quadratic value used by the native table readback. -/
theorem quadratic_coefficient_eq (d t : PTm n) (hd : Γ ⊢[PRAAx] Primes.prime d) :
    Γ ⊢[PRAAx] primeCharacter d t ≐ signedQuadraticValue d t := by
  ipra_rcases (prime_parts d t hd) as ⟨plus, minus⟩
  have read : Γ ⊢[PRAAx] primeCharacter d t ≐ signedPoint (inst2 quadP t d) (inst2 quadM t d) := by
    unfold primeCharacter
    ipra_congr (signedPoint (var 0) (var 1) : PTm 2) with [plus, minus] using [subst_signedPoint]
  exact read.eqTrans (signed_as_difference _ _)

/-- The native rectangular detector coefficient is read from the exact
selected inducing packet, with the target modulus's unit mask. -/
theorem retained_table_coefficient (q d o p t s : PTm n)
    (ht : Γ ⊢[PRAAx] le one t) (hq : Γ ⊢[PRAAx] le one q) (hd : Γ ⊢[PRAAx] Primes.prime d)
    (odd : Γ ⊢[PRAAx] par d ≐ one) (coprime : Γ ⊢[PRAAx] gcd q d ≐ one)
    (ho : Γ ⊢[PRAAx] lt o (count q)) (hp : Γ ⊢[PRAAx] le (twistPhaseClock d s) p) :
    let a := conductor q o
    let j := primitiveOrdinal q o
    Γ ⊢[PRAAx] distanceBounded
      (sel (eqb (gcd t q) one) (nativeTwist a j d p t) qzero)
      (sample (q*d) (entry (table q d) o) p t) (pw (num 3) (num 8)+cyclicProductBudget) (pw two s) := by
  intro a j
  let bit := eqb (gcd t q) one
  let u := sample a j p t
  let v := primeCharacter d t
  have chars := (augmented_sample_retained q p t o ho).eqTrans (selected_sample q o p t (Common.pos_of_one_le hq) ho)
  have quad := (quadratic_coefficient_eq d t hd).eqSymm
  have actual := twist_sample_signed q d o p t s ht hq hd odd coprime
    (lt_of_lt_of_le ho (LeanProofs.IPRA.le_succ_self _)) hp
  have read : Γ ⊢[PRAAx] qmul (sel bit u qzero) v ≐ sel bit (nativeTwist a j d p t) qzero := by
    ipra_rcases (Common.eqb_zero_or_one (gcd t q) one) as off | on
    · exact ((qmul_congr (sel_zero off) (.eqRefl v)).eqTrans (GaussianRationalSyntheticDivision.qmul_zero_left v)).eqTrans
        (sel_zero off).eqSymm
    · exact ((qmul_congr (sel_one on) (.eqRefl v)).eqTrans (qmul_commutative u v)).eqTrans (sel_one on).eqSymm
  exact distance_congr ((qmul_congr chars quad).eqTrans read) (.eqRefl _) (.eqRefl _) (.eqRefl _) actual

/-- The literal native primitive coefficient is compared directly to the
native twisted table at its own modulus, before a target-modulus mask. -/
theorem native_twist_table_coefficient (q d o p t s : PTm n)
    (ht : Γ ⊢[PRAAx] le one t) (hq : Γ ⊢[PRAAx] le one q) (hd : Γ ⊢[PRAAx] Primes.prime d)
    (odd : Γ ⊢[PRAAx] par d ≐ one) (coprime : Γ ⊢[PRAAx] gcd q d ≐ one)
    (ho : Γ ⊢[PRAAx] lt o (count q)) (hp : Γ ⊢[PRAAx] le (twistPhaseClock d s) p) :
    Γ ⊢[PRAAx] distanceBounded (nativeTwist q o d p t)
      (sample (q*d) (entry (table q d) o) p t) (pw (num 3) (num 8)+cyclicProductBudget) (pw two s) := by
  have read := (qmul_congr (augmented_sample_retained q p t o ho) (quadratic_coefficient_eq d t hd).eqSymm).eqTrans
    (qmul_commutative (sample q o p t) (primeCharacter d t))
  exact distance_congr read (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (twist_sample_signed q d o p t s ht hq hd odd coprime (lt_of_lt_of_le ho (LeanProofs.IPRA.le_succ_self _)) hp)

/-- The test table has the coefficients of the ordinary twist of the
selected inducing packet, restricted to units of the original modulus. -/
theorem retained_twist_mask_readback (q d o p t s : PTm n)
    (ht : Γ ⊢[PRAAx] le one t) (hq : Γ ⊢[PRAAx] le one q) (hd : Γ ⊢[PRAAx] Primes.prime d)
    (odd : Γ ⊢[PRAAx] par d ≐ one) (coprime : Γ ⊢[PRAAx] gcd q d ≐ one)
    (ho : Γ ⊢[PRAAx] lt o (count q)) (hp : Γ ⊢[PRAAx] le (twistPhaseClock d s) p) :
    let a := conductor q o
    let j := primitiveOrdinal q o
    let E := pw (num 3) (num 8)+cyclicProductBudget
    let y := sample (a*d) (entry (table a d) j) p t
    Γ ⊢[PRAAx] distanceBounded (sel (eqb (gcd t q) one) y qzero)
      (sample (q*d) (entry (table q d) o) p t) (E+E) (pw two s) := by
  intro a j E y
  let x := nativeTwist a j d p t
  have packet := selected_induces q o (Common.pos_of_one_le hq) ho
  unfold induces at packet
  ipra_rcases packet as ⟨live, divisor, ordinal, _⟩
  have pos : Γ ⊢[PRAAx] le one a := live
  have primitiveCoprime := LeanProofs.IPRA.DiophantineNumberTheory.Coprime.coprime_dvd_left
    (Common.pos_of_one_le pos) divisor coprime
  have primitive := native_twist_table_coefficient a d j p t s ht pos hd odd primitiveCoprime ordinal hp
  have original := retained_table_coefficient q d o p t s ht hq hd odd coprime ho hp
  have hD := unit_positive (Γ := Γ) s
  ipra_rcases (Common.eqb_zero_or_one (gcd t q) one) as off | on with [primitive, original, hD]
  · have read := (sel_zero (a := x) (d := qzero) off).eqTrans (sel_zero (a := y) (d := qzero) off).eqSymm
    exact distance_radius_mono_same hD (le_add_right E E)
      (distance_congr read (.eqRefl _) (.eqRefl _) (.eqRefl _) original)
  · have original' := distance_congr (sel_one on) (.eqRefl _) (.eqRefl _) (.eqRefl _) original
    have comparison := distance_triangle_same _ _ _ _ _ _ hD (distance_symmetric _ _ _ _ hD primitive) original'
    exact distance_congr (sel_one on).eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _) comparison

/-- The final catalogue column uses the ordinary primitive Dirichlet
coefficient, with the same target-modulus mask as the retained rows. -/
theorem principal_table_coefficient (q d p t s : PTm n)
    (ht : Γ ⊢[PRAAx] le one t) (hq : Γ ⊢[PRAAx] le one q) (hd : Γ ⊢[PRAAx] Primes.prime d)
    (odd : Γ ⊢[PRAAx] par d ≐ one) (coprime : Γ ⊢[PRAAx] gcd q d ≐ one)
    (hp : Γ ⊢[PRAAx] le (twistPhaseClock d s) p) :
    Γ ⊢[PRAAx] distanceBounded
      (qmul (naturalPoint (eqb (gcd t q) one)) (primeCharacter d t))
      (sample (q*d) (entry (table q d) (count q)) p t) (pw (num 3) (num 8)+cyclicProductBudget) (pw two s) :=
  distance_congr (qmul_congr (augmented_sample_principal q p t) (quadratic_coefficient_eq d t hd).eqSymm)
    (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (twist_sample_signed q d (count q) p t s ht hq hd odd coprime (Common.lt_succ_of_le (le_refl _)) hp)

#print axioms quadratic_coefficient_eq
#print axioms retained_table_coefficient
#print axioms retained_twist_mask_readback
#print axioms principal_table_coefficient

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaTableCoefficientReadback
