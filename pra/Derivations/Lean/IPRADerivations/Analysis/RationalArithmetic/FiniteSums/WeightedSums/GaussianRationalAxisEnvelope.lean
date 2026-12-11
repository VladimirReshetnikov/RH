import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.WeightedSums.GaussianRationalAxisMajorant
import IPRADerivations.Analysis.RationalArithmetic.Representations.RationalRepresentedUpper
import IPRADerivations.Core.IntCertificates
import IPRADerivations.Core.OrderTactics
import IPRADerivations.Analysis.Integration.RiemannSums.GaussianRationalRiemannRefinement
import IPRADerivations.Core.BinderTactics

/-!
# Positive majorant for a rounded real sample

A real Gaussian rational observed with lower allowance 1/D is dominated
in magnitude by the same sample shifted by 2/D.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianRationalAxisEnvelope

open_ipra
open GaussianRationalAxisMajorant (dominates)
open GaussianRationalSumMajorant (from_representation)
open GaussianRationalHorner (canonical qadd represents_congr positive_product)
open GaussianRationalSyntheticDivision (qadd_congr)
open GaussianRationalFiniteSum (sum)
open GaussianRationalNaturalScale (natScale natScale_represents)
open GaussianRationalRiemannRefinement (constantBody constant_sum)
open GaussianRationalMetric (bounded bounded_iff)
open RationalGaussianEmbedding (axis axis_roundtrip axis_add embed embed_axis native scalarZero scalar_zero_represents)
open RationalGaussianRealPart (real_add)
open GaussianEuclideanDistanceName (fraction fraction_represents)
open RationalSupMetric (numeratorOf denominatorOf)
open RationalValueBounds (upper)
open PolynomialBisection (slack)
open ComplexLogarithmRemainder (normSq normSq_code)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk Γ t)

def envelope (q D : PTm n) : PTm n := qadd q (embed (fraction two D))
ipra_subst envelope

private theorem lower_crossed (r D : PTm n)
    (h : Γ ⊢[PRAAx] upper scalarZero r one D) :
    Γ ⊢[PRAAx] le (D*(numeratorOf r).neg) (D*(numeratorOf r).pos+denominatorOf r) := by
  let u := numeratorOf r
  let E := denominatorOf r
  let left := RationalRepresentedUpper.left (ZT.ofNat zero) E D
  let right := RationalRepresentedUpper.right u one E one D
  have signed := RationalRepresentedUpper.to_signed scalarZero r _ _ one E one D
    (scalar_zero_represents one) (RationalRepresentations.represents_self r) h
  have read : ZT.toZ Γ left + 𝔞(slack left right) = ZT.toZ Γ right := zle_toZ signed
  have lhs : ZT.toZ Γ left = 0 := by
    simp [left, RationalRepresentedUpper.left, ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_zero, map_zero]
  have rhs : ZT.toZ Γ right = ZT.toZ Γ u*𝔞(D) + 𝔞(E) := by
    simp [right, RationalRepresentedUpper.right, ZT.toZ_add, ZT.toZ_mul, ZT.toZ_ofNat,
      Q.mk_mul]
  rw [lhs, rhs] at read
  refine le_of_eq_add (d := slack left right) (deriveNat ?_)
  change 𝔞(D*u.pos+E) = 𝔞(D*u.neg+slack left right)
  simp only [Q.mk_mul, Q.mk_add, map_mul, map_add]
  unfold ZT.toZ at read
  linear_combination -read

theorem dominates_sample (q D : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (hc : Γ ⊢[PRAAx] canonical q) (ha : Γ ⊢[PRAAx] axis q)
    (h : Γ ⊢[PRAAx] upper scalarZero (fstT q) one D) :
    Γ ⊢[PRAAx] dominates q (envelope q D) := by
  let r := fstT q
  let u := numeratorOf r
  let E := denominatorOf r
  let a := D*u.pos
  let b := D*u.neg
  let R := monus (a+two*E) b
  have hE := RationalArgmin.denominator_positive (Γ := Γ) r
  have hED := positive_product E D hE hD
  have lower : Γ ⊢[PRAAx] le b (a+E) := lower_crossed r D h
  have total : Γ ⊢[PRAAx] le b (a+two*E) := by
    ipra_le! with [lower] using [a, b]
  have paid : Γ ⊢[PRAAx] a+two*E ≐ b+R := eq_add_of_le total
  have need : Γ ⊢[PRAAx] le E R := by
    ipra_le! with [lower, paid] using [a, b, R]
  have diff : Γ ⊢[PRAAx] le (Probability.Variance.ad a b) R := by
    apply Probability.MedianWeighted.ad_le_of
    · ipra_le! with [paid] using [a, b, R]
    · ipra_le! with [lower, need] using [a, b]
  have absBound : Γ ⊢[PRAAx] le (D*Foundations.GapDecision.zabs u) R :=
    le_congr (Probability.MedianWeighted.ad_mul D u.pos u.neg) (.eqRefl R) diff
  have scalar := RationalRepresentations.represents_self (Γ := Γ) r
  have qRead := (GaussianTranslatedNonconstant.recode_eq q hc).eqSymm.eqTrans (axis_roundtrip q ha)
  have qr := represents_congr qRead.eqSymm (GaussianRootAlgebra.equal_refl _) (.eqRefl E)
    (RationalGaussianEmbedding.embed_from_representation r u E scalar)
  have bound : Γ ⊢[PRAAx] bounded q R (E*D) := by
    refine (bounded_iff _ _ _ _ _ hE hED qr).iffMpr ?_
    have n : Γ ⊢[PRAAx] normSq (native u) ≐ Foundations.GapDecision.zabs u*Foundations.GapDecision.zabs u := by
      apply deriveNat
      rw [native, normSq_code, Foundations.GapDecision.zabs_sq, ZT.toZ_ofNat, Q.mk_zero, map_zero]
      ring
    have hmul := Common.mul_le_mul absBound absBound
    have normRead : Γ ⊢[PRAAx]
        ((E*D)*(E*D))*normSq (native u) ≐ (E*E)*((D*Foundations.GapDecision.zabs u)*(D*Foundations.GapDecision.zabs u)) :=
      (congrMul (.eqRefl _) n).eqTrans (by ipra_ring)
    exact le_congr normRead.eqSymm (by ipra_ring) (Common.mul_le_mul (le_refl (E*E)) hmul)
  let f := fraction two D
  have code := (fst_pair (Γ := Γ) (RationalArithmetic.recode f) scalarZero)
  have reprFraction := RationalGaussianEmbedding.scalar_recode_represents f _ _
    (fraction_represents two D hD)
  have right := GaussianRationalHorner.scalar_congr code.eqSymm (.eqRefl _) (.eqRefl _) reprFraction
  have sumRepr := RationalRepresentations.represents_add r (fstT (embed f)) u (ZT.ofNat two) E D scalar right
  have natural : Γ ⊢[PRAAx] RationalArithmetic.represents (fstT (envelope q D)) (ZT.ofNat R) (E*D) := by
    apply GaussianRationalHorner.scalar_congr (real_add q (embed f)).eqSymm ?_ (.eqRefl _) sumRepr
    apply ZT.derive
    have eqn := natEq paid
    simp only [ZT.toZ_add, ZT.toZ_mul, ZT.toZ_ofNat]
    unfold ZT.toZ
    dsimp only [a, b] at eqn
    simp only [Q.mk_add, Q.mk_mul, map_add, map_mul] at eqn
    linear_combination eqn
  exact .andI (axis_add q _ ha (embed_axis f))
    (from_representation _ _ R (E*D) hED
      (GaussianRationalL1.nonnegative_of_representation _ R (E*D) hED natural) natural bound)

private def sampleBody (f : PTm 2) : PTm 2 := inst2 f (var 0) (fstT (var 1))
private def allowance (D : PTm n) : PTm n := embed (fraction two D)
ipra_subst allowance

def envelopeRows (f : PTm 2) : PTm 2 := envelope (sampleBody f) (sndT (var 1))

private theorem sample_entry (f : PTm 2) (i a : PTm n) :
    inst2 (sampleBody f) i a = inst2 f i (fstT a) := by
  simp only [sampleBody, inst2, Syn.subst_subst]
  congr 1
  funext j
  fin_cases j <;> simp

theorem envelope_row_at (f : PTm 2) (i x D : PTm n) :
    Γ ⊢[PRAAx] inst2 (envelopeRows f) i (pairT x D) ≐ envelope (inst2 f i x) D := by
  let a := pairT x D
  change Γ ⊢[PRAAx] Syn.subst ![i,a] (envelope (sampleBody f) (sndT (var 1))) ≐ _
  rw [subst_envelope, subst_sndT]
  change Γ ⊢[PRAAx] envelope (inst2 (sampleBody f) i a) (sndT a) ≐ _
  rw [sample_entry]
  ipra_congr (envelope (var 0) (var 1) : PTm 2)
    with [congrInst2 f (.eqRefl i) (fst_pair x D), snd_pair x D] using [subst_envelope]

private theorem envelope_sum (f : PTm 2) (M x D : PTm n) :
    Γ ⊢[PRAAx] sum (envelopeRows f) M (pairT x D) ≐ qadd (sum f M x) (natScale M (allowance D)) := by
  let repeated : PTm 2 := allowance (sndT (var 1))
  have samples : Γ ⊢[PRAAx] sum (sampleBody f) M (pairT x D) ≐ sum f M x := by
    apply GaussianRationalFiniteSum.sum_congr_bounded
    ipra_enter [_hi]
    rw [sample_entry]
    exact congrInst2 f (.eqRefl (var 0)) (fst_pair (Syn.shift x) (Syn.shift D))
  have offsets : Γ ⊢[PRAAx] sum repeated M (pairT x D) ≐ sum constantBody M (allowance D) := by
    apply GaussianRationalFiniteSum.sum_congr_bounded
    ipra_enter [_hi] using [repeated, subst_allowance]
    let Δ := lt (var 0) (Syn.shift M) :: Γ.map Fm.shift
    have read := congrInst2 (Γ := Δ) (allowance (var 0)) (snd_pair (Syn.shift x) (Syn.shift D)) (.eqRefl (var 0))
    simpa [repeated, constantBody, inst2, subst_allowance, Syn.shift, Δ] using read
  exact (GaussianRationalFiniteSum.sum_add (sampleBody f) repeated M (pairT x D)).eqTrans
    (qadd_congr samples (offsets.eqTrans (constant_sum (allowance D) M)))

private theorem allowance_bound (M D : PTm n) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] bounded (natScale M (allowance D)) (two*M) D := by
  have value := natScale_represents M _ _ D hD
    (RationalGaussianEmbedding.embed_from_representation _ _ D (fraction_represents two D hD))
  apply (bounded_iff _ _ _ _ _ hD hD value).iffMpr
  have read : Γ ⊢[PRAAx] normSq (ComplexLogarithmRemainder.scale M (native (ZT.ofNat two))) ≐
      (two*M)*(two*M) := by
    refine (ComplexLogarithmRemainder.normSq_scale _ _).eqTrans ?_
    apply deriveNat
    simp only [native, Q.mk_mul, map_mul, normSq_code, ZT.toZ_ofNat, Q.mk_zero, map_zero]
    ring
  exact le_congr ((congrMul (.eqRefl _) read).eqTrans (by ipra_ring)).eqSymm (.eqRefl _) (le_refl _)

/-- The envelope adds exactly 2M/D to the original prefix budget. -/
theorem envelope_sum_bound (f : PTm 2) (M x A D : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (bound : Γ ⊢[PRAAx] bounded (sum f M x) A D) :
    Γ ⊢[PRAAx] bounded (sum (envelopeRows f) M (pairT x D)) (A+two*M) D :=
  GaussianRationalReciprocal.bound_congr (envelope_sum f M x D).eqSymm (.eqRefl _) (.eqRefl _)
    (GaussianRationalPowerDifference.bounded_sum_same _ _ _ _ D hD bound (allowance_bound M D hD))

#print axioms dominates_sample
#print axioms envelope_sum_bound

end LeanProofs.IPRA.Analysis.GaussianRationalAxisEnvelope
