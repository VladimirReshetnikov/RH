import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaCandidateReadback
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaFamilyReindex
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistChoiceSelection
import IPRADerivations.Analysis.Exponential.Names.Identities.GaussianExponentialRealPart
import IPRADerivations.Analysis.RationalArithmetic.Norms.GaussianBounds.GaussianFiniteSumSquaredNorm

/-! The marked prime theta moment is a scalar rational sub-sum of the
whole reflected moment, with the original integer cutoff. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaMarkedMoment

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.ZeroTest
  (selectAt subst_selectAt selectAt_of_eq_zero selectAt_of_eq_succ)
open LeanProofs.IPRA.Foundations.BooleanBits (Bit band_bit bnot_bit left_of_band)
open GaussianExponentialRealPart (conjugate_product)
open GaussianRationalConjugation (point subst_point)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalMetric (qnormSq subst_qnormSq)
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open GaussianRationalFiniteSum renaming sum → gsum, subst_sum → subst_gsum
open GaussianFiniteSumSquaredNorm (squared_norm_nonnegative)
open RationalArgmin (rationalLE rationalLE_congr reflexive)
open RationalGaussianEmbedding (embed subst_embed)
open RationalGaussianRealPart (embedBody embed_sum)
open TwistChoiceSelection (candidateBit candidate_guards markedBody marked_body_at parameters)
open TwistThetaCandidateReadback (primeThetaBody theta_sum_at_candidate)
open TwistThetaFamilyReindex (familyData subst_familyData moment)
open TwistThetaPairExpansion (thetaBody rowData subst_rowData)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def reflectedTerm (f : PTm 2) (N X i x : PTm n) : PTm n :=
  gsum (thetaBody f) N (rowData X i x)

private def reflectedBody (f : PTm 2) : PTm 2 :=
  let d := var 1
  reflectedTerm f (fstT d) (fstT (sndT d)) (var 0) (sndT (sndT d))

private def normBody (f : PTm 2) : PTm 2 := qnormSq (reflectedBody f)

/-- The scalar squared-norm sum of the complete reflected family. -/
def normMoment (f : PTm 2) (N X x : PTm n) : PTm n :=
  RationalFiniteSum.sum (normBody f) X (familyData N X x)

/-- The scalar sum embeds into the exact Gaussian family moment. -/
theorem norm_moment_embed (f : PTm 2) (N X x : PTm n) :
    Γ ⊢[PRAAx] embed (normMoment f N X x) ≐ moment f N X x := by
  refine (embed_sum (normBody f) X (familyData N X x)).eqTrans ?_
  change Γ ⊢[PRAAx]
    gsum (embedBody (normBody f)) X (familyData N X x) ≐
      gsum (qmul (reflectedBody f) (point (reflectedBody f))) X (familyData N X x)
  ipra_qsum_congr using [subst_familyData]
  simp only [embedBody, normBody, inst2, subst_embed, subst_qmul, subst_point, subst_qnormSq]
  exact (conjugate_product _).eqSymm

theorem norm_moment_real (f : PTm 2) (N X x : PTm n) :
    Γ ⊢[PRAAx] normMoment f N X x ≐ fstT (moment f N X x) := by
  have formed := RationalFiniteSum.sum_well_formed (Γ := Γ) (normBody f) X (familyData N X x)
  have read : Γ ⊢[PRAAx] fstT (embed (normMoment f N X x)) ≐ normMoment f N X x :=
    (fst_pair _ _).eqTrans (RationalNormalForm.normalize_fixed_point _ formed)
  exact read.eqSymm.eqTrans (congrFst (norm_moment_embed f N X x))

private theorem candidate_cases (d y : PTm n) : Γ ⊢[PRAAx] Bit (candidateBit d y) := by
  unfold candidateBit
  exact band_bit (Common.eqb_zero_or_one _ _) (band_bit (Common.eqb_zero_or_one _ _)
    (band_bit (Common.eqb_zero_or_one _ _) (Common.eqb_zero_or_one _ _)))

private theorem marked_cases (detector : PTm 2) (d y : PTm n) :
    Γ ⊢[PRAAx] Bit (inst2 (markedBody detector) d y) := by
  rw [marked_body_at]
  exact band_bit (candidate_cases d y) (bnot_bit (Common.eqb_zero_or_one _ _))

private theorem marked_prime_guards (detector : PTm 2) (d q a y : PTm n)
    (picked : Γ ⊢[PRAAx] inst2 (markedBody detector) d (parameters q a y) ≐ one) :
    Γ ⊢[PRAAx] Primes.prime d ⋏ (rem d (num 8) ≐ num 7) := by
  rw [marked_body_at] at picked
  have accepted := left_of_band (candidate_cases d (parameters q a y)) picked
  have guards := candidate_guards d q a y accepted
  exact .andI guards.andE₁ guards.andE₂.andE₂.andE₁

def markedNormTerm (f detector : PTm 2) (N i x y : PTm n) : PTm n :=
  selectAt (inst2 (markedBody detector) (succ i) y) (natCode zero)
    (qnormSq (gsum (primeThetaBody f) N (pairT (succ i) x)))

ipra_subst markedNormTerm [subst_selectAt, subst_natCode, subst_qnormSq, subst_gsum, subst_inst2]

def markedData (N x y : PTm n) : PTm n := pairT N (pairT x y)
ipra_subst markedData

def markedNormBody (f detector : PTm 2) : PTm 2 :=
  let v := var 1
  markedNormTerm f detector (fstT v) (var 0) (fstT (sndT v)) (sndT (sndT v))

/-- The original detector's marked squared norms at positive candidates
`q = 1, …, X`, with the original prime character used at each one. -/
def markedMoment (f detector : PTm 2) (N X x y : PTm n) : PTm n :=
  RationalFiniteSum.sum (markedNormBody f detector) X (markedData N x y)

theorem marked_at (f detector : PTm 2) (N i x y : PTm n) :
    Γ ⊢[PRAAx] inst2 (markedNormBody f detector) i (markedData N x y) ≐ markedNormTerm f detector N i x y := by
  simp only [markedNormBody, inst2, subst_markedNormTerm, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, markedData]
  ipra_rw [fst_pair, snd_pair, fst_pair, snd_pair]

private theorem norm_at (f : PTm 2) (N X i x : PTm n) :
    Γ ⊢[PRAAx] inst2 (normBody f) i (familyData N X x) ≐ qnormSq (reflectedTerm f N X i x) := by
  simp only [normBody, reflectedBody, reflectedTerm, inst2, subst_qnormSq, subst_gsum,
    subst_rowData, subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, familyData]
  ipra_rw [fst_pair, snd_pair, fst_pair, snd_pair]

private theorem marked_term_le (f detector : PTm 2) (N X i x q a y : PTm n)
    (hi : Γ ⊢[PRAAx] lt i X) :
    Γ ⊢[PRAAx] rationalLE (markedNormTerm f detector N i x (parameters q a y))
      (qnormSq (reflectedTerm f N X i x)) := by
  let b := qnormSq (gsum (primeThetaBody f) N (pairT (succ i) x))
  unfold markedNormTerm
  change Γ ⊢[PRAAx] rationalLE (selectAt (inst2 (markedBody detector) (succ i) (parameters q a y))
    (natCode zero) b) (qnormSq (reflectedTerm f N X i x))
  ipra_cases (marked_cases detector (succ i) (parameters q a y)) as [unmarked, marked] with [hi]
  · exact rationalLE_congr (selectAt_of_eq_zero _ _ unmarked).eqSymm (.eqRefl _)
      (squared_norm_nonnegative (reflectedTerm f N X i x))
  · ipra_obtain ⟨prime, residue⟩ := marked_prime_guards detector (succ i) q a y marked
    have reflected := theta_sum_at_candidate f N X i x hi prime residue
    refine rationalLE_congr (selectAt_of_eq_succ _ _ marked).eqSymm ?_ (reflexive b)
    ipra_congr (qnormSq (var 0) : PTm 1) with [reflected.eqSymm] using [subst_qnormSq, reflectedTerm, b]

/-- Marking can only decrease the exact finite squared-norm moment. -/
theorem marked_moment_le (f detector : PTm 2) (N X x q a y : PTm n) :
    Γ ⊢[PRAAx] rationalLE (markedMoment f detector N X x (parameters q a y)) (fstT (moment f N X x)) := by
  refine rationalLE_congr (.eqRefl _) (norm_moment_real f N X x) ?_
  unfold markedMoment normMoment
  ipra_qsum_congr [hi] using [subst_markedData, subst_familyData, subst_pairT]
  let n' := Syn.shift N
  let X' := Syn.shift X
  let x' := Syn.shift x
  let q' := Syn.shift q
  let a' := Syn.shift a
  let y' := Syn.shift y
  let i : PTm (n+1) := var 0
  exact rationalLE_congr (marked_at f detector n' i x' (parameters q' a' y')).eqSymm
    (norm_at f n' X' i x').eqSymm (marked_term_le f detector n' X' i x' q' a' y' hi)

#print axioms norm_moment_embed
#print axioms marked_moment_le

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaMarkedMoment
