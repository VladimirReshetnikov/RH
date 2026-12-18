import IPRADerivations.Algebra.FiniteFields.Words.PrimaryProperLine
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnCompanionCoset
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnPacketCancellation

/-! # Cancellation of the marked packet for a proper cyclic line block -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.Minimal (degreeCode lowerCode)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular (field subst_field)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded hiding size subst_size subst_mul
open LeanProofs.IPRA.Analysis
open GaussianRationalPermutationSum (range_at)
open RationalFiniteSum (sum)
open RationalGaussianEmbedding (scalarZero)
open RationalProjectedEnergy (cosetIndex cosetData)
open RationalSignedPairing (moved)
open RationalPermutationSum (permutes_identity)
open PackedRectangle (size subst_size subst_mul subst_shear properLineBasis subst_properLineBasis)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField (valid)
open LeanProofs.IPRA.Algebra.FiniteFields (primary_proper_line shearValues subst_primaryValue)
open LeanProofs.IPRA.Foundations.SignedSampledColumns (sample)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N k l t D Z T K J g d H i j : PTm n}

theorem properLine_sample_zero (hf : Γ ⊢[PRAAx] field p N) (h : Γ ⊢[PRAAx] valid p d H)
    (hg : Γ ⊢[PRAAx] lt g (Tuple.total p N one))
    (a : Γ ⊢[PRAAx] properLineBasis p N k l t (tupleWord p N g) D Z T K J) :
    Γ ⊢[PRAAx] ZT.eq ((sample (samplesAt leftRadical (var 0)) primary).sum (size p one (monus N one))
      (pairT (sampleData p N (leftData p N one g) zero) (primaryData p N d H))) (ZT.ofNat zero) := by
  refine primary_proper_line h (eq_add_of_le hf.andE₂.andE₁) a ?_
  unfold shearValues
  ipra_enter [_hx] with [hf,hg] using [subst_field,Tuple.subst_total,subst_size,subst_tupleWord,
    subst_primaryData,subst_sampleData,subst_leftData,subst_mul,subst_shear,
    ZT.subst_eq,ZB.subst_val,subst_primaryValue]
  ipra_rw [(shear_read (var 0) hf hg).eqSymm] using [ZT.subst_eq,subst_primaryValue]
  apply ZT.derive
  rw [ZT.toZ_eq (Foundations.SignedSampledColumns.sample_at _ _ _ _ _)]
  exact ZT.toZ_eq (primary_at _ _ _ zero _ _)

theorem properLine_coset_zero (hf : Γ ⊢[PRAAx] field p N)
    (hg : Γ ⊢[PRAAx] lt g (Tuple.total p N one))
    (a : Γ ⊢[PRAAx] properLineBasis p N k l t (tupleWord p N g) D Z T K J) :
    Γ ⊢[PRAAx] sum (moved leftRadical (tuplePacket degreeCode lowerCode)) (size p one (monus N one))
      (pairT (leftData p N one g) (tupleData p N (canonicalData p N))) ≐ scalarZero := by
  have v := (canonical_labels hf.andE₂.andE₂ hf.andE₂.andE₁).andE₁
  refine (tuple_sample_sum _ _ _ _ _ _ _ (permutes_identity _ zero)).eqTrans ?_
  refine sampled_packet_zero hf.andE₂.andE₁ ?_
  ipra_enter [hi] with [hf,hg,a,v] using [subst_field,Tuple.subst_total,subst_size,subst_tupleWord,
    subst_primaryData,subst_sampleData,subst_leftData,subst_properLineBasis,subst_components,
    subst_inst2,subst_data,subst_canonicalData,ZT.subst_eq,ZB.subst_sum]
  exact properLine_sample_zero hf (components_at v hi).andE₁ hg a

theorem canonical_properLine_radical (hf : Γ ⊢[PRAAx] field p N)
    (hi : Γ ⊢[PRAAx] lt i (Tuple.total p N one)) (hj : Γ ⊢[PRAAx] lt j (Tuple.total p N one))
    (a : Γ ⊢[PRAAx] properLineBasis p N k l t (tupleWord p N
      (inst2 (Tuple.permutation false) i (pairT j (Tuple.args p N one)))) D Z T K J) :
    let idx := cosetIndex radicalTupleAt (Tuple.permutation false)
    let x := cosetData i j (radicalData p N one) (Tuple.args p N one)
    Γ ⊢[PRAAx] sum (moved idx (tuplePacket degreeCode lowerCode)) (pw (pw p one) (monus N one))
      (pairT x (tupleData p N (canonicalData p N))) ≐ scalarZero := by
  have hg := range_at _ _ _ _ (Tuple.permutes_ranks hf.andE₁ hj).andE₁ hi
  have v := (canonical_labels hf.andE₂.andE₂ hf.andE₂.andE₁).andE₁
  exact (radical_rotate hf hf.andE₂.andE₁ hi hj v).eqTrans (properLine_coset_zero hf hg a)

#print axioms canonical_properLine_radical

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
