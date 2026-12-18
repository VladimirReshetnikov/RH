import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedPrefixNormalizer
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedRightPermutation
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnFrameShear

/-! # Moving a pointwise stabilizer across the radical average -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular (field subst_field)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded hiding size subst_size subst_args subst_mul
open LeanProofs.IPRA.Analysis
open RationalFiniteSum (sum subst_sum sum_well_formed)
open RationalGaussianEmbedding (scalarZero)
open RationalSignedPairing
open PackedRectangle (size subst_size headIn subst_headIn onQuotient subst_onQuotient normalize_prefix
  rightData rightPerm rightPerm_at right_permutation subst_rightData subst_mul subst_unit frameInverse_spec
  reverse_inverse quotient_inverse mul_lt)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.Minimal (degreeCode lowerCode)
open RationalProjectedEnergy (cosetIndex cosetData)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N a b g i j z k P R L h t X Y S T : PTm n} {D W : PTm 2}

theorem tuple_normalize (hf : Γ ⊢[PRAAx] field p N) (hb : Γ ⊢[PRAAx] le b N)
    (hh : Γ ⊢[PRAAx] lt h (Tuple.total p N one)) (hx : Γ ⊢[PRAAx] lt X (size p b (monus N b)))
    (f : Γ ⊢[PRAAx] PackedRectangle.mul p N N b (tupleWord p N h) (headIn p b (monus N b)) ≐
      headIn p b (monus N b)) :
    let t := monus N b
    let Y := PackedRectangle.mul p b t t X (onQuotient p N b t (tupleWord p N h))
    Γ ⊢[PRAAx] tupleMul p N (radicalTuple p N b X) h ≐ tupleMul p N h (radicalTuple p N b Y) := by
  have u := radical_tuple_lt X hf hb
  have r := normalize_prefix hf.andE₁ (eq_add_of_le hb) (code_lt _ hf.andE₁ hf.andE₂.andE₁) hx f
  refine tupleWord_injective hf (tupleMul_lt hf u hh) (tupleMul_lt hf hh (radical_tuple_lt _ hf hb)) ?_
  exact (tupleWord_product hf u hh).eqTrans ((PackedRectangle.mul_eq _ _ _ _
    (radical_tuple_code _ hf hb) (.eqRefl _)).eqTrans (r.eqTrans
      ((tupleWord_product hf hh (radical_tuple_lt _ hf hb)).eqTrans
        (PackedRectangle.mul_eq _ _ _ _ (.eqRefl _) (radical_tuple_code _ hf hb))).eqSymm))

theorem coset_normalize_at (hf : Γ ⊢[PRAAx] field p N) (hb : Γ ⊢[PRAAx] le b N)
    (hg : Γ ⊢[PRAAx] lt g (Tuple.total p N one)) (hh : Γ ⊢[PRAAx] lt h (Tuple.total p N one))
    (v : Γ ⊢[PRAAx] components D W p N z)
    (e : Γ ⊢[PRAAx] tupleMul p N (radicalTuple p N b X) h ≐ tupleMul p N h (radicalTuple p N b Y)) :
    let c := moved leftRadical (tuplePacket D W)
    let q := tupleData p N z
    Γ ⊢[PRAAx] inst2 c Y (pairT (leftData p N b (tupleMul p N g h)) q) ≐
      inst2 c X (pairT (leftData p N b (tupleMul p N h g)) q) := by
  have x := radical_tuple_lt X hf hb
  have y := radical_tuple_lt Y hf hb
  have a := (Tuple.permutation_assoc hf.andE₁ hg hh y).eqTrans
    ((tupleMul_eq _ _ (.eqRefl _) e.eqSymm).eqTrans (Tuple.permutation_assoc hf.andE₁ hg x hh).eqSymm)
  have r := tuple_packet_rotate hf v (tupleMul_lt hf hg x) hh
  refine (moved_at _ _ _ _ _).eqTrans (Prf.eqTrans ?_ (moved_at _ _ _ _ _).eqSymm)
  exact (congrInst2 _ ((leftRadical_at _ _ _ _ _).eqTrans a) (.eqRefl _)).eqTrans (r.eqTrans
    (congrInst2 _ ((leftRadical_at _ _ _ _ _).eqTrans (Tuple.permutation_assoc hf.andE₁ hh hg x)).eqSymm
      (.eqRefl _)))

private theorem normalize_sum (hf : Γ ⊢[PRAAx] field p N) (hb : Γ ⊢[PRAAx] le b N)
    (hg : Γ ⊢[PRAAx] lt g (Tuple.total p N one)) (hh : Γ ⊢[PRAAx] lt h (Tuple.total p N one))
    (v : Γ ⊢[PRAAx] components D W p N z)
    (f : Γ ⊢[PRAAx] PackedRectangle.mul p N N b (tupleWord p N h) (headIn p b (monus N b)) ≐
      headIn p b (monus N b))
    (ht : Γ ⊢[PRAAx] lt T (size p (monus N b) (monus N b)))
    (r : Γ ⊢[PRAAx] PackedRectangle.mul p (monus N b) (monus N b) (monus N b)
      (onQuotient p N b (monus N b) (tupleWord p N h)) T ≐ PackedRectangle.unit p (monus N b)) :
    Γ ⊢[PRAAx] cosetSum D W p N b z (tupleMul p N g h) ≐ cosetSum D W p N b z (tupleMul p N h g) := by
  have l := reverse_inverse hf.andE₁ ht r
  refine RationalPermutationSum.sum_eq (right_permutation b hf.andE₁ r l) ?_
  unfold RationalPermutationSum.reindexes
  ipra_enter [hx] with [hf,hb,hg,hh,v,f] using [subst_field,Tuple.subst_total,subst_components,
    subst_size,subst_mul,subst_inst2,subst_tupleWord,subst_headIn,subst_onQuotient,subst_rightData,
    subst_leftData,subst_tupleMul,subst_tupleData]
  exact (congrInst2 _ (rightPerm_at _ _ _ _ _ _) (.eqRefl _)).eqTrans
    (coset_normalize_at hf hb hg hh v (tuple_normalize hf hb hh hx f))

theorem coset_normalize (hf : Γ ⊢[PRAAx] field p N) (hb : Γ ⊢[PRAAx] le b N)
    (hg : Γ ⊢[PRAAx] lt g (Tuple.total p N one)) (hh : Γ ⊢[PRAAx] lt h (Tuple.total p N one))
    (v : Γ ⊢[PRAAx] components D W p N z)
    (f : Γ ⊢[PRAAx] PackedRectangle.mul p N N b (tupleWord p N h) (headIn p b (monus N b)) ≐
      headIn p b (monus N b)) :
    Γ ⊢[PRAAx] cosetSum D W p N b z (tupleMul p N g h) ≐ cosetSum D W p N b z (tupleMul p N h g) := by
  have r := reverse_inverse hf.andE₁ (code_lt _ hf.andE₁ hf.andE₂.andE₁)
    (frameInverse_spec (tupleWord_frame hf hh)).andE₂
  exact normalize_sum hf hb hg hh v f (mul_lt _ _ _ _ _ (le_trans Common.one_le_two hf.andE₁))
    (quotient_inverse hf.andE₁ (eq_add_of_le hb) f r)

#print axioms coset_normalize
#print axioms tuple_normalize
#print axioms coset_normalize_at

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
