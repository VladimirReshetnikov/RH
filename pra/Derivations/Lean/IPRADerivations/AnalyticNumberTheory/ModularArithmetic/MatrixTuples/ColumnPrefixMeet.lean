import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnRadicalTransfer
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedPrefixMeet
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnLineRadical

/-! # Cancellation at a nontrivial prefix intersection -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular (field subst_field)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded hiding size subst_size subst_args
open LeanProofs.IPRA.Analysis
open RationalFiniteSum (sum subst_sum sum_well_formed)
open RationalGaussianEmbedding (scalarZero)
open RationalSignedPairing
open PackedRectangle (size subst_size prefixMeet subst_prefixMeet prefixMeet_factor through_lt)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.Minimal (degreeCode lowerCode)
open RationalProjectedEnergy (cosetIndex cosetData)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N a b g i j z U V X Y Z : PTm n} {D W : PTm 2}

theorem cosetSum_meet (hf : Γ ⊢[PRAAx] field p N)
    (ha : Γ ⊢[PRAAx] le a N) (hb : Γ ⊢[PRAAx] le b N)
    (hg : Γ ⊢[PRAAx] lt g (Tuple.total p N one)) (v : Γ ⊢[PRAAx] components D W p N z)
    (h : Γ ⊢[PRAAx] prefixMeet p N a (monus N a) b (monus N b) (tupleWord p N g) U V Y Z) :
    Γ ⊢[PRAAx] cosetFixed D W p N a b z g := by
  unfold cosetFixed
  ipra_enter [hx] with [hf,ha,hb,hg,v,h] using [subst_field,Tuple.subst_total,subst_components,
    subst_size,subst_cosetSum,subst_tupleMul,subst_radicalTuple,subst_prefixMeet,subst_tupleWord]
  have r := prefixMeet_factor hf.andE₁ (eq_add_of_le ha) (eq_add_of_le hb)
    (code_lt _ hf.andE₁ hf.andE₂.andE₁) hx h
  have l := radical_tuple_lt (var 0) hf ha
  have e := (tupleWord_product hf l hg).eqTrans
    ((PackedRectangle.mul_eq _ _ _ _ (radical_tuple_code _ hf ha) (.eqRefl _)).eqTrans r)
  exact cosetSum_double hf hb v hg (tupleMul_lt hf l hg)
    (through_lt _ _ _ _ _ _ _ (le_trans Common.one_le_two hf.andE₁)) e

theorem coset_zero_of_meet (hf : Γ ⊢[PRAAx] field p N)
    (ha : Γ ⊢[PRAAx] le a N) (hb : Γ ⊢[PRAAx] le b N)
    (hg : Γ ⊢[PRAAx] lt g (Tuple.total p N one)) (v : Γ ⊢[PRAAx] components D W p N z)
    (all : Γ ⊢[PRAAx] allCosetsZero D W p N a z)
    (h : Γ ⊢[PRAAx] prefixMeet p N a (monus N a) b (monus N b) (tupleWord p N g) U V Y Z) :
    Γ ⊢[PRAAx] cosetSum D W p N b z g ≐ scalarZero :=
  radical_transfer hf ha hb hg v all (cosetSum_meet hf ha hb hg v h)

theorem all_line_cosets_zero (hf : Γ ⊢[PRAAx] field p N) (hn : Γ ⊢[PRAAx] le two N) :
    Γ ⊢[PRAAx] allCosetsZero degreeCode lowerCode p N one (canonicalData p N) := by
  unfold allCosetsZero
  ipra_enter [hg] with [hf,hn] using [subst_field,Tuple.subst_total,subst_cosetSum,subst_canonicalData]
  exact line_coset_zero hf hn hg

theorem canonical_line_meet_radical (hf : Γ ⊢[PRAAx] field p N)
    (hn : Γ ⊢[PRAAx] le two N) (hb : Γ ⊢[PRAAx] le b N)
    (hi : Γ ⊢[PRAAx] lt i (Tuple.total p N one)) (hj : Γ ⊢[PRAAx] lt j (Tuple.total p N one))
    (h : Γ ⊢[PRAAx] prefixMeet p N one (monus N one) b (monus N b)
      (tupleWord p N (tupleMul p N j i)) U V Y Z) :
    let idx := cosetIndex radicalTupleAt (Tuple.permutation false)
    let x := cosetData i j (radicalData p N b) (Tuple.args p N one)
    Γ ⊢[PRAAx] sum (moved idx (tuplePacket degreeCode lowerCode)) (pw (pw p b) (monus N b))
      (pairT x (tupleData p N (canonicalData p N))) ≐ scalarZero := by
  have v := (canonical_labels hf.andE₂.andE₂ hf.andE₂.andE₁).andE₁
  exact (radical_rotate hf hb hi hj v).eqTrans (coset_zero_of_meet hf hf.andE₂.andE₁ hb
    (tupleMul_lt hf hj hi) v (all_line_cosets_zero hf hn) h)

#print axioms coset_zero_of_meet
#print axioms all_line_cosets_zero
#print axioms canonical_line_meet_radical

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
