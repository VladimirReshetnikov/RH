import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnIntersection
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnPrefixMeet

/-! # Radical transfer through an arbitrary intersection of subspaces -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular (field subst_field)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded hiding size subst_size subst_args
open LeanProofs.IPRA.Analysis
open RationalFiniteSum (sum subst_sum sum_well_formed)
open RationalGaussianEmbedding (scalarZero)
open RationalSignedPairing
open PackedRectangle (size subst_size meetData subst_meetData meetData_factor
  frameTest basisChange mul_lt frameTest_mul basisChange_reverse frameTest_of kernelFrame_width maximalKernel through_lt
  horizontal_first nullity nullity_spec subst_nullity)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.Minimal (degreeCode lowerCode)
open RationalProjectedEnergy (cosetIndex cosetData)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N a b g i j z K B J U V X Y Z : PTm n} {D W : PTm 2}

theorem cosetSum_meet_between (hf : Γ ⊢[PRAAx] field p N)
    (ha : Γ ⊢[PRAAx] le a N) (hb : Γ ⊢[PRAAx] le b N)
    (hg : Γ ⊢[PRAAx] lt g (Tuple.total p N one)) (v : Γ ⊢[PRAAx] components D W p N z)
    (hi : Γ ⊢[PRAAx] lt i (Tuple.total p N one)) (hj : Γ ⊢[PRAAx] lt j (Tuple.total p N one))
    (ei : Γ ⊢[PRAAx] tupleWord p N i ≐ K) (ej : Γ ⊢[PRAAx] tupleWord p N j ≐ B)
    (h : Γ ⊢[PRAAx] meetData p N a (monus N a) b (monus N b) (tupleWord p N g) K B J U V Y Z) :
    Γ ⊢[PRAAx] cosetFixedBetween D W p N a b z i j g := by
  unfold cosetFixedBetween
  ipra_enter [hx] with [hf,ha,hb,hg,v,hi,hj,ei,ej,h] using [subst_field,Tuple.subst_total,subst_components,
    subst_size,subst_cosetSum,subst_tupleMul,subst_radicalTuple,subst_meetData,subst_tupleWord]
  have r := meetData_factor hf.andE₁ (eq_add_of_le ha) (eq_add_of_le hb)
    (code_lt _ hf.andE₁ hf.andE₂.andE₁) (lt_congr ej (.eqRefl _) (code_lt _ hf.andE₁ hf.andE₂.andE₁)) hx h
  have l := radical_tuple_lt (var 0) hf ha
  have m := tupleMul_lt hf l hj
  have f := (tupleWord_product hf l hj).eqTrans (PackedRectangle.mul_eq _ _ _ _ (radical_tuple_code _ hf ha) ej)
  have e := (tupleWord_product hf hi m).eqTrans ((PackedRectangle.mul_eq _ _ _ _ ei f).eqTrans r)
  exact cosetSum_double hf hb v hg (tupleMul_lt hf hi m)
    (through_lt _ _ _ _ _ _ _ (le_trans Common.one_le_two hf.andE₁)) e

theorem coset_zero_of_meetData (hf : Γ ⊢[PRAAx] field p N)
    (ha : Γ ⊢[PRAAx] le a N) (hb : Γ ⊢[PRAAx] le b N)
    (hg : Γ ⊢[PRAAx] lt g (Tuple.total p N one)) (v : Γ ⊢[PRAAx] components D W p N z)
    (all : Γ ⊢[PRAAx] allCosetsZero D W p N a z)
    (hk : Γ ⊢[PRAAx] lt K (size p N N)) (gk : Γ ⊢[PRAAx] frameTest p N N K ≐ one)
    (hB : Γ ⊢[PRAAx] lt B (size p N N)) (gB : Γ ⊢[PRAAx] frameTest p N N B ≐ one)
    (h : Γ ⊢[PRAAx] meetData p N a (monus N a) b (monus N b) (tupleWord p N g) K B J U V Y Z) :
    Γ ⊢[PRAAx] cosetSum D W p N b z g ≐ scalarZero := by
  have i := frameTuple_read hf hk gk
  have j := frameTuple_read hf hB gB
  exact radical_transfer_between hf ha hb i.andE₁ j.andE₁ v all
    (cosetSum_meet_between hf ha hb hg v i.andE₁ j.andE₁ i.andE₂ j.andE₂ h)

theorem coset_zero_of_kernel (hf : Γ ⊢[PRAAx] field p N)
    (hb : Γ ⊢[PRAAx] le one b) (hl : Γ ⊢[PRAAx] le b (monus N b))
    (hg : Γ ⊢[PRAAx] lt g (Tuple.total p N one)) (v : Γ ⊢[PRAAx] components D W p N z)
    (all : Γ ⊢[PRAAx] allCosetsZero D W p N a z)
    (h : Γ ⊢[PRAAx] maximalKernel p (monus N b) b a (lowerLeft p N b (monus N b) (tupleWord p N g)) V) :
    Γ ⊢[PRAAx] cosetSum D W p N b z g ≐ scalarZero := by
  have hp := hf.andE₁
  have u := le_trans Common.one_le_two hp
  have hbN := le_trans hl (Common.monus_le_self _ _)
  have haN := le_trans (kernelFrame_width hp h.andE₁) hbN
  have ht : Γ ⊢[PRAAx] field p (monus N b) := .andI hp (.andI (le_trans hb hl) hf.andE₂.andE₂)
  have hd : Γ ⊢[PRAAx] field p b := .andI hp (.andI hb hf.andE₂.andE₂)
  have hj : Γ ⊢[PRAAx] lt (meetFrame p N a b (monus N b) (tupleWord p N g) V) (size p N a) :=
    mul_lt _ _ _ _ _ u
  have f := tupleWord_frame hf hg
  have k := extendFrame_basis hf haN hj (meetFrame_frame hp (eq_add_of_le hbN) f h.andE₁)
  have hA := code_lt (Tuple.code p N one g) hp hf.andE₂.andE₁
  have r := intersection_data ht hd (le_trans (Common.monus_le_self _ _) hl)
    (eq_add_of_le haN) (eq_add_of_le hbN) hA h k (horizontal_first _ hp (eq_add_of_le haN) hj)
  exact coset_zero_of_meetData hf haN hbN hg v all k.andE₁ (frameTest_of k.andE₂.andE₁ k.andE₂.andE₂)
    (mul_lt _ _ _ _ _ u) (frameTest_mul hp hA (frameTest_of k.andE₁ (basisChange_reverse hp k)) f) r

def intersectionDim (p N b g : PTm n) :=
  nullity p (monus N b) b (lowerLeft p N b (monus N b) (tupleWord p N g))

ipra_subst intersectionDim [subst_nullity,subst_lowerLeft,subst_tupleWord]

theorem coset_zero_of_intersection (hf : Γ ⊢[PRAAx] field p N)
    (hb : Γ ⊢[PRAAx] le one b) (hl : Γ ⊢[PRAAx] le b (monus N b))
    (hg : Γ ⊢[PRAAx] lt g (Tuple.total p N one)) (v : Γ ⊢[PRAAx] components D W p N z)
    (all : Γ ⊢[PRAAx] allCosetsZero D W p N (intersectionDim p N b g) z) :
    Γ ⊢[PRAAx] cosetSum D W p N b z g ≐ scalarZero :=
  coset_zero_of_kernel hf hb hl hg v all (nullity_spec _ _ _ hf.andE₁)

/-- No alignment of the common line with the coordinate axes is required. -/
theorem canonical_line_intersection (hf : Γ ⊢[PRAAx] field p N)
    (hn : Γ ⊢[PRAAx] le two N) (hb : Γ ⊢[PRAAx] le one b) (hl : Γ ⊢[PRAAx] le b (monus N b))
    (hi : Γ ⊢[PRAAx] lt i (Tuple.total p N one)) (hj : Γ ⊢[PRAAx] lt j (Tuple.total p N one))
    (h : Γ ⊢[PRAAx] intersectionDim p N b (tupleMul p N j i) ≐ one) :
    let idx := cosetIndex radicalTupleAt (Tuple.permutation false)
    let x := cosetData i j (radicalData p N b) (Tuple.args p N one)
    Γ ⊢[PRAAx] sum (moved idx (tuplePacket degreeCode lowerCode)) (pw (pw p b) (monus N b))
      (pairT x (tupleData p N (canonicalData p N))) ≐ scalarZero := by
  have v := (canonical_labels hf.andE₂.andE₂ hf.andE₂.andE₁).andE₁
  refine (radical_rotate hf (le_trans hl (Common.monus_le_self _ _)) hi hj v).eqTrans
    (coset_zero_of_intersection hf hb hl (tupleMul_lt hf hj hi) v ?_)
  ipra_rw [h] using [subst_allCosetsZero]
  exact all_line_cosets_zero hf hn

#print axioms canonical_line_intersection
#print axioms coset_zero_of_kernel
#print axioms coset_zero_of_intersection
#print axioms cosetSum_meet_between
#print axioms coset_zero_of_meetData

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
