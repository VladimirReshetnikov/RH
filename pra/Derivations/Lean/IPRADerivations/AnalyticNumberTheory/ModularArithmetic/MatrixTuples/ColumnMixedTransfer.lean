import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnFrameShear
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnDisjointReduction

/-! # Radical transfer through an asymmetric intersection of subspaces -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular (field subst_field)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded hiding size subst_size subst_args
open LeanProofs.IPRA.Analysis
open RationalFiniteSum (sum subst_sum sum_well_formed)
open RationalGaussianEmbedding (scalarZero)
open RationalSignedPairing
open PackedRectangle (size subst_size mixedMeet subst_mixedMeet mixedMeet_factor
  frameTest basisChange mul_lt frameTest_mul basisChange_reverse frameTest_of kernelFrame_width maximalKernel through_lt
  horizontal_first nullity nullity_spec subst_nullity)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.Minimal (degreeCode lowerCode)
open RationalProjectedEnergy (cosetIndex cosetData)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N a b g i j z k P K B J U V X Y Z : PTm n} {D W : PTm 2}

theorem cosetSum_mixed_between (hf : Γ ⊢[PRAAx] field p N)
    (ha : Γ ⊢[PRAAx] le a N) (hb : Γ ⊢[PRAAx] le b N)
    (hg : Γ ⊢[PRAAx] lt g (Tuple.total p N one)) (v : Γ ⊢[PRAAx] components D W p N z)
    (hi : Γ ⊢[PRAAx] lt i (Tuple.total p N one)) (hj : Γ ⊢[PRAAx] lt j (Tuple.total p N one))
    (ei : Γ ⊢[PRAAx] tupleWord p N i ≐ K) (ej : Γ ⊢[PRAAx] tupleWord p N j ≐ B)
    (fix : Γ ⊢[PRAAx] fixedAlong D W p N b z g k P)
    (h : Γ ⊢[PRAAx] mixedMeet p N a (monus N a) b (monus N b) k (tupleWord p N g) P K B J U V Y Z) :
    Γ ⊢[PRAAx] cosetFixedBetween D W p N a b z i j g := by
  unfold cosetFixedBetween
  ipra_enter [hx] with [hf,ha,hb,hg,v,hi,hj,ei,ej,fix,h] using [subst_field,Tuple.subst_total,subst_components,
    subst_size,subst_cosetSum,subst_tupleMul,subst_radicalTuple,subst_mixedMeet,subst_tupleWord,subst_fixedAlong]
  have r := mixedMeet_factor hf.andE₁ (eq_add_of_le ha) (eq_add_of_le hb)
    (code_lt _ hf.andE₁ hf.andE₂.andE₁) (lt_congr ej (.eqRefl _) (code_lt _ hf.andE₁ hf.andE₂.andE₁)) hx h
  have l := radical_tuple_lt (var 0) hf ha
  have m := tupleMul_lt hf l hj
  have f := (tupleWord_product hf l hj).eqTrans (PackedRectangle.mul_eq _ _ _ _ (radical_tuple_code _ hf ha) ej)
  have e := (tupleWord_product hf hi m).eqTrans ((PackedRectangle.mul_eq _ _ _ _ ei f).eqTrans r.andE₂)
  have u := le_trans Common.one_le_two hf.andE₁
  exact cosetSum_mixed hf hb v hg (tupleMul_lt hf hi m)
    (through_lt _ _ _ _ _ _ _ u) fix (through_lt _ _ _ _ _ _ _ u) r.andE₁ e

def mixedDimension (p N b g k P : PTm n) :=
  nullity p N k (paddedProjection p N b (monus N b) k (tupleWord p N g) P)

ipra_subst mixedDimension [subst_nullity,subst_paddedProjection,subst_tupleWord]

theorem coset_zero_of_mixed_kernel (hf : Γ ⊢[PRAAx] field p N)
    (hb : Γ ⊢[PRAAx] le b N) (hd : Γ ⊢[PRAAx] le one k) (hk : Γ ⊢[PRAAx] le k N)
    (hg : Γ ⊢[PRAAx] lt g (Tuple.total p N one)) (v : Γ ⊢[PRAAx] components D W p N z)
    (hP : Γ ⊢[PRAAx] lt P (size p N k)) (fP : Γ ⊢[PRAAx] frameTest p N k P ≐ one)
    (fix : Γ ⊢[PRAAx] fixedAlong D W p N b z g k P) (all : Γ ⊢[PRAAx] allCosetsZero D W p N a z)
    (h : Γ ⊢[PRAAx] maximalKernel p N k a (paddedProjection p N b (monus N b) k (tupleWord p N g) P) V) :
    Γ ⊢[PRAAx] cosetSum D W p N b z g ≐ scalarZero := by
  have hp := hf.andE₁
  have u := le_trans Common.one_le_two hp
  have ha := le_trans (kernelFrame_width hp h.andE₁) hk
  have ht : Γ ⊢[PRAAx] field p k := .andI hp (.andI hd hf.andE₂.andE₂)
  have hj : Γ ⊢[PRAAx] lt (commonFrame p N a k (tupleWord p N g) P V) (size p N a) :=
    mul_lt _ _ _ _ _ u
  have f := tupleWord_frame hf hg
  have c := extendFrame_basis hf ha hj (frameTest_mul hp h.andE₁.andE₁
    (frameTest_mul hp hP f fP) h.andE₁.andE₂.andE₁)
  have hA := code_lt (Tuple.code p N one g) hp hf.andE₂.andE₁
  have r := mixed_intersection_data hf ht hk (eq_add_of_le ha) (eq_add_of_le hb)
    hA h c (horizontal_first _ hp (eq_add_of_le ha) hj)
  have i := frameTuple_read hf c.andE₁ (frameTest_of c.andE₂.andE₁ c.andE₂.andE₂)
  have j := frameTuple_read hf (mul_lt _ _ _ _ _ u)
    (frameTest_mul hp hA (frameTest_of c.andE₁ (basisChange_reverse hp c)) f)
  exact radical_transfer_between hf ha hb i.andE₁ j.andE₁ v all
    (cosetSum_mixed_between hf ha hb hg v i.andE₁ j.andE₁ i.andE₂ j.andE₂ fix r)

/-- A nonzero proper overlap of the b-space with the image of P suffices
as soon as all smaller ranks cancel and the translate is fixed along P. -/
theorem mixed_transfer (hf : Γ ⊢[PRAAx] field p N)
    (hl : Γ ⊢[PRAAx] le b (monus N b)) (hd : Γ ⊢[PRAAx] le one k) (hk : Γ ⊢[PRAAx] le k N)
    (hg : Γ ⊢[PRAAx] lt g (Tuple.total p N one)) (v : Γ ⊢[PRAAx] components D W p N z)
    (hP : Γ ⊢[PRAAx] lt P (size p N k)) (fP : Γ ⊢[PRAAx] frameTest p N k P ≐ one)
    (fix : Γ ⊢[PRAAx] fixedAlong D W p N b z g k P) (ih : Γ ⊢[PRAAx] smallerCosets D W p N b z)
    (pos : Γ ⊢[PRAAx] le one (mixedDimension p N b g k P))
    (small : Γ ⊢[PRAAx] lt (mixedDimension p N b g k P) b) :
    Γ ⊢[PRAAx] cosetSum D W p N b z g ≐ scalarZero :=
  coset_zero_of_mixed_kernel hf (le_trans hl (Common.monus_le_self _ _)) hd hk hg v hP fP fix
    (smallerCosets_at ih small pos (half_down hl (le_of_lt small))) (nullity_spec _ _ _ hf.andE₁)

#print axioms cosetSum_mixed_between
#print axioms coset_zero_of_mixed_kernel
#print axioms mixed_transfer

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
