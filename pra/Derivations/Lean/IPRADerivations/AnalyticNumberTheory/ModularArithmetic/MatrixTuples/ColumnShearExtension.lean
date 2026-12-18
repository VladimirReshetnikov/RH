import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedFrameShearSplit
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnPrefixNormalizer

/-! # Extending shear invariance from P to W + gP -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular (field subst_field)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded hiding size subst_size subst_args subst_mul
open LeanProofs.IPRA.Analysis
open RationalFiniteSum (sum subst_sum sum_well_formed)
open RationalGaussianEmbedding (scalarZero)
open RationalSignedPairing
open PackedRectangle (size subst_size headIn subst_headIn headIn_lt tailIn frameShear frameShear_split
  frameShear_push frameShear_head frameShear_fixed shear_parts horizontal subst_horizontal subst_mul
  upperPart_lt lowerPart_lt lowerPart mul_lt)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.Minimal (degreeCode lowerCode)
open RationalProjectedEnergy (cosetIndex cosetData)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N a b g i j z k P R L h t X Y S T J l : PTm n} {D W : PTm 2}

theorem shearTuple_head (hf : Γ ⊢[PRAAx] field p N) (hb : Γ ⊢[PRAAx] le b N)
    (hr : Γ ⊢[PRAAx] lt R (size p b N))
    (e : Γ ⊢[PRAAx] PackedRectangle.mul p b N b R (headIn p b (monus N b)) ≐ zero) :
    Γ ⊢[PRAAx] shearTuple p N b (headIn p b (monus N b)) R ≐
      radicalTuple p N b (PackedRectangle.mul p b N (monus N b) R (tailIn p b (monus N b))) := by
  have a := shearTuple_read hf hr e
  exact tupleWord_injective hf a.andE₁ (radical_tuple_lt _ hf hb)
    (a.andE₂.eqTrans ((frameShear_head hf.andE₁ (eq_add_of_le hb) hr e).eqTrans (radical_tuple_code _ hf hb).eqSymm))

theorem fixedAlong_head (D W : PTm 2) (z : PTm n)
    (hf : Γ ⊢[PRAAx] field p N) (hb : Γ ⊢[PRAAx] le b N) (hg : Γ ⊢[PRAAx] lt g (Tuple.total p N one)) :
    Γ ⊢[PRAAx] fixedAlong D W p N b z g b (headIn p b (monus N b)) := by
  unfold fixedAlong
  ipra_enter [hr,e] with [hf,hb,hg] using [subst_field,Tuple.subst_total,subst_size,subst_mul,
    subst_headIn,subst_cosetSum,subst_tupleMul,subst_shearTuple]
  exact (cosetSum_eq _ _ _ _ _ _ (tupleMul_eq _ _ (.eqRefl _) (shearTuple_head hf hb hr e))).eqTrans
    (cosetSum_right _ _ _ _ hf hb hg)

theorem fixedAlong_image (hf : Γ ⊢[PRAAx] field p N) (hb : Γ ⊢[PRAAx] le b N)
    (hg : Γ ⊢[PRAAx] lt g (Tuple.total p N one)) (v : Γ ⊢[PRAAx] components D W p N z)
    (fix : Γ ⊢[PRAAx] fixedAlong D W p N b z g k P) (hr : Γ ⊢[PRAAx] lt R (size p k N))
    (w : Γ ⊢[PRAAx] PackedRectangle.mul p k N b R (headIn p b (monus N b)) ≐ zero)
    (e : Γ ⊢[PRAAx] PackedRectangle.mul p k N k R (PackedRectangle.mul p N N k (tupleWord p N g) P) ≐ zero) :
    let J := PackedRectangle.mul p N N k (tupleWord p N g) P
    Γ ⊢[PRAAx] cosetSum D W p N b z (tupleMul p N g (shearTuple p N k J R)) ≐
      cosetSum D W p N b z g := by
  have u := le_trans Common.one_le_two hf.andE₁
  have a := shearTuple_read hf hr e
  have h := (PackedRectangle.mul_assoc _ _ _ _ _ _ _ u).eqTrans e
  have r := shearTuple_read hf (mul_lt _ _ _ _ _ u) h
  have f := (PackedRectangle.mul_eq _ _ _ _ a.andE₂ (.eqRefl _)).eqTrans
    (frameShear_fixed _ hf.andE₁ (headIn_lt u (eq_add_of_le hb)) w)
  refine (coset_normalize hf hb hg a.andE₁ v f).eqTrans
    ((cosetSum_eq _ _ _ _ _ _ ?_).eqTrans (fixedAlong_at fix (mul_lt _ _ _ _ _ u) h))
  refine tupleWord_injective hf (tupleMul_lt hf a.andE₁ hg) (tupleMul_lt hf hg r.andE₁) ?_
  exact (tupleWord_product hf a.andE₁ hg).eqTrans ((PackedRectangle.mul_eq _ _ _ _ a.andE₂ (.eqRefl _)).eqTrans
    ((frameShear_push _ _ _ hf.andE₁ (code_lt _ hf.andE₁ hf.andE₂.andE₁)).eqTrans
      ((tupleWord_product hf hg r.andE₁).eqTrans (PackedRectangle.mul_eq _ _ _ _ (.eqRefl _) r.andE₂)).eqSymm))

theorem split_translate (D W : PTm 2) (z : PTm n) (hf : Γ ⊢[PRAAx] field p N)
    (hb : Γ ⊢[PRAAx] le b N) (hg : Γ ⊢[PRAAx] lt g (Tuple.total p N one)) (hl : Γ ⊢[PRAAx] l ≐ b+k)
    (hj : Γ ⊢[PRAAx] lt J (size p N k)) (hr : Γ ⊢[PRAAx] lt R (size p l N))
    (e : Γ ⊢[PRAAx] PackedRectangle.mul p l N l R (horizontal p N b (headIn p b (monus N b)) J) ≐ zero) :
    let P := horizontal p N b (headIn p b (monus N b)) J
    let T := lowerPart p b k N R
    Γ ⊢[PRAAx] cosetSum D W p N b z (tupleMul p N g (shearTuple p N l P R)) ≐
      cosetSum D W p N b z (tupleMul p N g (shearTuple p N k J T)) := by
  have hp := hf.andE₁
  have u := le_trans Common.one_le_two hp
  have he := headIn_lt u (eq_add_of_le hb)
  have q := shear_parts hp hl he hj hr e
  have a := shearTuple_read hf (upperPart_lt _ _ _ _ u) q.andE₁
  have c := shearTuple_read hf (lowerPart_lt _ _ _ _ u) q.andE₂.andE₂
  have r := shearTuple_read hf hr e
  have eq := tupleWord_injective hf r.andE₁ (tupleMul_lt hf c.andE₁ a.andE₁)
    (r.andE₂.eqTrans ((frameShear_split hp hl he hj hr e).eqTrans
      ((tupleWord_product hf c.andE₁ a.andE₁).eqTrans (PackedRectangle.mul_eq _ _ _ _ c.andE₂ a.andE₂)).eqSymm))
  have t := (tupleMul_eq _ _ (.eqRefl g) eq).eqTrans (Tuple.permutation_assoc hp hg c.andE₁ a.andE₁).eqSymm
  exact (cosetSum_eq _ _ _ _ _ _ t).eqTrans
    (fixedAlong_at (fixedAlong_head _ _ _ hf hb (tupleMul_lt hf hg c.andE₁)) (upperPart_lt _ _ _ _ u) q.andE₁)

def grow (p N b g k P : PTm n) :=
  horizontal p N b (headIn p b (monus N b)) (PackedRectangle.mul p N N k (tupleWord p N g) P)

ipra_subst grow [subst_horizontal,subst_headIn,subst_mul,subst_tupleWord]

/-- No stability, independence or dimension assumptions on P are needed. -/
theorem fixedAlong_grow (hf : Γ ⊢[PRAAx] field p N) (hb : Γ ⊢[PRAAx] le b N)
    (hg : Γ ⊢[PRAAx] lt g (Tuple.total p N one)) (v : Γ ⊢[PRAAx] components D W p N z)
    (hl : Γ ⊢[PRAAx] l ≐ b+k) (fix : Γ ⊢[PRAAx] fixedAlong D W p N b z g k P) :
    Γ ⊢[PRAAx] fixedAlong D W p N b z g l (grow p N b g k P) := by
  unfold fixedAlong
  ipra_enter [hr,e] with [hf,hb,hg,v,hl,fix] using [subst_field,Tuple.subst_total,subst_components,
    subst_size,subst_mul,subst_grow,subst_cosetSum,subst_tupleMul,subst_shearTuple,subst_fixedAlong]
  have u := le_trans Common.one_le_two hf.andE₁
  have q := shear_parts hf.andE₁ hl (headIn_lt u (eq_add_of_le hb)) (mul_lt _ _ _ _ _ u) hr e
  exact (split_translate _ _ _ hf hb hg hl (mul_lt _ _ _ _ _ u) hr e).eqTrans
    (fixedAlong_image hf hb hg v fix (lowerPart_lt _ _ _ _ u) q.andE₂.andE₁ q.andE₂.andE₂)

#print axioms fixedAlong_grow
#print axioms split_translate
#print axioms fixedAlong_head
#print axioms fixedAlong_image

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
