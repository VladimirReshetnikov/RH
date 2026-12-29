import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedShearRestriction
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnFrameStability
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnStableCoset
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnRadicalTransfer

/-! # A parabolic column of the two-radical sum

In a basis starting with P, the translated element preserves the
leading coordinates. This holds for every shear whose image increment
is contained in P. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 32000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular (field subst_field)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded hiding size subst_size subst_args subst_mul
open LeanProofs.IPRA.Analysis
open RationalGaussianEmbedding (scalarZero)
open PackedRectangle (size horizontal basisChange headIn shear_restrict_action)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N a b P V I A U X T g i j z : PTm n} {D W : PTm 2}

theorem stable_word_zero (hf : Γ ⊢[PRAAx] field p N) (hl : Γ ⊢[PRAAx] le one a)
    (ha : Γ ⊢[PRAAx] lt a N) (hg : Γ ⊢[PRAAx] lt g (Tuple.total p N one))
    (e : Γ ⊢[PRAAx] tupleWord p N g ≐ A)
    (s : Γ ⊢[PRAAx] stable p N (matrix p N A) a)
    (v : Γ ⊢[PRAAx] components D W p N z) :
    Γ ⊢[PRAAx] cosetSum D W p N a z g ≐ scalarZero := by
  have h := stable_triangular hf.andE₁ hf.andE₂.andE₁ (le_of_lt ha) s
  have bound := lt_congr e (.eqRefl _) (code_lt _ hf.andE₁ hf.andE₂.andE₁)
  have eq := e.eqTrans (code_matrix hf.andE₁ hf.andE₂.andE₁ bound).eqSymm
  exact parabolic_coset_zero hf hl ha h.andE₁ h.andE₂.andE₁ hg (eq.eqTrans h.andE₂.andE₂) v

theorem invariant_translate_zero (hf : Γ ⊢[PRAAx] field p N)
    (hl : Γ ⊢[PRAAx] le one a) (ha : Γ ⊢[PRAAx] lt a N) (hb : Γ ⊢[PRAAx] le b N)
    (hP : Γ ⊢[PRAAx] lt P (size p N a))
    (c : Γ ⊢[PRAAx] basisChange p N (horizontal p N a P V) I)
    (incl : Γ ⊢[PRAAx] PackedRectangle.mul p N a b P U ≐ headIn p b (monus N b))
    (act : Γ ⊢[PRAAx] PackedRectangle.mul p N a a P T ≐ PackedRectangle.mul p N N a A P)
    (hi : Γ ⊢[PRAAx] lt i (Tuple.total p N one)) (hj : Γ ⊢[PRAAx] lt j (Tuple.total p N one))
    (ei : Γ ⊢[PRAAx] tupleWord p N i ≐ PackedRectangle.mul p N N N A (horizontal p N a P V))
    (ej : Γ ⊢[PRAAx] tupleWord p N j ≐ I)
    (hx : Γ ⊢[PRAAx] lt X (size p b (monus N b))) (v : Γ ⊢[PRAAx] components D W p N z) :
    Γ ⊢[PRAAx] cosetSum D W p N a z (tupleMul p N (tupleMul p N j (radicalTuple p N b X)) i) ≐
      scalarZero := by
  have u := le_trans Common.one_le_two hf.andE₁
  have hr := radical_tuple_lt X hf hb
  have hjr := tupleMul_lt hf hj hr
  have r := (tupleWord_product hf hj hr).eqTrans
    (PackedRectangle.mul_eq _ _ _ _ ej (radical_tuple_code _ hf hb))
  have e := (tupleWord_product hf hjr hi).eqTrans (PackedRectangle.mul_eq _ _ _ _ r ei)
  refine stable_word_zero hf hl ha (tupleMul_lt hf hjr hi) ?_
    (frame_stability hf (le_of_lt ha) hP c (shear_restrict_action hf.andE₁ (eq_add_of_le hb) hx incl act)) v
  exact e.eqTrans ((PackedRectangle.mul_assoc _ _ _ _ _ _ _ u).eqTrans
    (PackedRectangle.mul_eq _ _ _ _ (.eqRefl _) (PackedRectangle.mul_assoc _ _ _ _ _ _ _ u).eqSymm))

#print axioms stable_word_zero
#print axioms invariant_translate_zero

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
