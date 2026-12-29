import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnFrameTransport
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnInvariantTranslate
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnMixedTransfer

/-! # Vanishing from a proper invariant space containing the shear image

Average also over the shears of the invariant space. The original
sum is unchanged on every row. Every column vanishes by parabolic
cancellation in an adapted basis. Only these particular columns
need to vanish, so the second space can have larger dimension. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 32000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular (field subst_field)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded hiding size subst_size subst_args subst_mul
open LeanProofs.IPRA.Analysis
open RationalGaussianEmbedding (scalarZero)
open RationalFiniteSum (sum_well_formed)
open PackedRectangle (size subst_size horizontal subst_horizontal basisChange subst_basisChange headIn
  subst_headIn subst_mul frameTest frameTest_of frameTest_mul horizontal_first basisChange_reverse mul_lt)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N a b P V I U T g i j z : PTm n} {D W : PTm 2}

theorem invariant_grid_zero (hf : Γ ⊢[PRAAx] field p N)
    (hl : Γ ⊢[PRAAx] le one a) (ha : Γ ⊢[PRAAx] lt a N) (hb : Γ ⊢[PRAAx] le b N)
    (hP : Γ ⊢[PRAAx] lt P (size p N a))
    (c : Γ ⊢[PRAAx] basisChange p N (horizontal p N a P V) I)
    (incl : Γ ⊢[PRAAx] PackedRectangle.mul p N a b P U ≐ headIn p b (monus N b))
    (act : Γ ⊢[PRAAx] PackedRectangle.mul p N a a P T ≐ PackedRectangle.mul p N N a (tupleWord p N g) P)
    (hi : Γ ⊢[PRAAx] lt i (Tuple.total p N one)) (hj : Γ ⊢[PRAAx] lt j (Tuple.total p N one))
    (ei : Γ ⊢[PRAAx] tupleWord p N i ≐ PackedRectangle.mul p N N N (tupleWord p N g) (horizontal p N a P V))
    (ej : Γ ⊢[PRAAx] tupleWord p N j ≐ I) (v : Γ ⊢[PRAAx] components D W p N z)
    (fix : Γ ⊢[PRAAx] cosetFixedBetween D W p N a b z i j g) :
    Γ ⊢[PRAAx] cosetSum D W p N b z g ≐ scalarZero := by
  have u := le_trans Common.one_le_two hf.andE₁
  refine RationalFiniteFubini.constant_rows_zero (A := radicalGrid D W) (x := gridData p N a b z i j)
    (M := size p b (monus N b)) (PackedRectangle.zero_lt a (monus N a) u) (sum_well_formed _ _ _) ?_ ?_
  · ipra_enter [hy] using [RationalFiniteFubini.subst_row,subst_size,subst_gridData,subst_cosetSum]
    exact (radicalGrid_row _ _ _ _ _ _ _ _ _ _).eqTrans (fix.allOpen.wk.impE hy)
  ipra_enter [hx] with [hf,hl,ha,hb,hP,c,incl,act,hi,hj,ei,ej,v] using [RationalFiniteFubini.subst_column,
    subst_size,subst_gridData,subst_field,Tuple.subst_total,subst_components,subst_horizontal,subst_basisChange,
    subst_mul,subst_headIn,subst_tupleWord]
  exact (radicalGrid_column _ _ hf (le_of_lt ha) hb v hi hj).eqTrans
    (invariant_translate_zero hf hl ha hb hP c incl act hi hj ei ej hx v)

theorem invariant_coset_zero (hf : Γ ⊢[PRAAx] field p N)
    (hl : Γ ⊢[PRAAx] le one a) (ha : Γ ⊢[PRAAx] lt a N) (hb : Γ ⊢[PRAAx] le b N)
    (hg : Γ ⊢[PRAAx] lt g (Tuple.total p N one)) (v : Γ ⊢[PRAAx] components D W p N z)
    (hP : Γ ⊢[PRAAx] lt P (size p N a)) (fP : Γ ⊢[PRAAx] frameTest p N a P ≐ one)
    (incl : Γ ⊢[PRAAx] PackedRectangle.mul p N a b P U ≐ headIn p b (monus N b))
    (act : Γ ⊢[PRAAx] PackedRectangle.mul p N a a P T ≐ PackedRectangle.mul p N N a (tupleWord p N g) P)
    (fix : Γ ⊢[PRAAx] fixedAlong D W p N b z g a P) :
    Γ ⊢[PRAAx] cosetSum D W p N b z g ≐ scalarZero := by
  have hp := hf.andE₁
  have c := extendFrame_basis hf (le_of_lt ha) hP fP
  have i := frameTuple_read hf (mul_lt _ _ _ _ _ (le_trans Common.one_le_two hp))
    (frameTest_mul hp c.andE₁ (tupleWord_frame hf hg) (frameTest_of c.andE₂.andE₁ c.andE₂.andE₂))
  have j := frameTuple_read hf c.andE₂.andE₁ (frameTest_of c.andE₁ (basisChange_reverse hp c))
  exact invariant_grid_zero hf hl ha hb hP c incl act i.andE₁ j.andE₁ i.andE₂ j.andE₂ v
    (fixedAlong_between hf (le_of_lt ha) hb hg hP c (horizontal_first _ hp (eq_add_of_le (le_of_lt ha)) hP)
      i.andE₁ j.andE₁ i.andE₂ j.andE₂ fix)

#print axioms invariant_grid_zero
#print axioms invariant_coset_zero

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
