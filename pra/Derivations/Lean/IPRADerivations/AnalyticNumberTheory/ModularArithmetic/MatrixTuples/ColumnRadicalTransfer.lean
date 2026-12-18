import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnRadicalGrid

/-! # Transferring cancellation between two radicals by double summation -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular (field subst_field)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded hiding size subst_size subst_args
open LeanProofs.IPRA.Analysis
open RationalFiniteSum (sum subst_sum sum_well_formed)
open RationalGaussianEmbedding (scalarZero)
open RationalSignedPairing
open PackedRectangle (size subst_size)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N a b g h i j z L R : PTm n} {D W : PTm 2}

def allCosetsZero (D W : PTm 2) (p N a z : PTm n) :=
  Fm.all (lt (var 0) (Tuple.total (Syn.shift p) (Syn.shift N) one) ⟶
    cosetSum D W (Syn.shift p) (Syn.shift N) (Syn.shift a) (Syn.shift z) (var 0) ≐ scalarZero)

def cosetFixed (D W : PTm 2) (p N a b z g : PTm n) :=
  Fm.all (lt (var 0) (size (Syn.shift p) (Syn.shift a) (monus (Syn.shift N) (Syn.shift a))) ⟶
    cosetSum D W (Syn.shift p) (Syn.shift N) (Syn.shift b) (Syn.shift z)
      (tupleMul (Syn.shift p) (Syn.shift N)
        (radicalTuple (Syn.shift p) (Syn.shift N) (Syn.shift a) (var 0)) (Syn.shift g)) ≐
      cosetSum D W (Syn.shift p) (Syn.shift N) (Syn.shift b) (Syn.shift z) (Syn.shift g))

def cosetFixedBetween (D W : PTm 2) (p N a b z i j g : PTm n) :=
  Fm.all (lt (var 0) (size (Syn.shift p) (Syn.shift a) (monus (Syn.shift N) (Syn.shift a))) ⟶
    cosetSum D W (Syn.shift p) (Syn.shift N) (Syn.shift b) (Syn.shift z)
      (tupleMul (Syn.shift p) (Syn.shift N) (Syn.shift i)
        (tupleMul (Syn.shift p) (Syn.shift N)
          (radicalTuple (Syn.shift p) (Syn.shift N) (Syn.shift a) (var 0)) (Syn.shift j))) ≐
      cosetSum D W (Syn.shift p) (Syn.shift N) (Syn.shift b) (Syn.shift z) (Syn.shift g))

ipra_subst allCosetsZero [Syn.shift_subst,Syn.subst_shift,Tuple.subst_total,subst_cosetSum]
ipra_subst cosetFixed [Syn.shift_subst,Syn.subst_shift,subst_size,subst_cosetSum,subst_tupleMul,subst_radicalTuple]

theorem allCosetsZero_at (v : Γ ⊢[PRAAx] allCosetsZero D W p N a z)
    (hg : Γ ⊢[PRAAx] lt g (Tuple.total p N one)) :
    Γ ⊢[PRAAx] cosetSum D W p N a z g ≐ scalarZero := by
  ipra_elim v at g with [hg] using [allCosetsZero,subst_cosetSum,Tuple.subst_total]

theorem radical_transfer_between (hf : Γ ⊢[PRAAx] field p N)
    (ha : Γ ⊢[PRAAx] le a N) (hb : Γ ⊢[PRAAx] le b N)
    (hi : Γ ⊢[PRAAx] lt i (Tuple.total p N one)) (hj : Γ ⊢[PRAAx] lt j (Tuple.total p N one))
    (v : Γ ⊢[PRAAx] components D W p N z)
    (all : Γ ⊢[PRAAx] allCosetsZero D W p N a z)
    (fix : Γ ⊢[PRAAx] cosetFixedBetween D W p N a b z i j g) :
    Γ ⊢[PRAAx] cosetSum D W p N b z g ≐ scalarZero := by
  have u := le_trans Common.one_le_two hf.andE₁
  refine RationalFiniteFubini.constant_rows_zero (A := radicalGrid D W) (x := gridData p N a b z i j)
    (M := size p b (monus N b)) (PackedRectangle.zero_lt a (monus N a) u) (sum_well_formed _ _ _) ?_ ?_
  · ipra_enter [hy] using [RationalFiniteFubini.subst_row,subst_size,subst_gridData,subst_cosetSum]
    exact (radicalGrid_row _ _ _ _ _ _ _ _ _ _).eqTrans (fix.allOpen.wk.impE hy)
  · ipra_enter [_hx] with [hf,ha,hb,hi,hj,v,all] using [RationalFiniteFubini.subst_column,subst_size,subst_gridData,
      subst_field,Tuple.subst_total,subst_components,subst_allCosetsZero]
    exact (radicalGrid_column _ _ hf ha hb v hi hj).eqTrans
      (allCosetsZero_at all (tupleMul_lt hf (tupleMul_lt hf hj (radical_tuple_lt _ hf hb)) hi))

private theorem identity_tuple (hf : Γ ⊢[PRAAx] field p N) :
    let e := frameTuple p N (PackedRectangle.unit p N)
    Γ ⊢[PRAAx] lt e (Tuple.total p N one) ⋏ tupleWord p N e ≐ PackedRectangle.unit p N := by
  have a := PackedRectangle.unit_lt N (le_trans Common.one_le_two hf.andE₁)
  exact frameTuple_read hf a (PackedRectangle.frameTest_of a (PackedRectangle.unit_mul hf.andE₁ a))

private theorem identity_mul (hf : Γ ⊢[PRAAx] field p N)
    (hg : Γ ⊢[PRAAx] lt g (Tuple.total p N one)) :
    Γ ⊢[PRAAx] tupleMul p N (frameTuple p N (PackedRectangle.unit p N)) g ≐ g := by
  have e := identity_tuple hf
  exact tupleWord_injective hf (tupleMul_lt hf e.andE₁ hg) hg ((tupleWord_product hf e.andE₁ hg).eqTrans
    ((PackedRectangle.mul_eq _ _ _ _ e.andE₂ (.eqRefl _)).eqTrans
      (PackedRectangle.unit_mul hf.andE₁ (code_lt _ hf.andE₁ hf.andE₂.andE₁))))

theorem radical_transfer (hf : Γ ⊢[PRAAx] field p N)
    (ha : Γ ⊢[PRAAx] le a N) (hb : Γ ⊢[PRAAx] le b N)
    (hg : Γ ⊢[PRAAx] lt g (Tuple.total p N one)) (v : Γ ⊢[PRAAx] components D W p N z)
    (all : Γ ⊢[PRAAx] allCosetsZero D W p N a z) (fix : Γ ⊢[PRAAx] cosetFixed D W p N a b z g) :
    Γ ⊢[PRAAx] cosetSum D W p N b z g ≐ scalarZero := by
  refine radical_transfer_between hf ha hb (identity_tuple hf).andE₁ hg v all ?_
  unfold cosetFixedBetween
  ipra_enter [hy] with [hf,ha,hg] using [subst_field,Tuple.subst_total,subst_size,subst_cosetSum,
    subst_tupleMul,subst_radicalTuple,subst_frameTuple,PackedRectangle.subst_unit]
  exact (cosetSum_eq _ _ _ _ _ _ (identity_mul hf (tupleMul_lt hf (radical_tuple_lt _ hf ha) hg))).eqTrans
    (fix.allOpen.wk.impE hy)

theorem cosetSum_double (hf : Γ ⊢[PRAAx] field p N) (hb : Γ ⊢[PRAAx] le b N)
    (v : Γ ⊢[PRAAx] components D W p N z) (hg : Γ ⊢[PRAAx] lt g (Tuple.total p N one))
    (hh : Γ ⊢[PRAAx] lt h (Tuple.total p N one)) (hl : Γ ⊢[PRAAx] lt L (size p b (monus N b)))
    (e : Γ ⊢[PRAAx] tupleWord p N h ≐ PackedRectangle.mul p N N N
      (PackedRectangle.mul p N N N (radicalCode p N b L) (tupleWord p N g)) (radicalCode p N b R)) :
    Γ ⊢[PRAAx] cosetSum D W p N b z h ≐ cosetSum D W p N b z g := by
  have l := radical_tuple_lt L hf hb
  have r := radical_tuple_lt R hf hb
  have a := tupleMul_lt hf l hg
  have c := (tupleWord_product hf l hg).eqTrans
    (PackedRectangle.mul_eq _ _ _ _ (radical_tuple_code _ hf hb) (.eqRefl _))
  have k := (tupleWord_product hf a r).eqTrans
    (PackedRectangle.mul_eq _ _ _ _ c (radical_tuple_code _ hf hb))
  have eq := tupleWord_injective hf hh (tupleMul_lt hf a r) (e.eqTrans k.eqSymm)
  exact (cosetSum_eq _ _ _ _ _ _ eq).eqTrans
    ((cosetSum_right _ _ _ R hf hb a).eqTrans (cosetSum_left hf hb v hg hl))

#print axioms radical_transfer_between
#print axioms radical_transfer
#print axioms cosetSum_double

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
