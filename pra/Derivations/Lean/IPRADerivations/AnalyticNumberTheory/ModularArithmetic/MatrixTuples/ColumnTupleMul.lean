import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnTupleFrame
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnRadicalOrbit

/-! # Single-place tuple products and their packed readout -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular (field subst_field)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular (belongs_of_valid)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded hiding size subst_size
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum (range_at)
open PackedRectangle (size)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N g h i j b X Y : PTm n}

def tupleMul (p N g h : PTm n) :=
  inst2 (Tuple.permutation false) h (pairT g (Tuple.args p N one))

ipra_subst tupleMul [subst_inst2,Tuple.subst_args]

theorem tupleMul_lt (hf : Γ ⊢[PRAAx] field p N) (hg : Γ ⊢[PRAAx] lt g (Tuple.total p N one))
    (hh : Γ ⊢[PRAAx] lt h (Tuple.total p N one)) :
    Γ ⊢[PRAAx] lt (tupleMul p N g h) (Tuple.total p N one) :=
  range_at _ _ _ _ (Tuple.permutes_ranks hf.andE₁ hg).andE₁ hh

theorem tupleMul_eq (p N : PTm n) (a : Γ ⊢[PRAAx] g ≐ i) (b : Γ ⊢[PRAAx] h ≐ j) :
    Γ ⊢[PRAAx] tupleMul p N g h ≐ tupleMul p N i j :=
  congrInst2 _ b (congrPairT a (.eqRefl _))

private theorem index_code_eq (p N : PTm n) (e : Γ ⊢[PRAAx] g ≐ h) :
    Γ ⊢[PRAAx] Tuple.index p N one g ≐ Tuple.index p N one h := by
  ipra_rw [e] using [Tuple.subst_index]

theorem frameTuple_eq (p N : PTm n) (e : Γ ⊢[PRAAx] g ≐ h) :
    Γ ⊢[PRAAx] frameTuple p N g ≐ frameTuple p N h := by
  ipra_rw [e] using [subst_frameTuple]

theorem radicalTuple_eq (p N b : PTm n) (e : Γ ⊢[PRAAx] g ≐ h) :
    Γ ⊢[PRAAx] radicalTuple p N b g ≐ radicalTuple p N b h := by
  ipra_rw [e] using [subst_radicalTuple]

theorem frameTuple_tupleWord (hf : Γ ⊢[PRAAx] field p N)
    (hg : Γ ⊢[PRAAx] lt g (Tuple.total p N one)) :
    Γ ⊢[PRAAx] frameTuple p N (tupleWord p N g) ≐ g := by
  have e := matrix_code hf.andE₁ hf.andE₂.andE₁ (belongs_of_valid hf.andE₁ (Tuple.code_valid hg)).andE₁
  exact (index_code_eq p N e).eqTrans (Tuple.index_code hg)

theorem tupleWord_injective (hf : Γ ⊢[PRAAx] field p N)
    (hg : Γ ⊢[PRAAx] lt g (Tuple.total p N one)) (hh : Γ ⊢[PRAAx] lt h (Tuple.total p N one))
    (e : Γ ⊢[PRAAx] tupleWord p N g ≐ tupleWord p N h) : Γ ⊢[PRAAx] g ≐ h := by
  exact (frameTuple_tupleWord hf hg).eqSymm.eqTrans ((frameTuple_eq _ _ e).eqTrans (frameTuple_tupleWord hf hh))

theorem tupleMul_radical_move (X : PTm n) (hf : Γ ⊢[PRAAx] field p N)
    (hb : Γ ⊢[PRAAx] le b N) (hy : Γ ⊢[PRAAx] lt Y (size p b (monus N b))) :
    Γ ⊢[PRAAx] radicalTuple p N b (inst2 (radicalMove false) Y (pairT X (radicalArgs p N b))) ≐
      tupleMul p N (radicalTuple p N b X) (radicalTuple p N b Y) := by
  exact (radicalTuple_eq _ _ _ (radical_move _ _ _ _ _)).eqTrans (radical_tuple_product X hf hb hy)

#print axioms frameTuple_tupleWord
#print axioms tupleWord_injective
#print axioms tupleMul_radical_move

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames
