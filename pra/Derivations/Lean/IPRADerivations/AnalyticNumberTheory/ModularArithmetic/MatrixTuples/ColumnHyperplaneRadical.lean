import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnDualCoset
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnLineRadical

/-! # Unconditional two-sided cancellation on hyperplane radicals -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.Minimal (degreeCode lowerCode)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular (field)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded hiding size
open LeanProofs.IPRA.Analysis
open GaussianRationalPermutationSum (range_at)
open RationalFiniteSum (sum)
open RationalGaussianEmbedding (scalarZero)
open RationalProjectedEnergy (cosetIndex cosetData)
open RationalSignedPairing (moved)
open PackedRectangle (size)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N m t i j g : PTm n}

theorem canonical_swap_coset (hf : Γ ⊢[PRAAx] field p N) (hn : Γ ⊢[PRAAx] N ≐ m+t)
    (hg : Γ ⊢[PRAAx] lt g (Tuple.total p N one)) :
    let f := moved leftRadical (tuplePacket degreeCode lowerCode)
    let y := tupleData p N (canonicalData p N)
    Γ ⊢[PRAAx] sum f (size p m t) (pairT (leftData p N m g) y) ≐
      sum f (size p t m) (pairT (leftData p N t (dualTuple p N m t g)) y) := by
  have a := dualTuple_read hf hn hg
  have v := (canonical_labels hf.andE₂.andE₂ hf.andE₂.andE₁).andE₁
  exact dual_coset_sum hf hn hg a.andE₁ a.andE₂ v

theorem hyperplane_coset_zero (hf : Γ ⊢[PRAAx] field p N) (hn : Γ ⊢[PRAAx] le two N)
    (hg : Γ ⊢[PRAAx] lt g (Tuple.total p N one)) :
    let m := monus N one
    Γ ⊢[PRAAx] sum (moved leftRadical (tuplePacket degreeCode lowerCode)) (size p m (monus N m))
      (pairT (leftData p N m g) (tupleData p N (canonicalData p N))) ≐ scalarZero := by
  have e := eq_add_of_le hf.andE₂.andE₁
  have a := e.eqTrans (IPRA.add_comm _ _)
  have r := (congrMonus e (.eqRefl _)).eqTrans (add_monus _ _)
  have hg' := (dualTuple_read hf a hg).andE₁
  exact (RationalSumSegments.sum_congr _ (congrAp2 powF r (.eqRefl _)) (.eqRefl _)).eqTrans
    ((canonical_swap_coset hf a hg).eqTrans (line_coset_zero hf hn hg'))

theorem canonical_hyperplane_radical (hf : Γ ⊢[PRAAx] field p N) (hn : Γ ⊢[PRAAx] le two N)
    (hi : Γ ⊢[PRAAx] lt i (Tuple.total p N one)) (hj : Γ ⊢[PRAAx] lt j (Tuple.total p N one)) :
    let m := monus N one
    let idx := cosetIndex radicalTupleAt (Tuple.permutation false)
    let x := cosetData i j (radicalData p N m) (Tuple.args p N one)
    Γ ⊢[PRAAx] sum (moved idx (tuplePacket degreeCode lowerCode)) (pw (pw p m) (monus N m))
      (pairT x (tupleData p N (canonicalData p N))) ≐ scalarZero := by
  have hg := range_at _ _ _ _ (Tuple.permutes_ranks hf.andE₁ hj).andE₁ hi
  have v := (canonical_labels hf.andE₂.andE₂ hf.andE₂.andE₁).andE₁
  exact (radical_rotate hf (Common.monus_le_self _ _) hi hj v).eqTrans (hyperplane_coset_zero hf hn hg)

#print axioms canonical_swap_coset
#print axioms hyperplane_coset_zero
#print axioms canonical_hyperplane_radical

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
