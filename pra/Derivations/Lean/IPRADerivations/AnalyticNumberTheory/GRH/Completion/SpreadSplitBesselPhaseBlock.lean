import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalLocatedSample
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselGridPermutation
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSplitPhasePermutation

/-! # The simultaneous sample in phase order

Identify the length of the grid and evaluate each entry using the
two assembled factors. The size formula here uses the actual tuple
orders in the middle coordinates. -/

set_option autoImplicit false
set_option maxHeartbeats 960000
set_option maxRecDepth 31000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open ModularArithmetic.ColumnFrames (tuple_order)
open SpreadDualVolume (dimension)
open SpreadSingular (field)
open GaussianMatrixEnergy (sampleBlock_locate)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalPermutationSum (contract subst_contract)
open RationalArgmin (rationalEq)
open RationalArithmetic (multiply)
open RationalDivision (rationalEq_trans rationalEq_of_eq)
open Rows.Labels (Valid repeats rank_spec)
open Rows (Labels)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q p r k f : PTm n}

def phaseCount (q p r k f : PTm n) := middleOrder q p k f*(repeats q p r k f*(q*p))

def phasePoint (q p r k f : PTm n) (y : Labels n) :=
  inst2 Rows.locate (y.rank q p r k f) (Rows.data q p r k f)

ipra_subst phaseCount [subst_middleOrder,Rows.Labels.subst_repeats]

variable (hq : Γ ⊢[PRAAx] field q (dimension r k)) (hp : Γ ⊢[PRAAx] field p (dimension r k))
    (hr : Γ ⊢[PRAAx] le one r) (hk : Γ ⊢[PRAAx] le one k) (hf : Γ ⊢[PRAAx] le one f)

include hq hp hk in
theorem phase_length (f : PTm n) :
    Γ ⊢[PRAAx] Rows.Labels.length q p r k f ≐ phaseCount q p r k f :=
  congrMul (congrMul (tuple_order f hq.andE₂.andE₂ hk) (tuple_order f hp.andE₂.andE₂ hk)) (.eqRefl _)

include hq hp hr hk hf

theorem phase_order :
    let h := phaseCount q p r k f
    Γ ⊢[PRAAx] contract Rows.Labels.order Rows.Labels.inverse h (Rows.Labels.args q p r k f) ⋏ cosetSize q p r k f ≐ h := by
  have e := phase_length (f := f) hq hp hk
  have a := Rows.Labels.permutation hq hp hr hk hf
  ipra_rw [e] at a using [subst_contract]
  exact .andI a ((Rows.Labels.length_eq hq hp hr hk hf).eqTrans e)

theorem phase_point_lt {y : Labels n} (h : Valid Γ q p r k f y) :
    Γ ⊢[PRAAx] lt (phasePoint q p r k f y) (Simultaneous.total q p (dimension r k) f) :=
  (Simultaneous.Samples.locate_spec (K := Rows.keep) (x := Rows.params q r k f)
    hq.andE₁ hp.andE₁ (Rows.size_pos r k f hp.andE₁) (rank_spec hq hp hr hk hf h).andE₁).andE₁

theorem phase_block {y z : Labels n} (a : Valid Γ q p r k f y) (b : Valid Γ q p r k f z) :
    let u := phasePoint q p r k f y
    let v := phasePoint q p r k f z
    let g := inst2 (Simultaneous.permutation true) u (pairT v (Simultaneous.args q p (dimension r k) f))
    Γ ⊢[PRAAx] rationalEq (cell (cosetBlock q p r k f) (y.rank q p r k f) (z.rank q p r k f))
      (multiply (density q p r k f)
        (multiply (axisValue false true q p r k f zero g) (axisValue true true q p r k f zero g))) :=
  rationalEq_trans (sampleBlock_locate (K := Rows.keep) (x := Rows.params q r k f)
    averageCoeff (averageData q p r k f) hq.andE₁ hp.andE₁ (Rows.size_pos r k f hp.andE₁)
    (rank_spec hq hp hr hk hf a).andE₁ (rank_spec hq hp hr hk hf b).andE₁)
    (rationalEq_of_eq (averageCoeff_at _ _ _ _ _ _))

#print axioms phase_length
#print axioms phase_order
#print axioms phase_point_lt
#print axioms phase_block

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
