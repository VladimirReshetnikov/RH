import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullBlendNormalize

/-! Sum the corrected real weights against each accepted word, before taking prime congruences. -/

set_option autoImplicit false
set_option maxHeartbeats 1980000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.Blend

open_ipra
open LeanProofs.IPRA.Analysis
open RationalArithmetic (multiply subst_multiply)
open RationalAlgebra (multiply_congr multiply_commutative)
open RationalFiniteSum (sum subst_sum)
open RationalFiniteFubini (row column subst_row subst_column)
open GaussianRationalFubini (row_entry column_entry rowBody columnBody)
open TerminalJetChain (first second first_at second_at sum_eq)
open RationalFiniteFubini (rowFirst columnFirst row_sum_at column_sum_at fubini)
open TerminalJetChain (tensor row_value column_value)
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalModelInstances (all_iff)
open TerminalModelNumerals (Generated)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open MinorSource (table subst_table fixed subst_fixed context weights family width sites targets addressed)
open MinorAxis (setup)
open MonomialValue (matrixCell subst_matrixCell)
open TerminalFillingTraceLabelCounts (traceHeightSum)
open ImageReadout (inputs scales)
open GaussianRationalSyntheticBounds (natCode)
open Primes (prime)
open GaussianRationalHorner (qmul qzero)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_right)
open RationalGaussianEmbedding (scalarZero)
open RationalSumLinearity (scaledSum scaled_term sum_homogeneous)
open TerminalJetExponential (multiply_zero_right)
open ImageReadout (targetWeight masked_read scaled scaled_at scaled_agreement)
open MinorLift (points subst_points fullData square)
open MinorAxis (factors)
open RationalAlgebra (multiply_associative)
open RationalGaussianRealPart (realBody real_sum)

variable {Γ : List (Fm PTm 1)}

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

theorem adjusted_sum (g : Generated M x) (T d m h c v : PTm 1)
    (norm : (multiply h (fstT (factors T a.records a.Q)) ≐ natCode c) ∈ theory M x)
    (fit : a.fullFits v ∈ theory M x) :
    let R := retained T a.records a.Q (grid m a.Q)
    let W := adjusted d a.degree a.Q h
    (inst2 (averaged R W (pw m a.Q)) v (var 0) ≐
      multiply (natCode c) (fstT (expansion d a.records a.fullBase v m a.Q a.degree))) ∈ theory M x := by
  intro R W
  let A := realBody (GaussianRationalFubini.columnSumBody square)
  let y := pairT (pw a.degree a.Q) (fullData d a.records a.fullBase v m a.Q)
  rw [averaged_at,slot_inst]
  have eq : (column (first W R) v (pw m a.Q) (var 0) ≐
      scaledSum A (pw m a.Q) (natCode c) y) ∈ theory M x := by
    refine sum_in_model g _ _ _ _ _ ?_
    intro u _hu
    have ctx := prepend norm (prepend fit (by simp [Uses] : Uses (theory M x) []))
    exact close (maximal M x) ctx ((normalized_term a T d m h c v u
      (item ctx 0) (item ctx 1)).eqTrans (scaled_term _ _ _ _).eqSymm)
  have ctx := prepend eq (by simp [Uses] : Uses (theory M x) [])
  exact close (maximal M x) ctx ((item ctx 0).eqTrans ((sum_homogeneous _ _ _ _).eqTrans
    (multiply_congr (.eqRefl _) (real_sum _ _ _).eqSymm)))

#print axioms adjusted_sum

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.Blend
