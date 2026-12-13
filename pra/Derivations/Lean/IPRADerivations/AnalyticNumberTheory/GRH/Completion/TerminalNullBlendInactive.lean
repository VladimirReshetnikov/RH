import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullBlendColumn

/-! Rejected words contribute zero for arbitrary rational weights, including an empty grid. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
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

variable {Γ : List (Fm PTm 1)}

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

theorem inactive (g : Generated M x) (T L v : PTm 1) (Z W : PTm 2)
    (bad : a.fullFits v ∉ theory M x) :
    (inst2 (averaged (retained T a.records a.Q Z) W L) v (var 0) ≐ scalarZero) ∈ theory M x := by
  rw [averaged_at,slot_inst]
  have off : neg (retainedFits a.Q a.fullBase a.records v) ∈ theory M x := bad
  have h : (column (first W (retained T a.records a.Q Z)) v L (var 0) ≐
      scaledSum W L scalarZero (var 0)) ∈ theory M x := by
    refine sum_in_model g _ _ _ _ _ ?_
    intro t _ht
    have ctx := prepend off (by simp [Uses] : Uses (theory M x) [])
    apply close (maximal M x) ctx
    refine (column_entry _ _ _ _).eqTrans (Prf.eqTrans ?_ (scaled_term _ _ _ _).eqSymm)
    rw [first_at,retained_at]
    refine Prf.eqTrans ?_ (multiply_commutative _ _)
    exact multiply_congr (.eqRefl _) ((congrFst ((qmul_congr (.eqRefl _)
      (MinorSource.scalar_bad a.records _ a.Q v (item ctx 0))).eqTrans (qmul_zero_right _))).eqTrans
        RationalGaussianRealPart.real_zero)
  have ctx := prepend h (by simp [Uses] : Uses (theory M x) [])
  exact close (maximal M x) ctx ((item ctx 0).eqTrans ((sum_homogeneous _ _ _ _).eqTrans
    ((multiply_commutative _ _).eqTrans (multiply_zero_right _))))

#print axioms inactive

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.Blend
