import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullBlendProjection
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLocalCoefficient

/-! Project Gaussian agreement and cancel the fixed source factor inside each live contribution. -/

set_option autoImplicit false
set_option maxHeartbeats 2050000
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

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem real_agree {p k a b : PTm n} (h : Γ ⊢[PRAAx] qAgrees p k a b) :
    Γ ⊢[PRAAx] agreesAt p k (fstT a) (fstT b) :=
  SpreadCodedPAdicIntegrality.sDivisible_congr p k
    ((RationalGaussianRealPart.real_add a (GaussianRationalMetric.qnegative b)).eqTrans
      (RationalAlgebra.add_congr (.eqRefl _) (fst_pair _ _))) h.andE₁

theorem scale_agreement (p k a b c : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] qAgrees p k a b) :
    Γ ⊢[PRAAx] agreesAt p k (multiply (natCode c) (fstT a)) (multiply (natCode c) (fstT b)) :=
  agree_integral_factor hp (TerminalLocalCoefficient.integer p (ZT.ofNat c) hp) (real_agree h)

variable {Δ : List (Fm PTm 1)} (a : FamilyNetwork 1)

theorem normalized_term (T d m h c v u : PTm 1)
    (norm : Δ ⊢[PRAAx] multiply h (fstT (factors T a.records a.Q)) ≐ natCode c)
    (fit : Δ ⊢[PRAAx] a.fullFits v) :
    let R := retained T a.records a.Q (grid m a.Q)
    let W := adjusted d a.degree a.Q h
    let y := pairT (pw a.degree a.Q) (fullData d a.records a.fullBase v m a.Q)
    Δ ⊢[PRAAx] inst2 (columnBody (first W R)) u (pairT v (var 0)) ≐
      multiply (natCode c)
        (inst2 (realBody (GaussianRationalFubini.columnSumBody square)) u y) := by
  intro R W y
  refine (column_entry _ _ _ _).eqTrans ?_
  unfold W R
  rw [first_at,adjusted_at,retained_at,grid_at]
  have read := (congrFst (qmul_congr (.eqRefl (factors T a.records a.Q))
    (MinorSource.scalar_good a.records (points m a.Q u) a.Q v fit))).eqTrans
      (project_word a.records a.fullBase v m a.Q u _)
  refine (multiply_congr (.eqRefl _) read).eqTrans ((regroup _ _ _ _).eqTrans ?_)
  exact multiply_congr norm (grid_term _ _ _ _ _ _ _ _).eqSymm

#print axioms real_agree
#print axioms scale_agreement
#print axioms normalized_term

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.Blend
