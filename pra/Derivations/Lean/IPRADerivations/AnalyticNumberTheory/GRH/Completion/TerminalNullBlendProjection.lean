import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullBlendReal
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorLiftColumn
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullBlendAccuracy

/-! Read each real grid column using a weight that is independent of the retained word. -/

set_option autoImplicit false
set_option maxHeartbeats 1750000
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

def grid (m Q : PTm 1) : PTm 2 :=
  points (inst1 m (var 1)) (inst1 Q (var 1)) (var 0)

def adjusted (d F Q h : PTm 1) : PTm 2 :=
  let x := var 1
  multiply (inst1 h x) (fstT (MinorLift.weight (inst1 d x) (inst1 F x) (inst1 Q x) (var 0)))

theorem grid_at (m Q u : PTm 1) :
    inst2 (grid m Q) u (var 0) = points m Q u := by
  simp only [grid,inst2,subst_points,subst_inst1,Syn.subst_var,Matrix.cons_val_zero,
    Matrix.cons_val_one,slot_inst]

theorem adjusted_at (d F Q h u : PTm 1) :
    inst2 (adjusted d F Q h) u (var 0) = multiply h (fstT (MinorLift.weight d F Q u)) := by
  simp only [adjusted,inst2,subst_multiply,subst_fstT,MinorLift.subst_weight,subst_inst1,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,slot_inst]

theorem regroup (h w f z : PTm n) :
    Γ ⊢[PRAAx] multiply (multiply h w) (multiply f z) ≐
      multiply (multiply h f) (multiply w z) := by
  refine (multiply_associative _ _ _).eqTrans (Prf.eqTrans ?_ (multiply_associative _ _ _).eqSymm)
  exact multiply_congr (.eqRefl _) ((multiply_associative _ _ _).eqSymm.eqTrans
    ((multiply_congr (multiply_commutative _ _) (.eqRefl _)).eqTrans (multiply_associative _ _ _)))

def expansion (d D B v m Q F : PTm n) :=
  GaussianRationalFubini.columnFirst square (pw F Q) (pw m Q) (fullData d D B v m Q)

theorem grid_term (d D B v m Q F u : PTm n) :
    Γ ⊢[PRAAx] inst2 (realBody (GaussianRationalFubini.columnSumBody square))
      u (pairT (pw F Q) (fullData d D B v m Q)) ≐
        multiply (fstT (MinorLift.weight d F Q u)) (fstT (MinorSite.wordValue D (points m Q u) Q B v)) := by
  have read := (congrFst (MinorLift.column_at (Γ := Γ) d D B v m Q F u)).eqTrans
    (project_word D B v m Q u _)
  simpa only [realBody,inst2,subst_fstT] using read

#print axioms grid_at
#print axioms adjusted_at
#print axioms regroup
#print axioms grid_term

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.Blend
