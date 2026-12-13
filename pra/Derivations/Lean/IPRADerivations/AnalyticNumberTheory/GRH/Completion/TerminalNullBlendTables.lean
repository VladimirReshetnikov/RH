import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullBlendContract

/-! Sample the direction matrix and the associated retained weights at a common parameter. -/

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

variable {n : ℕ} {Γ : List (Fm PTm n)}

def param (p : PTm 1) (x : PTm n) := inst1 p x
ipra_subst param [subst_inst1]

def sampled (T D Q G C m b d : PTm 1) (Z : PTm 2) : PTm 3 :=
  let x := sndT (var 2)
  let z := coeff Z (fstT (var 2)) x
  matrixCell (table (param T x) (param D x) z (param Q x))
    (param G x) (param C x) (param m x) (param Q x) (param b x) (param d x) (var 0) (var 1)

theorem sampled_cell (T D Q G C m b d : PTm 1) (Z : PTm 2) (i j t x : PTm n) :
    Γ ⊢[PRAAx] value (sampled T D Q G C m b d Z) i j t x ≐
      matrixCell (table (param T x) (param D x) (coeff Z t x) (param Q x))
        (param G x) (param C x) (param m x) (param Q x) (param b x) (param d x) i j := by
  unfold value
  ipra_eval [sampled,subst_matrixCell,subst_table,subst_param,subst_coeff]

theorem sampled_at {Δ : List (Fm PTm 1)} (T D Q G C m b d : PTm 1) (Z : PTm 2) (i j t : PTm 1) :
    Δ ⊢[PRAAx] value (sampled T D Q G C m b d Z) i j t (var 0) ≐
      inst3 (MonomialValue.matrix (table T D (inst2 Z t (var 0)) Q) G C m Q b d) i j (var 0) := by
  have h := sampled_cell (Γ := Δ) T D Q G C m b d Z i j t (var 0)
  rw [MonomialValue.matrix_at]
  simp only [param,coeff,slot_inst] at h ⊢
  exact h

def retained (T D Q : PTm 1) (Z : PTm 2) : PTm 3 :=
  fstT (fixed (inst1 T (var 2)) (inst1 D (var 2)) (inst2 Z (var 0) (var 2))
    (inst1 Q (var 2)) (var 1))

theorem retained_at (T D Q : PTm 1) (Z : PTm 2) (t v : PTm 1) :
    inst3 (retained T D Q Z) t v (var 0) = fstT (fixed T D (inst2 Z t (var 0)) Q v) := by
  simp only [retained,inst3,subst_fstT,subst_fixed,subst_inst1,subst_inst2,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,
    slot_inst]

theorem retained_weight {Δ : List (Fm PTm 1)} (T D Q : PTm 1) (Z : PTm 2) (t v : PTm 1) :
    Δ ⊢[PRAAx] inst3 (retained T D Q Z) t v (var 0) ≐
      inst2 (scales weights (context T D (inst2 Z t (var 0)) Q)) v (var 0) := by
  rw [retained_at,ImageReadout.scales_at,slot_inst]
  exact (congrFst (MinorSource.weight_at _ _ _ _ _)).eqSymm

#print axioms sampled_cell
#print axioms sampled_at
#print axioms retained_at
#print axioms retained_weight

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.Blend
