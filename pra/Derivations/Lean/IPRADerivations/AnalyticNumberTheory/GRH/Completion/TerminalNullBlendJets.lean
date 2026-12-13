import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullBlendTables

/-! Encode the divided-power pullback as a term in the sample index and model generator. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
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
open MinorSubst (volume directionKernel subst_directionKernel pullbackEntry subst_pullbackEntry
  pullbackTerms pullback_terms_at sourcePullback direction_row_jet)
open TerminalFillingTraceLabelCounts (degreeCounts)
open TerminalFillingKronecker (totalDegree)
open TerminalJetDivisibility (exponents_at factorial_terms_at)
open GaussianRationalSyntheticBounds (natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def jetEntry (d U L : PTm 1) (F : PTm 2) : PTm 2 :=
  let x := sndT (var 1)
  multiply (pullbackEntry (param d x) (param U x) (fstT (var 1)) (param L x) (var 0))
    (coeff F (var 0) x)

theorem jet_entry_at (d U L : PTm 1) (F : PTm 2) (j K x : PTm n) :
    Γ ⊢[PRAAx] inst2 (jetEntry d U L F) j (pairT K x) ≐
      multiply (pullbackEntry (param d x) (param U x) K (param L x) j) (coeff F j x) := by
  ipra_eval [jetEntry,subst_multiply,subst_pullbackEntry,subst_param,subst_coeff]

theorem jet_sum (d U K L : PTm 1) (F : PTm 2) (J x : PTm n) :
    Γ ⊢[PRAAx] sum (jetEntry d U L F) J (pairT (inst1 K x) x) ≐
      sum (pullbackTerms d U K L F) J x := by
  refine sum_eq _ _ _ _ _ ?_
  ipra_enter [_hj] using [subst_pairT,subst_inst1]
  rw [pullback_terms_at]
  exact jet_entry_at d U L F _ _ _

def jets (T D G C m Q b d i : PTm 1) (Z F : PTm 2) (J : PTm 1) : PTm 2 :=
  let x := var 1
  let U := volume Q b m
  let L := d * pw (succ d) U
  let Y := table (inst1 T x) (inst1 D x) Z (inst1 Q x)
  let K := directionKernel Y (inst1 G x) (inst1 C x) (inst1 m x) (inst1 Q x)
    (inst1 b x) (succ (inst1 d x)) (inst1 i x)
  sum (jetEntry d U L F) (inst1 J x) (pairT K x)

theorem jets_at {Δ : List (Fm PTm 1)} (T D G C m Q b d i : PTm 1) (Z F : PTm 2) (J t : PTm 1) :
    Δ ⊢[PRAAx] inst2 (jets T D G C m Q b d i Z F J) t (var 0) ≐
      sourcePullback (table T D (inst2 Z t (var 0)) Q) G C m Q b d i F J := by
  let Y := table T D (inst2 Z t (var 0 : PTm 1)) Q
  let K := directionKernel Y G C m Q b (succ d) i
  let U := volume Q b m
  have h := jet_sum (Γ := Δ) d U K (d * pw (succ d) U) F J (var 0)
  simp only [slot_inst] at h
  simp only [jets,inst2,subst_sum,subst_inst1,subst_pairT,subst_directionKernel,subst_table,PTm.subst_succ,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,slot_inst]
  exact h

#print axioms jet_entry_at
#print axioms jet_sum
#print axioms jets_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.Blend
