import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullChoicesGuard

/-! Each row of the walk matrix lists the summands of the relevant
series coefficient when the degree jump is allowed, and zeros otherwise. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open LeanProofs.IPRA.Foundations.RuntimeWordAppend (append subst_append digit_new digit_before)
open RationalGaussianEmbedding (scalarZero scalarOne subst_scalarZero subst_scalarOne)
open RationalArithmetic (select subst_select select_zero select_one multiply subst_multiply)
open RationalAlgebra (multiply_congr multiply_commutative multiply_associative)
open TerminalJetExponential (multiply_zero_left multiply_zero_right)
open RationalFiniteSum (subst_sum sum_well_formed)
open TerminalJetChain (sum_of_zero)
open GaussianRationalTupleExpansion (choiceBody choiceData choice_body_at subst_choiceData tupleData subst_tupleData)
open RationalScalarDeterminantGaussianEmbedding (product_zero product_succ)
open RationalFiniteFubini (subst_column)
open GaussianRationalFubini (row_body_at row_entry)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def walkData (N R v x : PTm n) := pairT (pairT N R) (pairT v x)
ipra_subst walkData

def walkEntry (f : PTm 3) (N i d e t x : PTm n) :=
  keepJump N i d e (inst3 f (monus e d) t x)
ipra_subst walkEntry

def walkMatrix (f : PTm 3) : PTm 3 :=
  let y := var 2
  let N := fstT (fstT y)
  let R := sndT (fstT y)
  let v := fstT (sndT y)
  let x := sndT (sndT y)
  walkEntry f N (var 0) (digit R v (var 0)) (digit R v (succ (var 0))) (var 1) x

theorem walk_matrix_at (f : PTm 3) (N R v i t x : PTm n) :
    Γ ⊢[PRAAx] inst3 (walkMatrix f) i t (walkData N R v x) ≐
      walkEntry f N i (digit R v i) (digit R v (succ i)) t x := by
  ipra_eval [walkData,walkMatrix,subst_walkEntry,subst_digit]

theorem walk_row (f : PTm 3) (N R v i M x : PTm n) :
    let d := digit R v i
    let e := digit R v (succ i)
    Γ ⊢[PRAAx] RationalFiniteFubini.row (walkMatrix f) i M (walkData N R v x) ≐
      keepJump N i d e (RationalFiniteFubini.row f (monus e d) M x) := by
  intro d e
  ipra_cases (jump_test N i d e) as [ok,bad]
  · refine Prf.eqTrans ?_ (keep_jump _ _ _ _ _ ok).eqSymm
    unfold d e at ok ⊢
    refine TerminalJetChain.sum_eq _ _ _ _ _ ?_
    ipra_enter [_ht] with [ok] using [subst_jumpAllowed,subst_digit,subst_pairT,subst_walkData]
    rw [← row_body_at,← row_body_at]
    refine (row_entry _ _ _ _).eqTrans ((walk_matrix_at _ _ _ _ _ _ _).eqTrans ?_)
    exact (keep_jump _ _ _ _ _ ok).eqTrans (row_entry _ _ _ _).eqSymm
  · refine Prf.eqTrans ?_ (drop_jump _ _ _ _ _ bad).eqSymm
    unfold d e at bad ⊢
    refine sum_of_zero _ _ _ ?_
    ipra_enter [_ht] with [bad] using [subst_jumpAllowed,subst_digit,subst_pairT,subst_walkData]
    rw [← row_body_at]
    exact (row_entry _ _ _ _).eqTrans ((walk_matrix_at _ _ _ _ _ _ _).eqTrans (drop_jump _ _ _ _ _ bad))

#print axioms walk_matrix_at
#print axioms walk_row

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
