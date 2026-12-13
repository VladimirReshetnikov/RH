import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullChoicesWalk

/-! When the rows enumerate the actual polynomial coefficients, each
path step multiplies by the corresponding filtered row sum. -/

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
open RationalPolynomialBuffersGaussianEmbedding (padded_inside)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def rowCoefficients (f : PTm 3) (M x A N : PTm n) :=
  Fm.all (lt (var 0) (succ (Syn.shift N)) ⟶
    entry (Syn.shift A) (var 0) ≐ RationalFiniteFubini.row f (var 0) (Syn.shift M) (Syn.shift x))
ipra_subst rowCoefficients [Syn.subst_shift,Syn.shift_subst,RationalFiniteFubini.subst_row]

theorem row_coefficient (f : PTm 3) (M x A N j : PTm n)
    (h : Γ ⊢[PRAAx] rowCoefficients f M x A N)
    (hj : Γ ⊢[PRAAx] lt j (succ N)) :
    Γ ⊢[PRAAx] entry A j ≐ RationalFiniteFubini.row f j M x := by
  ipra_elim h at j with [hj] using [rowCoefficients,subst_entry,RationalFiniteFubini.subst_row]

theorem path_jump_step (f : PTm 3) (M x A N R v i : PTm n)
    (h : Γ ⊢[PRAAx] rowCoefficients f M x A N) :
    Γ ⊢[PRAAx] pathValue A N R v (succ i) (digit R v (succ i)) ≐
      multiply (pathValue A N R v i (digit R v i)) (RationalFiniteFubini.row
        (walkMatrix f) i M (walkData N R v x)) := by
  let d := digit R v i
  let e := digit R v (succ i)
  refine Prf.eqTrans ?_ (multiply_congr (.eqRefl _) (walk_row _ _ _ _ _ _ _).eqSymm)
  ipra_cases (jump_test N i d e) as [ok,bad] with [h]
  · refine (path_value_next _ _ _ _ _ _ ok.andE₂.andE₂).eqTrans (multiply_congr (.eqRefl _) ?_)
    exact (jump_live A N d e ok.andE₁).eqTrans ((padded_inside _ _ _ ok.andE₂.andE₁).eqTrans
      ((row_coefficient _ _ _ _ _ _ h ok.andE₂.andE₁).eqTrans (keep_jump _ _ _ _ _ ok).eqSymm))
  · refine Prf.eqTrans ?_ ((multiply_congr (.eqRefl _) (drop_jump _ _ _ _ _ bad)).eqTrans
      (multiply_zero_right _)).eqSymm
    ipra_cases (eq_or_ne (pathValue A N R v (succ i) e) scalarZero) as [z,nz] with [bad]
    · exact z
    have live := path_last A N R v i e nz
    ipra_cases (lt_or_le (succ i*N) e) as [high,low] with [live,bad,nz]
    · exact path_value_outside _ _ _ _ _ _ high
    exact .botE _ (bad.impE (.andI live.andE₁ (.andI live.andE₂.andE₁ low)))

#print axioms row_coefficient
#print axioms path_jump_step

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
