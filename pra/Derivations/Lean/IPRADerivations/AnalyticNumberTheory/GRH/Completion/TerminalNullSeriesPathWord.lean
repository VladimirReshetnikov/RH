import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesPathCosts

/-! Accumulate coefficient lower bounds in the order of the word.
The bounds are attached to the input columns, independent of the sample. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open RationalPrimeValuation (nonzero subst_nonzero value_multiply subst_value)
open RationalArithmetic (multiply subst_multiply)
open RationalAlgebra (multiply_congr multiply_commutative)
open TerminalJetExponential (scalar)
open PolynomialBisection (zle_add zle_congr zle_refl)
open Primes (prime)
local notation "ν" => RationalPrimeValuation.value
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open RationalGaussianEmbedding (scalarZero scalarOne subst_scalarZero subst_scalarOne)
open RationalArithmetic (multiply subst_multiply select subst_select select_zero select_one)
open RationalAlgebra (multiply_congr)
open TerminalJetExponential (multiply_zero_left multiply_zero_right)
open RationalScalarDeterminantGaussianEmbedding (product_zero product_succ)
open Totatives (sg_lt sg_le)
open TerminalFillingKronecker (totalDegree)
open RationalPrimeValuation (value_of_representation)
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_ofNat)
open Valuation (val)
open ValuationMul (val_one val_congr)
open LeanProofs.ConciseIPRA
variable {n : ℕ} {Γ : List (Fm PTm n)}

def atomCosts (p : PTm n) (C : PTm 3) (S L h w x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift h) ⟶ atomCost (Syn.shift p)
    (inst3 C (var 0) (digit (Syn.shift L) (Syn.shift w) (var 0)) (Syn.shift x))
    (entry (Syn.shift S) (var 0)))
ipra_subst atomCosts [Syn.subst_shift,Syn.shift_subst]

theorem atom_cost_base (p : PTm n) (C : PTm 3) (S L w x : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] atomCost p (pickProduct C L zero w x) (totalDegree S zero) := by
  unfold pickProduct totalDegree
  ipra_rw [product_zero,sum_zero] using [subst_atomCost]
  exact atom_cost_one _ hp

theorem atom_cost_word (p : PTm n) (C : PTm 3) (S L h w x : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hs : Γ ⊢[PRAAx] atomCosts p C S L h w x) :
    Γ ⊢[PRAAx] atomCost p (pickProduct C L h w x) (totalDegree S h) := by
  ipra_induct_upto h using [subst_atomCost,subst_pickProduct,totalDegree]
  · exact atom_cost_base _ C _ _ _ _ hp
  · ipra_step [ih,hj] with [hp,hs] using [subst_atomCost,subst_pickProduct,totalDegree,
      subst_atomCosts,Fermat.subst_prime]
    ipra_rw [pick_product_next,series_degree_succ] using [subst_atomCost]
    refine atom_cost_product _ _ _ _ _ hp ih ?_
    ipra_elim hs at (var 0) with [hj] using [atomCosts,subst_atomCost,subst_inst3,subst_digit,subst_entry]

#print axioms atom_cost_base
#print axioms atom_cost_word

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
