import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullChoicesRead
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalSumConstants

/-! Split the selected product into a p-integral multiplier and the
product of the last factors. Both products traverse the same word. -/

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
open Primes (prime)
open TerminalJetExponential (coefficients subst_coefficients)
open RationalDeterminantPrimeIntegral (integral integral_multiply subst_integral)
open private integral_one integral_congr from
  IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalDeterminantPrimeIntegral
variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem multiply_pair_swap (a b c d : PTm n) :
    Γ ⊢[PRAAx] multiply (multiply a b) (multiply c d) ≐ multiply (multiply a c) (multiply b d) := by
  refine (multiply_associative _ _ _).eqTrans (Prf.eqTrans ?_ (multiply_associative _ _ _).eqSymm)
  exact multiply_congr (.eqRefl _) ((multiply_associative _ _ _).eqSymm.eqTrans
    ((multiply_congr (multiply_commutative _ _) (.eqRefl _)).eqTrans (multiply_associative _ _ _)))

def pickSplit (f g a : PTm 3) (p M i u x : PTm n) :=
  integral p (pickProduct g M i u x) ⋏
    pickProduct f M i u x ≐ multiply (pickProduct g M i u x) (pickProduct a M i u x)
ipra_subst pickSplit

def stepSplit (f g a : PTm 3) (p M u x j : PTm n) :=
  let t := digit M u j
  integral p (inst3 g j t x) ⋏ inst3 f j t x ≐ multiply (inst3 g j t x) (inst3 a j t x)
ipra_subst stepSplit

def stepsSplit (f g a : PTm 3) (p M i u x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift i) ⟶
    stepSplit f g a (Syn.shift p) (Syn.shift M) (Syn.shift u) (Syn.shift x) (var 0))
ipra_subst stepsSplit [Syn.subst_shift,Syn.shift_subst]

theorem pick_split_next (f g a : PTm 3) (p M i u x : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (ih : Γ ⊢[PRAAx] pickSplit f g a p M i u x)
    (s : Γ ⊢[PRAAx] stepSplit f g a p M u x i) :
    Γ ⊢[PRAAx] pickSplit f g a p M (succ i) u x := by
  refine .andI (integral_congr p (pick_product_next _ _ _ _ _)
    (integral_multiply _ _ _ hp ih.andE₁ s.andE₁)) ?_
  refine (pick_product_next _ _ _ _ _).eqTrans ((multiply_congr ih.andE₂ s.andE₂).eqTrans ?_)
  exact (multiply_pair_swap _ _ _ _).eqTrans
    (multiply_congr (pick_product_next _ _ _ _ _).eqSymm (pick_product_next _ _ _ _ _).eqSymm)

theorem pick_split (f g a : PTm 3) (p M i u x : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (h : Γ ⊢[PRAAx] stepsSplit f g a p M i u x) :
    Γ ⊢[PRAAx] pickSplit f g a p M i u x := by
  ipra_induct_upto i using [subst_pickSplit]
  · refine .andI (integral_congr p (product_zero _ _) (integral_one p hp)) ?_
    refine (product_zero _ _).eqTrans (Prf.eqTrans ?_
      (multiply_congr (product_zero _ _).eqSymm (product_zero _ _).eqSymm))
    exact (RationalSumConstants.multiply_one_right scalarOne
      (RationalNormalForm.normalize_well_formed _ _ (le_refl one))).eqSymm
  · ipra_step [ih,hj] with [hp,h] using [subst_pickSplit,subst_stepsSplit,Fermat.subst_prime]
    refine pick_split_next _ _ _ _ _ _ _ _ hp ih ?_
    ipra_elim h at (var 0) with [hj] using [stepsSplit,subst_stepSplit]

#print axioms multiply_pair_swap
#print axioms pick_split_next
#print axioms pick_split

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
