import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullChoicesLast
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullChoicesSplit

/-! Use bounded integrality of the coupling coefficients to select the
last occurrence of a live inner power at every exponential step. -/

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

def xiIntegralInputs (p N A B m : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶
    coefficients (Syn.shift p) (entry (Syn.shift A) (var 0)) (succ (Syn.shift N)) ⋏
    integral (Syn.shift p) (entry (Syn.shift B) (var 0)))
ipra_subst xiIntegralInputs [Syn.subst_shift,Syn.shift_subst]

theorem xi_integral_at (p N A B m a : PTm n) (h : Γ ⊢[PRAAx] xiIntegralInputs p N A B m)
    (ha : Γ ⊢[PRAAx] lt a m) :
    Γ ⊢[PRAAx] coefficients p (entry A a) (succ N) ⋏ integral p (entry B a) := by
  ipra_elim h at a with [ha] using [xiIntegralInputs,subst_coefficients,subst_integral,subst_entry]

theorem xi_pick_last (p N A J B m R v i u j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (ha : Γ ⊢[PRAAx] xiIntegralInputs p N A B m)
    (hu : Γ ⊢[PRAAx] lt u (pw (xiChoices p N J m) i))
    (h : Γ ⊢[PRAAx] neg (xiPick p N A J B m R v i u ≐ scalarZero))
    (hj : Γ ⊢[PRAAx] lt j i) :
    let L := repeatedCount p J m
    let t := digit (xiChoices p N J m) u j
    let k := jumpSize R v j
    let c := chosenMultiplier p N A J B L t
    let a := chosenValue p N A J L t k
    Γ ⊢[PRAAx] lt (chosenSlot N L t) m ⋏ lt (chosenDegree p N J L t k) (succ N) ⋏
      integral p c ⋏ inst3 (walkMatrix xiRows) j t (xiWalk p N A J B m R v) ≐ multiply c a := by
  intro L t k c a
  have ht := pick_digit_bound _ _ _ _ hu hj
  have hs := (xi_flat_choice N L m t ht).andE₁
  have input := xi_integral_at _ _ _ _ _ _ ha hs
  have jump := xi_pick_jump _ _ _ _ _ _ _ _ _ _ _ h hj
  have term := xi_flat_factor p N A J B L k t hp input.andE₁ input.andE₂ jump.andE₂.andE₂
  exact .andI hs (.andI term.andE₁ (.andI term.andE₂.andE₁
    (jump.andE₂.andE₁.eqTrans term.andE₂.andE₂)))

theorem xi_pick_step_split (p N A J B m R v i u j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (ha : Γ ⊢[PRAAx] xiIntegralInputs p N A B m)
    (hu : Γ ⊢[PRAAx] lt u (pw (xiChoices p N J m) i))
    (h : Γ ⊢[PRAAx] neg (xiPick p N A J B m R v i u ≐ scalarZero))
    (hj : Γ ⊢[PRAAx] lt j i) :
    Γ ⊢[PRAAx] stepSplit (walkMatrix xiRows) multiplierRows lastRows
      p (xiChoices p N J m) u (xiWalk p N A J B m R v) j := by
  have facts := (xi_pick_last _ _ _ _ _ _ _ _ _ _ _ hp ha hu h hj).andE₂.andE₂
  have e := multiplier_row (Γ := Γ) p N A J B m R v j (digit (xiChoices p N J m) u j)
  exact .andI (integral_congr p e facts.andE₁)
    (facts.andE₂.eqTrans (multiply_congr e.eqSymm (last_row _ _ _ _ _ _ _ _ _ _).eqSymm))

#print axioms xi_integral_at
#print axioms xi_pick_last
#print axioms xi_pick_step_split

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
