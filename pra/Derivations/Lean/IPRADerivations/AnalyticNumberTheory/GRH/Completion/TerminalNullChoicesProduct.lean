import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullChoicesInputs

/-! The coefficient of the outer power is a sum of products. A live
product has one p-integral multiplier and precisely one final
coupling coefficient per exponential slot. -/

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

theorem xi_pick_split (p N A J B m R v i u : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (ha : Γ ⊢[PRAAx] xiIntegralInputs p N A B m)
    (hu : Γ ⊢[PRAAx] lt u (pw (xiChoices p N J m) i))
    (h : Γ ⊢[PRAAx] neg (xiPick p N A J B m R v i u ≐ scalarZero)) :
    Γ ⊢[PRAAx] pickSplit (walkMatrix xiRows) multiplierRows lastRows
      p (xiChoices p N J m) i u (xiWalk p N A J B m R v) := by
  apply pick_split _ _ _ _ _ _ _ _ hp
  unfold stepsSplit
  ipra_enter [hj] with [hp,ha,hu,h] using [subst_xiIntegralInputs,subst_stepSplit,subst_xiChoices,
    subst_xiWalk,subst_xiPick,subst_scalarZero,Fermat.subst_prime]
  exact xi_pick_step_split _ _ _ _ _ _ _ _ _ _ _ hp ha hu h hj

def xiOuterTerm (p N A J B m R i k t : PTm n) :=
  let M := xiChoices p N J m
  inst2 (rectangleBody (pathChoiceMatrix xiRows)) t
    (pairT (pw M i) (pairRouteData M (xiRowsData p N A J B m) N R i k))
ipra_subst xiOuterTerm

theorem xi_outer_live (p N A J B m R i k t : PTm n)
    (h : Γ ⊢[PRAAx] neg (xiOuterTerm p N A J B m R i k t ≐ scalarZero)) :
    let M := xiChoices p N J m
    let v := routeWord M R i k t
    let u := picksWord M i t
    let z := xiPick p N A J B m R v i u
    Γ ⊢[PRAAx] digit R v zero ≐ zero ⋏ xiOuterTerm p N A J B m R i k t ≐ z ⋏
      neg (z ≐ scalarZero) := by
  intro M v u z
  have e := decode_term (Γ := Γ) xiRows M (xiRowsData p N A J B m) N R i k t
  have live := path_choice_live xiRows M (xiRowsData p N A J B m) N R v i u
    (.impI (h.wk.impE (e.wk.eqTrans Prf.hyp0)))
  exact .andI live.andE₁ (.andI (e.eqTrans live.andE₂.andE₁) live.andE₂.andE₂)

theorem xi_outer_split (p N A J B m R i k t : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (ha : Γ ⊢[PRAAx] xiIntegralInputs p N A B m)
    (ht : Γ ⊢[PRAAx] lt t (pw R i * pw (xiChoices p N J m) i)) (hk : Γ ⊢[PRAAx] lt k R)
    (h : Γ ⊢[PRAAx] neg (xiOuterTerm p N A J B m R i k t ≐ scalarZero)) :
    let M := xiChoices p N J m
    let x := xiWalk p N A J B m R (routeWord M R i k t)
    let u := picksWord M i t
    let c := pickProduct multiplierRows M i u x
    Γ ⊢[PRAAx] integral p c ⋏
      xiOuterTerm p N A J B m R i k t ≐ multiply c (pickProduct lastRows M i u x) := by
  intro M x u c
  have a := (xi_outer_live _ _ _ _ _ _ _ _ _ _ h).andE₂
  have b := xi_pick_split _ _ _ _ _ _ _ _ _ _ hp ha
    (decode_words _ _ _ _ _ ht hk).andE₂ a.andE₂
  exact .andI b.andE₁ (a.andE₁.eqTrans b.andE₂)

#print axioms xi_pick_split
#print axioms xi_outer_live
#print axioms xi_outer_split

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
