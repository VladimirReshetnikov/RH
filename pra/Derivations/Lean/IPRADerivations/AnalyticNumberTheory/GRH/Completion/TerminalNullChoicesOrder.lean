import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullChoicesSlot

/-! The selected entry is itself nonzero. Its degree is at least
p^e + 1, even when its coupling occurs with exponent one. -/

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
open GaussianRationalFubini (row_body_at row_entry)
open RationalFiniteFubini (rowFirst row_sum_at)
open GaussianRationalFiniteProduct (offset_at)
open RationalSumSegments (sum_congr)
open RationalGaussianRealPart (rational_sum_zero)
open LeanProofs.IPRA.Foundations.RuntimeWordAppend (divide_unique)

open RationalPolynomialPowers (power subst_power)
open RationalPolynomialProductGaussianEmbedding
  (coefficient contribution contribution_inside contribution_outside subst_contribution
    contribution_body_at)
open GaussianRationalPolynomialProduct (subst_data)
open RationalSumLinearity (scaled_term sum_homogeneous scaledBody scaledSum)
open TerminalJetExponential (residue subst_residue subst_scalar summand series)
open Primes (prime)
open TerminalJetExponential (coefficients subst_coefficients)
open RationalDeterminantPrimeIntegral (integral integral_multiply subst_integral)
open private integral_one integral_congr from
  IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalDeterminantPrimeIntegral
variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem selected_entry_live (p N A J B m R v i u j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (ha : Γ ⊢[PRAAx] xiIntegralInputs p N A B m)
    (hu : Γ ⊢[PRAAx] lt u (pw (xiChoices p N J m) i))
    (h : Γ ⊢[PRAAx] neg (xiPick p N A J B m R v i u ≐ scalarZero)) (hj : Γ ⊢[PRAAx] lt j i) :
    let t := digit (xiChoices p N J m) u j
    Γ ⊢[PRAAx] neg (chosenValue p N A J (repeatedCount p J m) t (jumpSize R v j) ≐ scalarZero) := by
  intro t
  have e := (xi_pick_last _ _ _ _ _ _ _ _ _ _ _ hp ha hu h hj).andE₂.andE₂.andE₂
  have live := pick_product_live (walkMatrix xiRows) (xiChoices p N J m) i j u
    (xiWalk p N A J B m R v) h hj
  exact .impI (live.wk.impE (e.wk.eqTrans
    ((multiply_congr (.eqRefl _) Prf.hyp0).eqTrans (multiply_zero_right _))))

theorem selected_entry_order (p N A E J B m R v i u j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (ha : Γ ⊢[PRAAx] xiIntegralInputs p N A B m)
    (he : Γ ⊢[PRAAx] couplingInputs p N A E m)
    (hu : Γ ⊢[PRAAx] lt u (pw (xiChoices p N J m) i))
    (h : Γ ⊢[PRAAx] neg (xiPick p N A J B m R v i u ≐ scalarZero)) (hj : Γ ⊢[PRAAx] lt j i) :
    let t := digit (xiChoices p N J m) u j
    let L := repeatedCount p J m
    let a := chosenSlot N L t
    let z := chosenDegree p N J L t (jumpSize R v j)
    Γ ⊢[PRAAx] le (pw p (entry E a) + one) z := by
  intro t L a z
  have b := xi_pick_last _ _ _ _ _ _ _ _ _ _ _ hp ha hu h hj
  have hs := b.andE₁
  have hz := b.andE₂.andE₁
  have live := selected_entry_live _ _ _ _ _ _ _ _ _ _ _ hp ha hu h hj
  have order : Γ ⊢[PRAAx] TerminalJetExponential.starts (entry A a) (succ N) (pw p (entry E a) + one) := by
    ipra_elim he at a with [hs] using [couplingInputs,TerminalJetExponential.subst_starts,subst_entry]
  ipra_cases (lt_or_le z (pw p (entry E a) + one)) as [bad,ok] with [hz,order,live]
  · exact .botE _ (live.impE (TerminalJetExponential.starts_at _ _ _ _ order hz bad))
  exact ok

#print axioms selected_entry_live
#print axioms selected_entry_order

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
