import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesCoefficient

/-! Locate each live selection in the input coefficient table. Its
entry is nonzero, its two indices satisfy the degree bounds, and
the coupling and power exponents satisfy the joint digit cutoff. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open RationalGaussianEmbedding (scalarZero scalarOne subst_scalarZero subst_scalarOne)
open RationalArithmetic (select subst_select select_zero select_one multiply subst_multiply)
open RationalAlgebra (multiply_congr multiply_commutative multiply_associative)
open TerminalJetExponential (multiply_zero_left multiply_zero_right)
open Primes (prime)
open TerminalFillingKronecker (totalDegree)
open private degreeBody degree_body_at from IPRADerivations.Foundations.KroneckerSubstitution
open private input_next from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullGradedProduct
open Primes (prime)
open TerminalJetExponential (coefficients subst_coefficients)
open RationalDeterminantPrimeIntegral (integral integral_multiply subst_integral)
open private integral_one integral_congr from
  IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalDeterminantPrimeIntegral
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open RationalScalarDeterminantGaussianEmbedding (product_zero product_succ)
variable {n : ℕ} {Γ : List (Fm PTm n)}

def spotChoice (p N J m R i t j : PTm n) :=
  let M := xiChoices p N J m
  digit M (cellWord M R i t) j
ipra_subst spotChoice

def spotSlot (p N J m R i t j : PTm n) :=
  chosenSlot N (repeatedCount p J m) (spotChoice p N J m R i t j)
ipra_subst spotSlot

def spotDegree (p N J m R k i t j : PTm n) :=
  let M := xiChoices p N J m
  let w := mixWidth M R i
  let v := routeWord M R i (monus k (quo t w)) (rem t w)
  chosenDegree p N J (repeatedCount p J m) (spotChoice p N J m R i t j) (jumpSize R v j)
ipra_subst spotDegree

def seriesSpot (p N A E J m k a z : PTm n) :=
  lt a m ⋏ lt z (succ N) ⋏ lt (entry E a + entry J a) (slotDigits p k) ⋏
    neg (entry (entry A a) z ≐ scalarZero)
ipra_subst seriesSpot

theorem cell_spot (p D I W N A E J B m R k r i t j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (ha : Γ ⊢[PRAAx] xiIntegralInputs p N A B m)
    (he : Γ ⊢[PRAAx] couplingInputs p N A E m) (hk : Γ ⊢[PRAAx] lt k R)
    (h : Γ ⊢[PRAAx] neg (xiCell p D I W N A J B m R k r i t ≐ scalarZero))
    (hj : Γ ⊢[PRAAx] lt j i) :
    let a := spotSlot p N J m R i t j
    let z := spotDegree p N J m R k i t j
    let x := cellWalk p N A J B m R k i t
    Γ ⊢[PRAAx] seriesSpot p N A E J m k a z ⋏
      inst3 lastRows j (spotChoice p N J m R i t j) x ≐ entry (entry A a) z := by
  intro a z x
  have read := xi_cell_slot _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp ha he hk h hj
  refine .andI (.andI read.andE₁ (.andI read.andE₂.andE₁
    (.andI read.andE₂.andE₂.andE₁ ?_))) read.andE₂.andE₂.andE₂
  let M := xiChoices p N J m
  let w := mixWidth M R i
  let d := quo t w
  let b := rem t w
  let v := routeWord M R i (monus k d) b
  have cell := series_cell_live _ _ _ _ _ _ _ _ _ _ _ _ h
  have q := mixed_live p N A J B m W R i k d b cell.andE₂.andE₂.andE₂.andE₂
  have outer := (xi_outer_live _ _ _ _ _ _ _ _ _ _ q.andE₂.andE₂).andE₂.andE₂
  have hu := (decode_words M R i (monus k d) b cell.andE₂.andE₁
    (lt_of_le_of_lt (Common.monus_le_self k d) hk)).andE₂
  exact selected_entry_live p N A J B m R v i (cellWord M R i t) j hp ha hu outer hj

#print axioms cell_spot

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
