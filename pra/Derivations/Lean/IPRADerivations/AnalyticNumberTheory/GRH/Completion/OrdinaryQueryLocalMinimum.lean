import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQuerySampleSelection
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.AbsolutePrimeSupport

/-! # Minimality of the sampled product after dividing by the lift

Given a competing product Q, choose the cutoff above its denominator
and the far threshold. Each relevant prime may use a different
rational factorization of Q. The common divisor can have arbitrary
prime factors. -/

set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 54000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra


open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GeneratedModels (Generated theory mem_and_iff mem_or_iff of_derivation)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open OrdinaryInvolutionQueryRule (Request)
open Primes (prime)
open RationalArgmin (rationalEq)
open RationalArithmetic (multiply)
open RationalDivision (divide rationalEq_multiply_one_right)
open RationalGaussianEmbedding (scalarOne)
open RationalPrimeValuation (absCross absCross_divide_of_support nonzero value congr_value
  value_multiply nonzero_left nonzero_right prescribed_at prescribed_outside value_nonnegative_of_lt)
open RationalSupMetric (denominatorOf)

variable {D : PRAModel} {x : D.V} {Γ : List (Fm PTm 1)} (q : Request) (r v e M Q : PTm 1)

def comparisonLimit := succ ((principalData q q.tailOrder one).far + denominatorOf Q)

def minimumProduct := sampleProduct q r v e M (comparisonLimit q Q)

def comparisonPrime (p : PTm 1) :=
  let w := clearingPair q r v e Q scalarOne
  lt p (comparisonLimit q Q) ⋏ dvd p (absCross (minimumProduct q r v e M Q) Q) ⋏ sampleSupport q w p

def requiredOrder (p : PTm 1) := (sampleOrders q r v e M).subst ![p,var 0]

def localSplit (p g y : PTm 1) :=
  zle (requiredOrder q r v e M p) (value p g + value p y)

def splitAt (Ω : Set (Fm PTm 1)) (p : PTm 1) : Prop :=
  ∃ g y, rationalEq (multiply g y) Q ∈ Ω ∧ localSplit q r v e M p g y ∈ Ω

theorem localSplit_of_sample {p g y : PTm 1} (hp : Γ ⊢[PRAAx] prime p)
    (paid : let z := principalData q q.tailOrder one
            Γ ⊢[PRAAx] (clearingPair q r v e g y).sampledValue q M
              (pw p (enlargedCharge q e p)) (e*z.lifts*z.rank) p) :
    Γ ⊢[PRAAx] localSplit q r v e M p g y := by
  have early : Γ ⊢[PRAAx] lt p (succ p) := le_refl _
  have read := prescribed_at (sampleOrders q r v e M) (var 0) (succ p) hp early
  exact IntOrder.zle_congr (ZT.toZ_eq read) rfl
    (sample_product_minimal q r v e M (succ p) g y hp early paid)

theorem minimum_of_split {p g y : PTm 1} (hp : Γ ⊢[PRAAx] prime p)
    (early : Γ ⊢[PRAAx] lt p (comparisonLimit q Q)) (nz : Γ ⊢[PRAAx] nonzero Q)
    (eq : Γ ⊢[PRAAx] rationalEq (multiply g y) Q) (paid : Γ ⊢[PRAAx] localSplit q r v e M p g y) :
    Γ ⊢[PRAAx] zle (value p (minimumProduct q r v e M Q)) (value p Q) := by
  have a := congr_value p _ _ hp nz eq
  have b := value_multiply p g y hp (nonzero_left a.andE₁) (nonzero_right a.andE₁)
  have read := prescribed_at (sampleOrders q r v e M) (var 0) _ hp early
  exact IntOrder.zle_congr (ZT.toZ_eq read).symm
    ((ZT.toZ_eq b.andE₂).symm.trans (ZT.toZ_eq a.andE₂)) paid

theorem minimum_quotient {Z : PTm 1} (gen : Generated D x)
    (nz : nonzero Q ∈ theory D x) (hz : nonzero Z ∈ theory D x)
    (localData : ∀ p, prime p ∈ theory D x → comparisonPrime q r v e M Q p ∈ theory D x →
      splitAt q r v e M Q (theory D x) p) :
    let X := minimumProduct q r v e M Q
    le (absCross (divide X Z) (divide Q Z)) (absCross (divide Q Z) (divide X Z)) ∈ theory D x := by
  intro X
  have nx : nonzero X ∈ theory D x := of_derivation .nil (sample_product_nonzero _ _ _ _ _ _)
  refine absCross_divide_of_support gen nx nz hz ?_
  intro p hp hd
  rcases mem_or_iff.mp (of_derivation (M := D) (x := x) .nil (lt_or_le p (comparisonLimit q Q)))
    with early | late
  · let w := clearingPair q r v e Q scalarOne
    have pair : splitAt q r v e M Q (theory D x) p := by
      by_cases h : sampleSupport q w p ∈ theory D x
      · exact localData p hp (mem_and_iff.mpr ⟨early,mem_and_iff.mpr ⟨hd,h⟩⟩)
      let z := principalData q q.tailOrder one
      have paid := sample_of_support q w M (pw p (enlargedCharge q e p)) (e*z.lifts*z.rank) hp
        (fun a => (h a).elim)
      refine ⟨Q,scalarOne,of_derivation .nil (rationalEq_multiply_one_right Q),?_⟩
      ipra_derive [hp,paid]
      exact localSplit_of_sample q r v e M hp paid
    obtain ⟨g,y,eq,paid⟩ := pair
    ipra_derive [hp,early,nz,eq,paid]
    exact minimum_of_split q r v e M Q hp early nz eq paid
  ipra_derive [hp,late]
  have z := prescribed_outside (sampleOrders q r v e M) (var 0)
    (comparisonLimit q Q) hp late
  exact IntOrder.zle_congr (ZT.toZ_eq z).symm rfl
    (value_nonnegative_of_lt hp (le_trans (Common.succ_le_succ (le_add_left _ _)) late))

#print axioms localSplit_of_sample
#print axioms minimum_of_split
#print axioms minimum_quotient

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
