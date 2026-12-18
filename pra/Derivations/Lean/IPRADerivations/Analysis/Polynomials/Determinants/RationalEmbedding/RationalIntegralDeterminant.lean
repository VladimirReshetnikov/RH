import IPRADerivations.Analysis.Polynomials.Products.RationalIntegralGram
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalIntegralCompanion
import IPRADerivations.Analysis.Polynomials.Determinants.RationalEmbedding.RationalPolynomialDeterminantGaussianEmbedding

/-! Passage of coefficient integrality through the literal rational
polynomial determinant, including every signed permutation term. -/

set_option autoImplicit false
set_option maxHeartbeats 540000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLocalDeterminant

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit_bound parity_cases)
open GaussianRationalMonicReduction (singleton_lookup)
open Primes (prime)
open RationalDeterminantPrimeIntegral (integral integral_negative integral_add subst_integral)
open RationalGaussianEmbedding (scalarOne)
open RationalPolynomialBuffersGaussianEmbedding (zeros_lookup added_lookup)
open RationalPolynomialDeterminantGaussianEmbedding (determinant partialDeterminant subst_partialDeterminant prefix_zero prefix_succ)
open RationalPolynomialDeterminantTermsGaussianEmbedding (stage term subst_stage stage_zero stage_succ stage_length)
open RationalScalarDeterminantGaussianEmbedding (sign sign_even sign_odd)
open RationalSupMetric (denominatorOf)
open RationalIntegralBuffers (coefficients subst_coefficients convolution transfer integer scale)
open RationalIntegralGram (matrix subst_matrix get)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def progress (p A k d w j : PTm n) :=
  le j k ⟶ coefficients p (stage A k d w j) (succ (j*d))
ipra_subst progress [subst_coefficients,subst_stage]

private def check (p A k d w j : PTm n) : BFm n :=
  .imp (.le j k) (.all (succ (j*d))
    (.not (.eq (rem (denominatorOf (entry (Syn.shift (stage A k d w j)) (var 0))) (Syn.shift p)) zero)))

private theorem formula_check (p A k d w j : PTm n) :
    formula (check p A k d w j) = progress p A k d w j := rfl

private theorem base (p A k d w : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] progress p A k d w zero := by
  unfold progress
  ipra_rw [congrSucc (zero_mul d)] using [subst_coefficients]
  exact .impI (RationalIntegralCompanion.single _ _ (transfer _
    ((entry_congr (stage_zero _ _ _ _) (.eqRefl _)).eqTrans (singleton_lookup _)) (integer _ _ hp.wk)))

private theorem step (p A k d w j : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] matrix p A k k d) (ih : Γ ⊢[PRAAx] progress p A k d w j) :
    Γ ⊢[PRAAx] progress p A k d w (succ j) := by
  unfold progress
  ipra_enter [hj] with [hp,h,ih]
  have left := ih.impE (le_trans (le_succ_self _) hj)
  have right := get _ _ _ _ _ _ _ h (digit_bound k w j hj) hj
  have width : le (succ j) k :: Γ ⊢[PRAAx] succ j*d ≐ j*d+d := by ipra_ring
  ipra_rw [stage_succ A k d w j,width] using [subst_coefficients]
  unfold coefficients
  ipra_enter [hi] with [hp,left,right] using [Fermat.subst_prime,subst_coefficients]
  exact convolution _ _ _ _ _ _ hp left right (Common.le_of_lt_succ hi)

theorem factors (p A k d w : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] matrix p A k k d) :
    Γ ⊢[PRAAx] coefficients p (stage A k d w k) (succ (k*d)) := by
  let S := check (Syn.shift p) (Syn.shift A) (Syn.shift k) (Syn.shift d) (Syn.shift w) (var 0)
  have all : Γ ⊢[PRAAx] .all (progress (Syn.shift p) (Syn.shift A) (Syn.shift k)
      (Syn.shift d) (Syn.shift w) (var 0)) := by
    change Γ ⊢[PRAAx] .all (formula S)
    apply Foundations.BoundedSyntaxInduction.induction S
    · simp only [S,formula_check,subst_progress,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift]
      exact base _ _ _ _ _ hp
    · simp only [S,formula_check,subst_progress,Syn.subst_var,Syn.repl_zero,subst_repl_shift]
      ipra_step [ih] with [hp,h] using [subst_progress,Fermat.subst_prime,subst_matrix]
      exact step _ _ _ _ _ _ hp h ih
  have out : Γ ⊢[PRAAx] progress p A k d w k := by ipra_elim all at k using [subst_progress]
  exact out.impE (le_refl _)

theorem signed (p A k d w i : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] matrix p A k k d) (hi : Γ ⊢[PRAAx] lt i (succ (k*d))) :
    Γ ⊢[PRAAx] integral p (entry (term A k d w) i) := by
  have sg : Γ ⊢[PRAAx] integral p (sign k w) := by
    ipra_cases (parity_cases k w) as [even,odd] with [hp]
    · exact transfer _ (sign_even k w even) (integer _ _ hp)
    · exact transfer _ (sign_odd k w odd) (integral_negative _ scalarOne hp (integer _ _ hp))
  exact scale _ _ _ _ hp sg (RationalIntegralBuffers.get _ _ _ _ (factors p A k d w hp h) hi)
    (le_congr (.eqRefl _) (stage_length _ _ _ _ _).eqSymm hi)

theorem accumulate (p A k d i t : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] matrix p A k k d) (hi : Γ ⊢[PRAAx] lt i (succ (k*d))) :
    Γ ⊢[PRAAx] integral p (entry (partialDeterminant A k d t) i) := by
  ipra_induct_upto t (by exact ⟨trivial,trivial⟩) using [subst_integral,subst_entry,subst_partialDeterminant]
  · exact transfer _ ((entry_congr (prefix_zero _ _ _) (.eqRefl _)).eqTrans (zeros_lookup _ _ hi))
      (integer _ _ hp)
  · ipra_step [ih,_ht] with [hp,h,hi]
      using [Fermat.subst_prime,subst_matrix,subst_integral,subst_entry,subst_partialDeterminant]
    exact transfer _ ((entry_congr (prefix_succ _ _ _ _) (.eqRefl _)).eqTrans
      (added_lookup _ _ _ _ hi)) (integral_add _ _ _ hp ih (signed _ _ _ _ _ _ hp h hi))

theorem output (p A k d : PTm n) (hp : Γ ⊢[PRAAx] prime p) (h : Γ ⊢[PRAAx] matrix p A k k d) :
    Γ ⊢[PRAAx] coefficients p (determinant A k d) (succ (k*d)) := by
  unfold coefficients
  ipra_enter [hi] with [hp,h] using [Fermat.subst_prime,subst_matrix]
  exact accumulate _ _ _ _ _ _ hp h hi

#print axioms output

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLocalDeterminant

namespace LeanProofs.IPRA.Analysis.RationalIntegralDeterminant

export LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLocalDeterminant
  (subst_progress factors signed accumulate output)

end LeanProofs.IPRA.Analysis.RationalIntegralDeterminant
