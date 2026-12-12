import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalWeightedGram

/-! Every permutation term earns the same multiplier q^(2r).
The proof carries the exact partial count through each convolution and
uses reindexing only when a full retained word has been multiplied. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalWeightedDeterminant

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit digit_bound parity_cases count subst_count)
open GaussianPolynomialDeterminant (wordCode)
open GaussianRationalMonicReduction (singleton_lookup)
open Primes (prime)
open RationalArithmetic (multiply)
open RationalDeterminantPrimeIntegral (integral integral_negative)
open RationalGaussianEmbedding (scalarOne)
open RationalPolynomialBuffersGaussianEmbedding (zeros_lookup added_lookup)
open RationalPolynomialDeterminantGaussianEmbedding (determinant partialDeterminant subst_partialDeterminant prefix_zero prefix_succ)
open RationalPolynomialDeterminantTermsGaussianEmbedding (stage term subst_stage stage_zero stage_succ stage_length)
open RationalScalarDeterminantGaussianEmbedding (sign sign_even sign_odd)
open RationalScalarPowerGaussianEmbedding (power subst_power power_zero)
open RationalSupMetric (denominatorOf)
open TerminalLocalCoefficient (integer transfer)
open TerminalWeightedConvolution (convolution scale single)
open TerminalWeightedCount (flag cost subst_cost cost_zero cost_succ twice)
open TerminalWeightedGram (matrix subst_matrix get)
open TerminalWeightedLocal (weighted subst_weighted coefficients subst_coefficients congr powers empty ordinary)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def progress (p q r A k d w j : PTm n) :=
  le j k ⟶ coefficients p (power q (cost k w r j)) (stage A k d w j) (succ (j*d))
ipra_subst progress [subst_coefficients,subst_power,subst_cost,subst_stage]

private def check (p q r A k d w j : PTm n) : BFm n :=
  .imp (.le j k) (.all (succ (j*d))
    (.not (.eq (rem (denominatorOf (multiply (Syn.shift (power q (cost k w r j)))
      (entry (Syn.shift (stage A k d w j)) (var 0)))) (Syn.shift p)) zero)))

private theorem formula_check (p q r A k d w j : PTm n) :
    formula (check p q r A k d w j) = progress p q r A k d w j := rfl

private theorem base (p q r A k d w : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] progress p q r A k d w zero := by
  unfold progress
  ipra_rw [congrSucc (zero_mul d),cost_zero k w r,power_zero q] using [subst_coefficients,subst_power]
  exact .impI (single _ _ _ (ordinary _ _ hp.wk (transfer _
    ((entry_congr (stage_zero _ _ _ _) (.eqRefl _)).eqTrans (singleton_lookup _)) (integer _ _ hp.wk))))

private theorem step (p q r A k d w j : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] matrix p q r A k d) (ih : Γ ⊢[PRAAx] progress p q r A k d w j) :
    Γ ⊢[PRAAx] progress p q r A k d w (succ j) := by
  unfold progress
  ipra_enter [hj] with [hp,h,ih]
  have left := ih.impE (le_trans (le_succ_self _) hj)
  have right := get _ _ _ _ _ _ _ _ h (digit_bound k w j hj) hj
  have width : le (succ j) k :: Γ ⊢[PRAAx] succ j*d ≐ j*d+d := by ipra_ring
  ipra_rw [stage_succ A k d w j,width,cost_succ k w r j,
    powers q (cost k w r j) (flag r (digit k w j)+flag r j)] using [subst_coefficients,subst_power]
  unfold coefficients
  ipra_enter [hi] with [hp,left,right] using [Fermat.subst_prime,subst_coefficients]
  exact convolution _ _ _ _ _ _ _ _ hp left right (Common.le_of_lt_succ hi)

theorem factors (p q r A k d w : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] matrix p q r A k d) :
    Γ ⊢[PRAAx] coefficients p (power q (cost k w r k)) (stage A k d w k) (succ (k*d)) := by
  let S := check (Syn.shift p) (Syn.shift q) (Syn.shift r) (Syn.shift A) (Syn.shift k)
    (Syn.shift d) (Syn.shift w) (var 0)
  have all : Γ ⊢[PRAAx] .all (progress (Syn.shift p) (Syn.shift q) (Syn.shift r) (Syn.shift A)
      (Syn.shift k) (Syn.shift d) (Syn.shift w) (var 0)) := by
    change Γ ⊢[PRAAx] .all (formula S)
    apply Foundations.BoundedSyntaxInduction.induction S
    · simp only [S,formula_check,subst_progress,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift]
      exact base _ _ _ _ _ _ _ hp
    · simp only [S,formula_check,subst_progress,Syn.subst_var,Syn.repl_zero,subst_repl_shift]
      ipra_step [ih] with [hp,h] using [subst_progress,Fermat.subst_prime,subst_matrix]
      exact step _ _ _ _ _ _ _ _ hp h ih
  have out : Γ ⊢[PRAAx] progress p q r A k d w k := by ipra_elim all at k using [subst_progress]
  exact out.impE (le_refl _)

theorem sign_integral (p k w : PTm n) (hp : Γ ⊢[PRAAx] prime p) : Γ ⊢[PRAAx] integral p (sign k w) := by
  ipra_cases (parity_cases k w) as [even,odd] with [hp]
  · exact transfer _ (sign_even k w even) (integer _ _ hp)
  · exact transfer _ (sign_odd k w odd) (integral_negative _ scalarOne hp (integer _ _ hp))

theorem signed (p q r A k d t i : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hr : Γ ⊢[PRAAx] le r k)
    (h : Γ ⊢[PRAAx] matrix p q r A k d) (ht : Γ ⊢[PRAAx] lt t (count k))
    (hi : Γ ⊢[PRAAx] lt i (succ (k*d))) :
    Γ ⊢[PRAAx] weighted p (power q (r+r)) (entry (term A k d (wordCode k t)) i) := by
  have prod := factors p q r A k d (wordCode k t) hp h
  ipra_rw [twice k t r hr ht] at prod using [subst_coefficients,subst_power]
  exact scale _ _ _ _ _ hp (sign_integral _ _ _ hp) (TerminalWeightedLocal.get _ _ _ _ _ prod hi)
    (le_congr (.eqRefl _) (stage_length _ _ _ _ _).eqSymm hi)

theorem accumulate (p q r A k d i t : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hr : Γ ⊢[PRAAx] le r k)
    (h : Γ ⊢[PRAAx] matrix p q r A k d) (hi : Γ ⊢[PRAAx] lt i (succ (k*d)))
    (ht : Γ ⊢[PRAAx] le t (count k)) :
    Γ ⊢[PRAAx] weighted p (power q (r+r)) (entry (partialDeterminant A k d t) i) := by
  ipra_induct_upto t (by exact ⟨trivial,trivial⟩) using [subst_weighted,subst_power,subst_entry,subst_partialDeterminant]
  · exact congr _ (.eqRefl _) ((entry_congr (prefix_zero _ _ _) (.eqRefl _)).eqTrans (zeros_lookup _ _ hi))
      (empty _ _ hp)
  · ipra_step [ih,hj] with [hp,h,hr,hi,ht] using
      [Fermat.subst_prime,subst_matrix,subst_weighted,subst_power,subst_entry,subst_partialDeterminant,subst_count]
    exact congr _ (.eqRefl _) ((entry_congr (prefix_succ _ _ _ _) (.eqRefl _)).eqTrans
      (added_lookup _ _ _ _ hi)) (TerminalWeightedLocal.sum _ _ _ _ hp ih
        (signed _ _ _ _ _ _ _ _ hp hr h (le_trans hj ht) hi))

theorem output (p q r A k d : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hr : Γ ⊢[PRAAx] le r k)
    (h : Γ ⊢[PRAAx] matrix p q r A k d) :
    Γ ⊢[PRAAx] coefficients p (power q (r+r)) (determinant A k d) (succ (k*d)) := by
  unfold coefficients
  ipra_enter [hi] with [hp,hr,h] using [Fermat.subst_prime,subst_matrix,subst_power]
  exact accumulate _ _ _ _ _ _ _ _ hp hr h hi (le_refl _)

#print axioms output

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalWeightedDeterminant
