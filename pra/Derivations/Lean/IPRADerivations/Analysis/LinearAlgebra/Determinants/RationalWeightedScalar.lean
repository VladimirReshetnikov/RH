import IPRADerivations.Analysis.Polynomials.Determinants.RationalEmbedding.RationalWeightedDeterminant

/-! For a rational m-by-m matrix a single common integrality
multiplier on the entries works to power m on the determinant. -/

set_option autoImplicit false
set_option maxHeartbeats 540000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalWeightedScalar

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (count digit_bound)
open GaussianPolynomialDeterminant (wordCode)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianScalarDeterminant (factorBody factorData subst_factorData factor_body_at)
open Primes (prime)
open RationalScalarDeterminantGaussianEmbedding
  (determinant product product_zero product_succ subst_product signedBody signed_body_at)
open RationalScalarPowerGaussianEmbedding (power power_zero power_succ subst_power)
open RationalIntegralBuffers (integer)
open RationalWeightedConvolution (fold terms)
open RationalWeightedDeterminant (sign_integral)
open RationalWeightedLocal (weighted subst_weighted congr ordinary)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def row (p c A m i : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift m) ⟶ weighted (Syn.shift p) (Syn.shift c)
    (cell (Syn.shift A) (Syn.shift i) (var 0)))

def matrix (p c A m : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift m) ⟶ row (Syn.shift p) (Syn.shift c) (Syn.shift A) (Syn.shift m) (var 0))

ipra_subst row [subst_lt,subst_cell,subst_weighted,Syn.subst_shift,Syn.shift_subst]
ipra_subst matrix [subst_lt,subst_row,Syn.subst_shift,Syn.shift_subst]

theorem get (p c A m i j : PTm n) (h : Γ ⊢[PRAAx] matrix p c A m)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] weighted p c (cell A i j) := by
  ipra_specialize h at i as b with [hi] using [matrix,subst_row]
  ipra_specialize b at j as e with [hj] using [row,subst_cell,subst_weighted]
  exact e

theorem factors (p c A m w j : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] matrix p c A m) (hj : Γ ⊢[PRAAx] le j m) :
    Γ ⊢[PRAAx] weighted p (power c j) (product factorBody j (factorData A m w)) := by
  ipra_induct_upto j (by exact ⟨trivial,trivial⟩) using [subst_weighted,subst_power,subst_product,subst_factorData]
  · exact congr _ (power_zero _) (product_zero _ _) (ordinary _ _ hp (integer _ _ hp))
  · ipra_step [ih,hi] with [hp,h,hj] using
      [Fermat.subst_prime,subst_matrix,subst_weighted,subst_power,subst_product,subst_factorData]
    ipra_scope i sh Δ shifting [A,m,w]
    have low := le_trans hi hj
    have factor := congr _ (.eqRefl _) (factor_body_at A' m' w' i)
      (get _ _ _ _ _ _ h (digit_bound m' w' i low) low)
    exact congr _ (power_succ _ _) (product_succ _ _ _) (RationalWeightedLocal.product _ _ _ _ _ hp ih factor)

theorem output (p c A m : PTm n) (hp : Γ ⊢[PRAAx] prime p) (h : Γ ⊢[PRAAx] matrix p c A m) :
    Γ ⊢[PRAAx] weighted p (power c m) (determinant A m) := by
  refine fold signedBody p _ (count m) (pairT A m) hp ?_
  unfold terms
  ipra_enter [_hi] with [hp,h] using [Fermat.subst_prime,subst_matrix,subst_power]
  ipra_scope i sh Δ shifting [A,m]
  have prod := factors _ _ _ _ (wordCode m' i) _ hp h (le_refl _)
  exact congr _ (.eqRefl _) (signed_body_at A' m' i)
    (RationalWeightedLocal.left _ _ _ _ hp (sign_integral _ _ _ hp) prod)

#print axioms output

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalWeightedScalar

namespace LeanProofs.IPRA.Analysis.RationalWeightedScalar

export LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalWeightedScalar
  (row matrix subst_row subst_matrix get factors output)

end LeanProofs.IPRA.Analysis.RationalWeightedScalar
