import IPRADerivations.Analysis.Polynomials.Products.Powers.RationalPolynomialPowers
import IPRADerivations.Foundations.BoundedSyntax
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.RewriteTactics
import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalDeterminantPrimeIntegral
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.Fermat

/-! # Prime-integral coefficients of rational polynomial products and powers

Includes a bounded decision procedure for the invariant used
in the induction on the exponent. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.Analysis.RationalPolynomialPrimeIntegral

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianRationalPolynomialProduct (subst_data)
open Primes (prime)
open RationalDeterminantPrimeIntegral (integral subst_integral integral_normalize integral_multiply integral_sum)
open RationalGaussianEmbedding (scalarZero)
open RationalPolynomialBuffersGaussianEmbedding (padded padded_inside padded_outside subst_padded)
open RationalPolynomialProductGaussianEmbedding
  (coefficient contribution contribution_body_at contribution_inside contribution_outside
   product product_lookup subst_coefficient subst_product)
open private integral_congr from IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalDeterminantPrimeIntegral

variable {n : ℕ} {Γ : List (Fm PTm n)}

def coefficients (p A N : PTm n) := Fm.all (lt (var 0) (Syn.shift N) ⟶
  integral (Syn.shift p) (entry (Syn.shift A) (var 0)))
ipra_subst coefficients [Syn.subst_shift,Syn.shift_subst]

theorem read (p A N i : PTm n)
    (h : Γ ⊢[PRAAx] coefficients p A N) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] integral p (entry A i) := by
  ipra_elim h at i with [hi] using [coefficients,subst_integral,subst_entry]

theorem zero_integral (p : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] integral p scalarZero :=
  integral_normalize p one (ZT.ofNat zero) hp (le_refl one) (ValuationMul.not_dvd_one hp.andE₁)

theorem padded_integral (p A N i : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] coefficients p A N) :
    Γ ⊢[PRAAx] integral p (padded A N i) := by
  ipra_cases (lt_or_le i N) as [early,late] with [hp,h]
  · exact integral_congr p (padded_inside A N i early) (read _ _ _ _ h early)
  · exact integral_congr p (padded_outside A N i late) (zero_integral _ hp)

private theorem contribution_integral (p A B M k i : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (ha : Γ ⊢[PRAAx] integral p (entry A i))
    (hb : Γ ⊢[PRAAx] coefficients p B (succ M)) :
    Γ ⊢[PRAAx] integral p (contribution A B M k i) := by
  ipra_cases (lt_or_le k i) as [late,early] with [hp,ha,hb]
  · exact integral_congr p (contribution_outside A B M k i late) (zero_integral _ hp)
  · exact integral_congr p (contribution_inside A B M k i early)
      (integral_multiply _ _ _ hp ha (padded_integral _ _ _ _ hp hb))

theorem convolution_integral (p A B t M k : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (ha : Γ ⊢[PRAAx] coefficients p A t)
    (hb : Γ ⊢[PRAAx] coefficients p B (succ M)) :
    Γ ⊢[PRAAx] integral p (coefficient A B M t k) := by
  unfold coefficient
  refine integral_sum _ _ _ _ hp ?_
  unfold RationalDeterminantPrimeIntegral.integralTerms
  ipra_enter [hi] with [hp,ha,hb] using [Fermat.subst_prime,subst_coefficients,subst_data]
  exact integral_congr _ (contribution_body_at _ _ _ _ _)
    (contribution_integral _ _ _ _ _ _ hp (read _ _ _ _ ha hi) hb)

theorem integral_product (p A B N M : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (ha : Γ ⊢[PRAAx] coefficients p A (succ N))
    (hb : Γ ⊢[PRAAx] coefficients p B (succ M)) :
    Γ ⊢[PRAAx] coefficients p (product A B N M) (succ (N+M)) := by
  unfold coefficients
  ipra_enter [hi] with [hp,ha,hb] using [Fermat.subst_prime,subst_coefficients,subst_product]
  exact integral_congr _ (product_lookup _ _ _ _ _ (Common.le_of_lt_succ hi))
    (convolution_integral _ _ _ _ _ _ hp ha hb)

#print axioms padded_integral
#print axioms convolution_integral
#print axioms integral_product

open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula bit bit_subst bounded_reflection)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianRationalMonicReduction (singleton singleton_lookup)
open Primes (prime)
open RationalDeterminantPrimeIntegral (integral)
open RationalGaussianEmbedding (scalarOne subst_scalarOne)
open RationalPolynomialPowers (powerPrefix prefix_zero prefix_succ subst_powerPrefix power)
open RationalSupMetric (denominatorOf subst_denominatorOf)
open private integral_one integral_congr from IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalDeterminantPrimeIntegral

private def columnSyntax : BFm 3 :=
  .all (var 2) (.not (.eq (rem (denominatorOf (entry (var 2) (var 0))) (var 1)) zero))

def columnBit (p A N : PTm n) := bit columnSyntax ![p,A,N]

@[simp] theorem subst_columnBit {l : ℕ} (σ : Fin n → PTm l) (p A N : PTm n) :
    Syn.subst σ (columnBit p A N) = columnBit (Syn.subst σ p) (Syn.subst σ A) (Syn.subst σ N) := by
  simp only [columnBit,bit_subst]
  congr 1
  ext i
  fin_cases i <;> rfl

theorem column_test (p A N : PTm n) :
    Γ ⊢[PRAAx] Fm.iff (columnBit p A N ≐ one) (coefficients p A N) := by
  have second : Syn.up ![p,A,N] 2 = Syn.shift A := rfl
  simpa only [second,columnBit,columnSyntax,coefficients,integral,dvd,rem,formula,Fm.subst_all,
    Fm.subst_imp,subst_neg,Fm.subst_eq,subst_lt,subst_ap2,subst_entry,subst_denominatorOf,
    Syn.subst_var,Syn.shift_var,PTm.subst_zero,Syn.up_zero,Syn.up_succ,Syn.up_one,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,Fin.succ_zero_eq_one]
    using bounded_reflection (Γ := Γ) columnSyntax ![p,A,N]

private theorem initial (p A N K : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] coefficients p (powerPrefix A N K zero) (succ (zero*N)) := by
  unfold coefficients
  ipra_enter [hi] with [hp] using [Fermat.subst_prime,subst_powerPrefix]
  have e := le_antisymm (le_congr (.eqRefl _) (zero_mul _) (Common.le_of_lt_succ hi)) (zero_le _)
  exact integral_congr _ ((entry_congr (prefix_zero _ _ _) e).eqTrans
    (singleton_lookup scalarOne)) (integral_one _ hp)

private theorem advance (p A N K i : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (ha : Γ ⊢[PRAAx] coefficients p A (succ N))
    (hi : Γ ⊢[PRAAx] lt i K)
    (ih : Γ ⊢[PRAAx] coefficients p (powerPrefix A N K i) (succ (i*N))) :
    Γ ⊢[PRAAx] coefficients p (powerPrefix A N K (succ i)) (succ (succ i*N)) := by
  ipra_rw [prefix_succ A N K i hi,succ_mul] using [subst_coefficients]
  exact integral_product _ _ _ _ _ hp ih ha

theorem integral_prefix (p A N K j : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (ha : Γ ⊢[PRAAx] coefficients p A (succ N)) (hj : Γ ⊢[PRAAx] le j K) :
    Γ ⊢[PRAAx] coefficients p (powerPrefix A N K j) (succ (j*N)) := by
  refine (column_test _ _ _).iffMp ?_
  ipra_induct_upto j using [subst_powerPrefix,subst_columnBit]
  · exact (column_test _ _ _).iffMpr (initial _ _ _ _ hp)
  · ipra_step [ih,hi] with [hp,ha,hj] using [Fermat.subst_prime,subst_coefficients,subst_powerPrefix,subst_columnBit]
    exact (column_test _ _ _).iffMpr (advance _ _ _ _ _ hp ha (le_trans hi hj)
      ((column_test _ _ _).iffMp ih))

theorem integral_power (p A N K : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (ha : Γ ⊢[PRAAx] coefficients p A (succ N)) :
    Γ ⊢[PRAAx] coefficients p (power A N K) (succ (K*N)) :=
  integral_prefix _ _ _ _ _ hp ha (le_refl _)

#print axioms column_test
#print axioms integral_power

end LeanProofs.IPRA.Analysis.RationalPolynomialPrimeIntegral
