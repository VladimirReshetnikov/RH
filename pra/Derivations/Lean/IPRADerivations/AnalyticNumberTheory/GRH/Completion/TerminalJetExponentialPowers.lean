import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalJetExponentialConvolution
import IPRADerivations.Foundations.BoundedSyntax

/-! The rational polynomial power program preserves coefficient
integrality at every stage. A reflected bounded test allows the full
prefix of coefficients to be used in quantifier-free induction. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalJetExponential

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula bit bit_subst bounded_reflection)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianRationalMonicReduction (singleton singleton_lookup)
open Primes (prime)
open RationalDeterminantPrimeIntegral (integral)
open RationalGaussianEmbedding (scalarOne subst_scalarOne)
open RationalPolynomialPowers (powerPrefix prefix_zero prefix_succ subst_powerPrefix power)
open RationalSupMetric (denominatorOf subst_denominatorOf)
open private integral_one integral_congr from IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalDeterminantPrimeIntegral

variable {n : ℕ} {Γ : List (Fm PTm n)}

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

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalJetExponential
