import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalWeightedConvolution
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalWeightedCount
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalCrossGram

/-! A local multiplier q on the first r columns of each table gives
the crossed Gram entry (i,j) a multiplier q^[i<r] q^[j<r]. -/

set_option autoImplicit false
set_option maxHeartbeats 510000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalWeightedGram

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open Primes (prime)
open RationalPolynomialBuffersGaussianEmbedding (zeros_lookup added_lookup)
open RationalScalarPowerGaussianEmbedding (power subst_power)
open TerminalCrossGram (gram lookup)
open TerminalCrossPolynomial (dot dot_zero dot_succ subst_dot)
open TerminalWeightedConvolution (convolution)
open TerminalWeightedCount (flag subst_flag)
open TerminalWeightedLocal (weighted subst_weighted coefficients subst_coefficients congr powers empty)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def columnRow (p q r A k d t : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift k) ⟶ coefficients (Syn.shift p)
    (power (Syn.shift q) (flag (Syn.shift r) (var 0)))
    (cell (Syn.shift A) (Syn.shift t) (var 0)) (succ (Syn.shift d)))

def columns (p q r A h k d : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift h) ⟶ columnRow (Syn.shift p) (Syn.shift q) (Syn.shift r)
    (Syn.shift A) (Syn.shift k) (Syn.shift d) (var 0))

def row (p q r A k d i : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift k) ⟶ coefficients (Syn.shift p)
    (power (Syn.shift q) (flag (Syn.shift r) (Syn.shift i)+flag (Syn.shift r) (var 0)))
    (cell (Syn.shift A) (Syn.shift i) (var 0)) (succ (Syn.shift d)))

def matrix (p q r A k d : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift k) ⟶ row (Syn.shift p) (Syn.shift q) (Syn.shift r)
    (Syn.shift A) (Syn.shift k) (Syn.shift d) (var 0))

ipra_subst columnRow [subst_lt,subst_cell,subst_coefficients,subst_power,subst_flag,Syn.subst_shift,Syn.shift_subst]
ipra_subst columns [subst_lt,subst_columnRow,Syn.subst_shift,Syn.shift_subst]
ipra_subst row [subst_lt,subst_cell,subst_coefficients,subst_power,subst_flag,Syn.subst_shift,Syn.shift_subst]
ipra_subst matrix [subst_lt,subst_row,Syn.subst_shift,Syn.shift_subst]

theorem column (p q r A h k d t i : PTm n) (a : Γ ⊢[PRAAx] columns p q r A h k d)
    (ht : Γ ⊢[PRAAx] lt t h) (hi : Γ ⊢[PRAAx] lt i k) :
    Γ ⊢[PRAAx] coefficients p (power q (flag r i)) (cell A t i) (succ d) := by
  ipra_specialize a at t as b with [ht] using [columns,subst_columnRow]
  ipra_specialize b at i as c with [hi] using [columnRow,subst_cell,subst_coefficients,subst_power,subst_flag]
  exact c

theorem get (p q r A k d i j : PTm n) (a : Γ ⊢[PRAAx] matrix p q r A k d)
    (hi : Γ ⊢[PRAAx] lt i k) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] coefficients p (power q (flag r i+flag r j)) (cell A i j) (succ d) := by
  ipra_specialize a at i as b with [hi] using [matrix,subst_row]
  ipra_specialize b at j as c with [hj] using [row,subst_cell,subst_coefficients,subst_power,subst_flag]
  exact c

theorem dot_entry (p q r P Q h k d i j u : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (left : Γ ⊢[PRAAx] columns p q r P h k d) (right : Γ ⊢[PRAAx] columns p q r Q h k d)
    (hi : Γ ⊢[PRAAx] lt i k) (hj : Γ ⊢[PRAAx] lt j k) (hu : Γ ⊢[PRAAx] lt u (succ (d+d))) :
    Γ ⊢[PRAAx] weighted p (power q (flag r i+flag r j)) (entry (dot P Q d i j h) u) := by
  ipra_induct_upto h (by exact ⟨trivial,trivial⟩) using [subst_weighted,subst_power,subst_flag,subst_dot,subst_entry]
  · exact congr _ (.eqRefl _) ((entry_congr (dot_zero _ _ _ _ _) (.eqRefl _)).eqTrans
      (zeros_lookup _ _ hu)) (empty _ _ hp)
  · ipra_step [ih,ht] with [hp,left,right,hi,hj,hu]
      using [Fermat.subst_prime,subst_columns,subst_weighted,subst_power,subst_flag,subst_dot,subst_entry]
    have prod := convolution _ _ _ _ _ _ _ _ hp (column _ _ _ _ _ _ _ _ _ left ht hi)
      (column _ _ _ _ _ _ _ _ _ right ht hj) (Common.le_of_lt_succ hu)
    exact congr _ (.eqRefl _) ((entry_congr (dot_succ _ _ _ _ _ _) (.eqRefl _)).eqTrans
      (added_lookup _ _ _ _ hu)) (TerminalWeightedLocal.sum _ _ _ _ hp ih
        (congr _ (powers _ _ _) (.eqRefl _) prod))

theorem gram_integral (p q r P Q h k d : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (left : Γ ⊢[PRAAx] columns p q r P h k d) (right : Γ ⊢[PRAAx] columns p q r Q h k d) :
    Γ ⊢[PRAAx] matrix p q r (gram P Q d h k) k (d+d) := by
  unfold matrix row
  ipra_enter [hi,hj] with [hp,left,right] using [Fermat.subst_prime,subst_columns,subst_power,subst_flag]
  ipra_scope [i,j] sh Δ shifting [P,Q,d,h,k]
  ipra_rw [lookup P' Q' d' h' k' i j hi hj] using [subst_coefficients]
  unfold coefficients
  ipra_enter [hu] with [hp,left,right,hi,hj] using [Fermat.subst_prime,subst_columns,subst_dot,subst_power,subst_flag]
  exact dot_entry _ _ _ _ _ _ _ _ _ _ _ hp left right hi hj hu

#print axioms gram_integral

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalWeightedGram
