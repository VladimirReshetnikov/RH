import IPRADerivations.Analysis.Polynomials.Products.RationalPolynomialGram
import IPRADerivations.Analysis.Polynomials.Products.RationalIntegralBuffers
import IPRADerivations.Core.SpecializeTactic

/-! Integral input coefficients give an integral crossed Gram
polynomial matrix, using the literal dot product recursion. -/

set_option autoImplicit false
set_option maxHeartbeats 490000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLocalGram

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open Primes (prime)
open RationalDeterminantPrimeIntegral (integral integral_add subst_integral)
open RationalPolynomialBuffersGaussianEmbedding (zeros_lookup added_lookup)
open RationalPolynomialGram (gram lookup)
open RationalPolynomialDot (dot dot_zero dot_succ subst_dot)
open RationalIntegralBuffers (coefficients subst_coefficients convolution transfer integer)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def row (p A k d t : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift k) ⟶ coefficients (Syn.shift p)
    (cell (Syn.shift A) (Syn.shift t) (var 0)) (succ (Syn.shift d)))

def matrix (p A h k d : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift h) ⟶ row (Syn.shift p) (Syn.shift A) (Syn.shift k) (Syn.shift d) (var 0))

ipra_subst row [subst_lt,subst_cell,subst_coefficients,Syn.subst_shift,Syn.shift_subst]
ipra_subst matrix [subst_lt,subst_row,Syn.subst_shift,Syn.shift_subst]

theorem get (p A h k d t i : PTm n) (a : Γ ⊢[PRAAx] matrix p A h k d)
    (ht : Γ ⊢[PRAAx] lt t h) (hi : Γ ⊢[PRAAx] lt i k) :
    Γ ⊢[PRAAx] coefficients p (cell A t i) (succ d) := by
  ipra_specialize a at t as r with [ht] using [matrix,subst_row]
  ipra_specialize r at i as c with [hi] using [row,subst_cell,subst_coefficients]
  exact c

theorem dot_entry (p P Q h k d i j u : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (left : Γ ⊢[PRAAx] matrix p P h k d) (right : Γ ⊢[PRAAx] matrix p Q h k d)
    (hi : Γ ⊢[PRAAx] lt i k) (hj : Γ ⊢[PRAAx] lt j k) (hu : Γ ⊢[PRAAx] lt u (succ (d+d))) :
    Γ ⊢[PRAAx] integral p (entry (dot P Q d i j h) u) := by
  ipra_induct_upto h (by exact ⟨trivial,trivial⟩) using [subst_integral,subst_dot,subst_entry]
  · exact transfer _ ((entry_congr (dot_zero _ _ _ _ _) (.eqRefl _)).eqTrans
      (zeros_lookup _ _ hu)) (integer _ _ hp)
  · ipra_step [ih,ht] with [hp,left,right,hi,hj,hu]
      using [Fermat.subst_prime,subst_matrix,subst_integral,subst_dot,subst_entry]
    have prod := convolution _ _ _ _ _ _ hp (get _ _ _ _ _ _ _ left ht hi)
      (get _ _ _ _ _ _ _ right ht hj) (Common.le_of_lt_succ hu)
    exact transfer _ ((entry_congr (dot_succ _ _ _ _ _ _) (.eqRefl _)).eqTrans
      (added_lookup _ _ _ _ hu)) (integral_add _ _ _ hp ih prod)

theorem gram_integral (p P Q h k d : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (left : Γ ⊢[PRAAx] matrix p P h k d) (right : Γ ⊢[PRAAx] matrix p Q h k d) :
    Γ ⊢[PRAAx] matrix p (gram P Q d h k) k k (d+d) := by
  unfold matrix row
  ipra_enter [hi,hj] with [hp,left,right] using [Fermat.subst_prime,subst_matrix]
  ipra_scope [i,j] sh Δ shifting [P,Q,d,h,k]
  ipra_rw [lookup P' Q' d' h' k' i j hi hj] using [subst_coefficients]
  unfold coefficients
  ipra_enter [hu] with [hp,left,right,hi,hj] using [Fermat.subst_prime,subst_matrix,subst_dot]
  exact dot_entry _ _ _ _ _ _ _ _ _ hp left right hi hj hu

#print axioms gram_integral

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLocalGram

namespace LeanProofs.IPRA.Analysis.RationalIntegralGram

export LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLocalGram
  (row matrix subst_row subst_matrix get dot_entry gram_integral)

end LeanProofs.IPRA.Analysis.RationalIntegralGram
