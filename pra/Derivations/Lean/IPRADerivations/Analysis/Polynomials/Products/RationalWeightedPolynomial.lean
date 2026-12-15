import IPRADerivations.Analysis.Polynomials.Products.RationalConvolutionLinear
import IPRADerivations.Analysis.Polynomials.Products.Powers.RationalPolynomialPrimeIntegral

/-! # A finite weighted combination of rational coefficient tables

Prime-integral weights and rows give a prime-integral table.
The sum can have any internal length, including zero. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Analysis.RationalConvolutionLinear

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open RationalDeterminantPrimeIntegral (integral integral_multiply integral_sum integralTerms subst_integral)
open RationalPolynomialPrimeIntegral (coefficients subst_coefficients)
open private integral_congr from
  IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalDeterminantPrimeIntegral

variable {n : ℕ} {Γ : List (Fm PTm n)} (f : PTm 2)

def tableBody : PTm 2 :=
  weightedCoefficient f (fstT (var 1)) (fstT (sndT (var 1))) (sndT (sndT (var 1))) (var 0)

def weightedTable (W A T N : PTm n) :=
  sequence (tableBody f) N (pairT W (pairT A T))
ipra_subst weightedTable [subst_sequence]

theorem table_at (W A T N i : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] entry (weightedTable f W A T N) i ≐ weightedCoefficient f W A T i := by
  refine (sequence_decode (tableBody f) hi).eqTrans ?_
  ipra_eval [tableBody,subst_weightedCoefficient]

def integralFamily (p A T N : PTm n) := Fm.all (lt (var 0) (Syn.shift T) ⟶
  coefficients (Syn.shift p) (inst2 f (var 0) (Syn.shift A)) (Syn.shift N))
ipra_subst integralFamily [subst_coefficients,subst_inst2,Syn.subst_shift,Syn.shift_subst]

theorem family_at (p A T N j : PTm n) (h : Γ ⊢[PRAAx] integralFamily f p A T N)
    (hj : Γ ⊢[PRAAx] lt j T) :
    Γ ⊢[PRAAx] coefficients p (inst2 f j A) N := by
  ipra_elim h at j with [hj] using [integralFamily,subst_coefficients,subst_inst2]

theorem weighted_integral (p W A T N i : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hw : Γ ⊢[PRAAx] coefficients p W T)
    (ha : Γ ⊢[PRAAx] integralFamily f p A T N) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] integral p (weightedCoefficient f W A T i) := by
  refine integral_sum _ _ _ _ hp ?_
  unfold integralTerms
  ipra_enter [hj] with [hp,hw,ha,hi] using [subst_prime,subst_coefficients,subst_integralFamily,
    subst_integral,subst_inst2,subst_pairT]
  exact integral_congr _ (weighted_at f _ _ _ _) (integral_multiply _ _ _ hp
    (RationalPolynomialPrimeIntegral.read _ _ _ _ hw hj)
    (RationalPolynomialPrimeIntegral.read _ _ _ _ (family_at f _ _ _ _ _ ha hj) hi))

theorem weighted_table_integral (p W A T N : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hw : Γ ⊢[PRAAx] coefficients p W T)
    (ha : Γ ⊢[PRAAx] integralFamily f p A T N) :
    Γ ⊢[PRAAx] coefficients p (weightedTable f W A T N) N := by
  unfold coefficients
  ipra_enter [hi] with [hp,hw,ha] using [subst_prime,subst_coefficients,subst_integralFamily,
    subst_integral,subst_entry,subst_weightedTable]
  exact integral_congr _ (table_at f _ _ _ _ _ hi) (weighted_integral f _ _ _ _ _ _ hp hw ha hi)

#print axioms table_at
#print axioms family_at
#print axioms weighted_integral
#print axioms weighted_table_integral

end LeanProofs.IPRA.Analysis.RationalConvolutionLinear
