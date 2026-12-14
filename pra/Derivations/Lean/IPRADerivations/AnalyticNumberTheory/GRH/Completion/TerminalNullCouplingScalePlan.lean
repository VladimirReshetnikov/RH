import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingNaturalRow

/-! Reduce the scaled coefficients once per term, preserving the term shapes and the degree bound. -/

set_option autoImplicit false
set_option maxHeartbeats 1270000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open Fermat (subst_prime)
open GaussianRationalSyntheticBounds (natCode natCode_congr subst_natCode)
open RationalArithmetic (multiply multiply_guard subst_multiply)
open RationalNormalForm (wellFormed)
open RationalAlgebra (multiply_congr multiply_associative multiply_commutative)
open RationalDeterminantPrimeIntegral (integral integral_normalize)
open RationalSumConstants (multiply_one_right)
open GaussianRationalFubini (rowBody row_body_at row_entry)
open TerminalJetResidueProducts (rem_sum_factor)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace SourcePlan

variable (s : SourcePlan) (a : FamilyNetwork 1)

def scale (p d c : PTm 1) : SourcePlan :=
  {s with scalar := rem (Syn.shift c * s.scalar) (pw (Syn.shift p) (Syn.shift d))}

theorem scale_small {Δ : List (Fm PTm 1)} (d c : PTm 1) (hp : Δ ⊢[PRAAx] prime a.p) :
    Δ ⊢[PRAAx] (s.scale a.p d c).small a.p d := by
  ipra_enter [_ht] with [hp] using [subst_prime]
  exact rem_lt _ _ (pw_one_le (le_trans Common.one_le_two hp.andE₁) _)

theorem scale_fits {Δ : List (Fm PTm 1)} (b d c : PTm 1)
    (hp : Δ ⊢[PRAAx] prime a.p) (ok : Δ ⊢[PRAAx] s.natural.fits a b d) :
    Δ ⊢[PRAAx] (s.scale a.p d c).natural.fits a b d := by
  ipra_enter [ht] with [hp] using [subst_prime]
  have h := ok.allOpen.wk.impE ht
  exact .andI h.andE₁ (.andI (VectorJet.nat_integral _ _ hp) h.andE₂.andE₂)

end SourcePlan

#print axioms SourcePlan.scale_small
#print axioms SourcePlan.scale_fits

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
