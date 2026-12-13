import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorMomentRow
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorMomentLocal
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorMomentColumn

/-! Integrality of the individual one-variable moments suffices for
integrality of the full transform. This reduction does not bound the
exponents or assume that each grid weight is integral. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorMoment

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open Primes (prime)
open Fermat (subst_prime)
open SpreadCodedPAdicIntegrality (qIntegral qIntegral_congr)
open GaussianRationalFubini (rowSumBody row_sum_at)
open GaussianRationalTupleExpansion (rowProduct)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open MinorLift (basis subst_basis fixedData subst_fixedData left subst_left factor_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def siteIntegrals (p J c F Q U b e w : PTm n) : Fm PTm n :=
  Fm.all (lt (var 0) (Syn.shift Q) ⟶ qIntegral (Syn.shift p) (localSum
    (siteWeight (Syn.shift p) (Syn.shift J) (Syn.shift c) (var 0))
    (digit (Syn.shift F) (Syn.shift w) (var 0)) (Syn.shift U)
    (digit (Syn.shift b) (Syn.shift e) (var 0))))

def wordIntegrals (p J c F Q U b e : PTm n) : Fm PTm n :=
  Fm.all (lt (var 0) (pw (Syn.shift F) (Syn.shift Q)) ⟶ siteIntegrals (Syn.shift p) (Syn.shift J) (Syn.shift c)
    (Syn.shift F) (Syn.shift Q) (Syn.shift U) (Syn.shift b) (Syn.shift e) (var 0))

theorem integral_row (p J c F Q U b e w : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] siteIntegrals p J c F Q U b e w) :
    Γ ⊢[PRAAx] qIntegral p (rowProduct coupled (succ U) Q (pairT (left p J c F w U) (pairT b e))) := by
  refine q_integral_product (rowSumBody coupled) p Q _ hp ?_
  ipra_enter [hs] using [subst_pairT,subst_left]
  rw [← GaussianRationalFubini.row_sum_body_at]
  exact qIntegral_congr _ ((local_row _ _ _ _ _ _ _ _ _).eqTrans
    (row_sum_at _ _ _ _).eqSymm) (h.allOpen.wk.impE hs)

theorem integral_of_local (p F S H Q A l J c U b e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] wordIntegrals p J c F Q U b e) :
    Γ ⊢[PRAAx] qIntegral p (moment (fixedData p F S H Q A l J c U) F Q (succ U) b e) := by
  refine qIntegral_congr _ (transpose _ _ _ _ _ _) ?_
  refine q_integral_sum (rowSumBody square) p (pw F Q) _ hp ?_
  ipra_enter [hw] with [hp] using [subst_prime,subst_pairT,subst_frame,subst_fixedData]
  rw [← GaussianRationalFubini.row_sum_body_at]
  refine qIntegral_congr _ (row_at _ _ _ _ _ _ _ _ _ _ _ _ _).eqSymm ?_
  exact q_integral_mul hp (visible_integral _ _ hp) (integral_row _ _ _ _ _ _ _ _ _ hp
    (h.allOpen.wk.impE hw))

#print axioms integral_row
#print axioms integral_of_local

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorMoment
