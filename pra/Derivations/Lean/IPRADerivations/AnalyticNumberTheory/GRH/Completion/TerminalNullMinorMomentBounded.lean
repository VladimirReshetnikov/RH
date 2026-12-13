import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorMomentExact

/-! Bounded moments are rational natural numbers, hence integral at
every prime, including primes dividing the Lagrange denominators. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorMoment

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open MinorLift (fixedData subst_fixedData)
open TerminalFillingTraceLabelCounts (degreeCounts subst_degreeCounts)
open GaussianRationalSyntheticBounds (natCode)
open SpreadCodedPAdicIntegrality (qIntegral qIntegral_congr)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem natural_real (z : PTm n) :
    Γ ⊢[PRAAx] fstT (visibleNat z) ≐ natCode z :=
  (fst_pair _ _).eqTrans (RationalNormalForm.normalize_fixed_point _
    (RationalNormalForm.normalize_well_formed _ _ (le_refl _)))

theorem real_projection (p F S H Q A l J c U b e : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (hF : Γ ⊢[PRAAx] le one F) (hU : Γ ⊢[PRAAx] le F (succ U))
    (h : Γ ⊢[PRAAx] within b e Q U) :
    Γ ⊢[PRAAx] fstT (moment (fixedData p F S H Q A l J c U) F Q (succ U) b e) ≐
      natCode (projectedSum p F S H Q A (vectors p F J c (degreeCounts b e Q) Q) l) :=
  (congrFst (exact_projection _ _ _ _ _ _ _ _ _ _ _ _ hp hF hU h)).eqTrans (natural_real _)

theorem integral_at (q p F S H Q A l J c U b e : PTm n)
    (hq : Γ ⊢[PRAAx] prime q) (hp : Γ ⊢[PRAAx] le one p) (hF : Γ ⊢[PRAAx] le one F)
    (hU : Γ ⊢[PRAAx] le F (succ U)) (h : Γ ⊢[PRAAx] within b e Q U) :
    Γ ⊢[PRAAx] qIntegral q (moment (fixedData p F S H Q A l J c U) F Q (succ U) b e) :=
  qIntegral_congr q (exact_projection _ _ _ _ _ _ _ _ _ _ _ _ hp hF hU h).eqSymm
    (visible_integral _ _ hq)

theorem integral (p F S H Q A l J c U b e : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) (hU : Γ ⊢[PRAAx] le F (succ U))
    (hb : Γ ⊢[PRAAx] le one b) (hbU : Γ ⊢[PRAAx] le b (succ U)) :
    Γ ⊢[PRAAx] qIntegral p (moment (fixedData p F S H Q A l J c U) F Q (succ U) b e) :=
  integral_at _ _ _ _ _ _ _ _ _ _ _ _ _ hp (le_trans Common.one_le_two hp.andE₁) hF hU
    (radix_within _ _ _ _ hb hbU)

#print axioms natural_real
#print axioms real_projection
#print axioms integral_at
#print axioms integral

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorMoment
