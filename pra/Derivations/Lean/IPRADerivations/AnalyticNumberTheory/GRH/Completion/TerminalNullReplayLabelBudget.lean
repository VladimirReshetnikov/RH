import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayLabelNetwork
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullKroneckerPowers

/-! The entire ambient rectangle fits one site digit, even before restricting to a
particular source fibre. The last exponent below the stride leaves room for every
multiplicity strictly below the diagram radix. -/

set_option autoImplicit false
set_option maxHeartbeats 485000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLabel

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open TerminalDiagramRadix (diagram_radix_positive)
open TerminalFillingPolynomialMinor (exponentAt)
open MinorSite (radix)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable (a : FamilyNetwork n)

def budget (s : PTm n) :=
  siteWeight a.p a.J a.spacing s * pw (radix a.records s) (pairT a.m a.N)

theorem exponent_le (E s r i k : PTm n) (hi : Γ ⊢[PRAAx] lt i a.m)
    (hk : Γ ⊢[PRAAx] lt k a.N) (label : Γ ⊢[PRAAx] cell E r k ≐ pairT i k) :
    Γ ⊢[PRAAx] le (siteWeight a.p a.J a.spacing s * exponentAt E (radix a.records s) r k)
      (budget a s) := by
  have pos : Γ ⊢[PRAAx] le one (radix a.records s) :=
    le_of_lt (diagram_radix_positive _ _)
  exact mul_le_mul_left _ (pw_le_pw_exp pos (le_congr label.eqSymm (.eqRefl _)
    (pairT_mono (le_of_lt hi) (le_of_lt hk))))

theorem rectangle_capacity (s : PTm n) (hp : Γ ⊢[PRAAx] prime a.p)
    (hs : Γ ⊢[PRAAx] lt s a.Q) :
    Γ ⊢[PRAAx] le (siteWeight a.p a.J a.spacing s *
      pw (radix a.records s) (directionStride a.m a.N)) a.degree := by
  let X := tupleExtents a.records a.Q
  let R := tupleRadices a.records a.Q
  have bound := le_trans (le_trans (le_add_left _ _) (radix_budget_at X R a.Q s hs))
    (radix_budget_power a.p X R a.Q hp)
  have rb := le_congr (tuple_radix_at a.records a.Q s hs) (.eqRefl _) bound
  have width := pw_pow (Γ := Γ) a.p (radixBudget X R a.Q) (directionStride a.m a.N)
  exact site_capacity a.p a.J a.spacing a.Q a.degree s _ (le_trans Common.one_le_two hp.andE₁)
    hs (le_refl _) (le_congr (.eqRefl _) width (pw_le_pw _ rb))

theorem budget_lt (s : PTm n) (hp : Γ ⊢[PRAAx] prime a.p) (hs : Γ ⊢[PRAAx] lt s a.Q) :
    Γ ⊢[PRAAx] lt (budget a s) a.degree :=
  lt_of_lt_of_le (kronecker_weight_lt a.p (siteShift a.J a.spacing s) (radix a.records s)
    (pairT a.m a.N) (directionStride a.m a.N) (le_trans Common.one_le_two hp.andE₁)
    (diagram_radix_positive _ _) (le_refl _)) (rectangle_capacity a s hp hs)

theorem multiple_lt (s d : PTm n) (hp : Γ ⊢[PRAAx] prime a.p)
    (hs : Γ ⊢[PRAAx] lt s a.Q) (hd : Γ ⊢[PRAAx] lt d (radix a.records s)) :
    Γ ⊢[PRAAx] lt (d * budget a s) a.degree :=
  lt_congr (mul_comm (budget a s) d) (.eqRefl _) (kronecker_power_lt a.p (siteShift a.J a.spacing s)
    (radix a.records s) a.degree (pairT a.m a.N) (directionStride a.m a.N) d
    (le_trans Common.one_le_two hp.andE₁) (le_refl _) hd (rectangle_capacity a s hp hs))

#print axioms exponent_le
#print axioms rectangle_capacity
#print axioms budget_lt
#print axioms multiple_lt

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLabel
