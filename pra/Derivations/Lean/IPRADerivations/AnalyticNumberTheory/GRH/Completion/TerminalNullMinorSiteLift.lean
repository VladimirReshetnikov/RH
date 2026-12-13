import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorSiteSum

/-! One and the same polynomial buffer supplies both the right scalar factors and all the lifted coordinates. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSite

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalModelInstances (all_iff)
open TerminalModelNumerals (Generated)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open TerminalFillingProductAction (fillingValid subst_fillingValid)
open GaussianRationalHorner (qzero)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable (a : FamilyNetwork 1)

theorem gaussian_factor {Δ : List (Fm PTm 1)} (Z w s : PTm 1) :
    let p := GaussianRationalTupleExpansion.choiceData a.fullBase w (pairT a.records Z)
    Δ ⊢[PRAAx] inst2 (GaussianRationalTupleExpansion.choiceBody evalBody) s p ≐
      GaussianRationalHorner.evaluate
        (polynomial a.records s (digit a.fullBase w s)) (entry Z s) :=
  (GaussianRationalTupleExpansion.choice_body_at _ _ _ _ _).eqTrans (eval_body_at _ _ _ _)

theorem lifted_factor (H w s : PTm 1) :
    let i := digit a.fullBase w s
    inst2 (a.retainedBody H w) s (var 0) =
      polynomialVector (pw a.p (succ H)) a.degree (siteWeight a.p a.J a.spacing s)
        (polynomial a.records s i) (degree a.records s i) := by
  rw [a.retained_body_at]
  rfl

theorem lifted_factor_at {Δ : List (Fm PTm 1)} (H w s l : PTm 1)
    (hl : Δ ⊢[PRAAx] lt l a.degree) :
    let i := digit a.fullBase w s
    Δ ⊢[PRAAx] entry (inst2 (a.retainedBody H w) s (var 0)) l ≐
      spacedCoefficient (pw a.p (succ H)) (siteWeight a.p a.J a.spacing s)
        (polynomial a.records s i) (degree a.records s i) l := by
  rw [lifted_factor]
  exact polynomial_vector_at _ _ _ _ _ _ hl

#print axioms gaussian_factor
#print axioms lifted_factor
#print axioms lifted_factor_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSite
