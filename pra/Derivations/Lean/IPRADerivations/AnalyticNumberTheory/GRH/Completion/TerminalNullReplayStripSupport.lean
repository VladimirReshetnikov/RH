import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayStripRow

/-! A surviving coefficient of the contraction identifies both of its source addresses. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLinear

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open MinorSubst (linearIndex subst_linearIndex linear_index_lt volume subst_volume address subst_address
  slotSite slotHeight slotOrdinal slotRow slot_indices subst_slotSite subst_slotHeight subst_slotOrdinal subst_slotRow)
open GaussianRationalFiberVandermonde (table subst_table table_lookup)
open HeckeColengthResidueSums (scalarVector subst_scalarVector scalar_vector_at)
open TerminalJetResidueProducts (scaledCoordinates subst_scaledCoordinates)
open Primes (prime)
open Fermat (subst_prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def matchesAt (b s r i : PTm n) :=
  (slotSite b i ≐ s) ⋏ (MinorSubst.slotRow b i ≐ r)
ipra_subst matchesAt [MinorSubst.subst_slotRow]

private theorem eqb_live (a b : PTm n) (h : Γ ⊢[PRAAx] neg (eqb a b ≐ zero)) :
    Γ ⊢[PRAAx] a ≐ b :=
  .orE (eq_or_ne a b) Prf.hyp0 (.botE _ (.impE h.wk (eqb_of_ne Prf.hyp0)))

theorem selector_live (C b s r i : PTm n) (h : Γ ⊢[PRAAx] neg (selector C b s r i ≐ zero)) :
    Γ ⊢[PRAAx] matchesAt b s r i := by
  unfold selector at h
  have pair := Order.factors_ne_zero (Order.factors_ne_zero h).andE₁
  exact .andI (eqb_live _ _ pair.andE₁) (eqb_live _ _ pair.andE₂)

theorem scalar_live (x y f g q t : PTm n) (ht : Γ ⊢[PRAAx] le one t)
    (eq : Γ ⊢[PRAAx] y ≐ rem (pw f t * g * x) q)
    (hy : Γ ⊢[PRAAx] neg (y ≐ zero)) :
    Γ ⊢[PRAAx] neg (f ≐ zero) ⋏ neg (g ≐ zero) := by
  have live : Γ ⊢[PRAAx] neg (pw f t * g * x ≐ zero) :=
    .impI (.impE hy.wk (eq.wk.eqTrans ((congrAp2 remF Prf.hyp0 (.eqRefl _)).eqTrans (rem_zero q))))
  have pow := (congrAp2 powF (Common.pos_of_one_le ht) (.eqRefl f)).eqTrans (pw_succ f (pred t))
  have both := Order.factors_ne_zero (Order.factors_ne_zero live).andE₁
  have split : Γ ⊢[PRAAx] neg (pw f (pred t) * f ≐ zero) :=
    .impI (.impE both.andE₁.wk (pow.wk.eqTrans Prf.hyp0))
  exact .andI (Order.factors_ne_zero split).andE₂ both.andE₂

#print axioms selector_live
#print axioms scalar_live

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLinear
