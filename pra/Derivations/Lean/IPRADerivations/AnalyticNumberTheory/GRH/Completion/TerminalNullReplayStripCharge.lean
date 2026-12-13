import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayStripRow

/-! Combine the source and partner charges before reducing the lifted contraction. -/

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

theorem power_charge (p x y t : PTm n) :
    Γ ⊢[PRAAx] pw (pw p x) t * pw p y ≐ pw p (t*x + y) := by
  ipra_rw [pw_pow p x t,mul_comm x t,pw_add p (t*x) y]

theorem charged_pair (p F S H e X Y U V i j u v c d m l : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F)
    (hx : Γ ⊢[PRAAx] rowScale (pw p (succ H)) F (pw p c) X U i u m)
    (hy : Γ ⊢[PRAAx] rowScale (pw p (succ H)) F (pw p d) Y V j v m)
    (hl : Γ ⊢[PRAAx] lt l F) :
    Γ ⊢[PRAAx] entry (liftPairing p F S H e U V u v m) l ≐
      rem (pw p (pw p e*c + d) * entry (liftPairing p F S H e X Y i j m) l) (pw p (succ H)) := by
  have h := scale_pairing p F S H e X Y U V i j u v (pw p c) (pw p d) m hp hF hx hy
  ipra_rw [power_charge p c d (pw p e)] at h using [subst_scaledCoordinates]
  exact ReplaySource.scale_entry _ _ _ _ _ _ h hl

theorem reduce_prime (p H x y : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (eq : Γ ⊢[PRAAx] y ≐ rem x (pw p (succ H))) :
    Γ ⊢[PRAAx] rem y p ≐ rem x p := by
  have pos := le_trans Common.one_le_two hp.andE₁
  exact (congrAp2 remF eq (.eqRefl p)).eqTrans
    (HeckeColengthPrimePrecision.rem_of_multiple_precision _ _ _ _
      (pw_one_le pos _) pos ((pw_succ p H).eqTrans (mul_comm _ _)))

#print axioms power_charge
#print axioms charged_pair
#print axioms reduce_prime

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLinear
