import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplaySourceScale

/-! Multiply two scaled vectors, tracking the entire natural factor
through the product at precision p^(H+1). -/

set_option autoImplicit false
set_option maxHeartbeats 610000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplaySource

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open Primes (prime)
open TerminalJetResidueProducts (scaledCoordinates subst_scaledCoordinates)
open HeckeColengthPackedMinor (modulus width)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem rem_double (q a b x y : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (eq : Γ ⊢[PRAAx] y ≐ rem (a*x) q) :
    Γ ⊢[PRAAx] rem (b*y) q ≐ rem (a*b*x) q := by
  have pos := Common.pos_of_one_le hq
  exact (rem_mul_congr pos (.eqRefl _) (rem_eq_of_eq_rem pos eq)).eqTrans
    (congrAp2 remF (by ipra_ring) (.eqRefl _))

theorem scale_mul_at (p F S H a b A A' B B' l : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F)
    (ha : Γ ⊢[PRAAx] scaledCoordinates (pw p (succ H)) F a A A')
    (hb : Γ ⊢[PRAAx] scaledCoordinates (pw p (succ H)) F b B B')
    (hl : Γ ⊢[PRAAx] lt l F) :
    Γ ⊢[PRAAx] entry (liftMul p F S H A' B') l ≐
      rem (a*b * entry (liftMul p F S H A B) l) (pw p (succ H)) := by
  have hq := pw_one_le (le_trans Common.one_le_two hp.andE₁) (succ H)
  refine (lift_scale_right_at p F S H A' B B' b l hp hF hl hb).eqTrans
    (rem_double _ _ _ _ _ hq ?_)
  exact (entry_congr (lift_comm p F S H A' B hp hF) (.eqRefl l)).eqTrans
    ((lift_scale_right_at p F S H B A A' a l hp hF hl ha).eqTrans
      (congrAp2 remF (congrMul (.eqRefl a)
        (entry_congr (lift_comm p F S H B A hp hF) (.eqRefl l))) (.eqRefl _)))

theorem scale_mul (p F S H a b A A' B B' : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F)
    (ha : Γ ⊢[PRAAx] scaledCoordinates (pw p (succ H)) F a A A')
    (hb : Γ ⊢[PRAAx] scaledCoordinates (pw p (succ H)) F b B B') :
    Γ ⊢[PRAAx] scaledCoordinates (pw p (succ H)) F (a*b)
      (liftMul p F S H A B) (liftMul p F S H A' B') := by
  unfold scaledCoordinates
  ipra_enter [hl] with [hp,hF,ha,hb] using
    [Fermat.subst_prime,subst_scaledCoordinates,subst_liftMul,subst_entry,pw]
  exact scale_mul_at _ _ _ _ _ _ _ _ _ _ _ hp hF ha hb hl

#print axioms rem_double
#print axioms scale_mul_at
#print axioms scale_mul

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplaySource
