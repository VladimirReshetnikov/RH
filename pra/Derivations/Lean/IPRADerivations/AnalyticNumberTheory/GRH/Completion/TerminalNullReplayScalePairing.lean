import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayScaleSum

/-! Scale two rows independently in the lifted Frobenius pairing. The first scale is raised to p^e. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLinear

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open Primes (prime)
open Fermat (subst_prime)
open TerminalJetResidueProducts (scaledCoordinates subst_scaledCoordinates)
open HeckeColengthResidueSums (scalarVector subst_scalarVector)
open ReplaySource (scale_mul scale_entry scale_unit from_scalar to_scalar lifted_to_scalar)
open HeckeColengthResidueAdd (subst_sumVector)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def rowScale (q F c X U i u m : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶
    scaledCoordinates (Syn.shift q) (Syn.shift F) (Syn.shift c)
      (cell (Syn.shift X) (Syn.shift i) (var 0)) (cell (Syn.shift U) (Syn.shift u) (var 0)))
ipra_subst rowScale [Syn.subst_shift,Syn.shift_subst,subst_scaledCoordinates,subst_cell]

theorem row_scale_at (q F c X U i u m k : PTm n)
    (hx : Γ ⊢[PRAAx] rowScale q F c X U i u m) (hk : Γ ⊢[PRAAx] lt k m) :
    Γ ⊢[PRAAx] scaledCoordinates q F c (cell X i k) (cell U u k) := by
  ipra_elim hx at k with [hk] using [rowScale,subst_scaledCoordinates,subst_cell]

theorem scale_paired_term (p F S H e X Y U V i j u v c d m k : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F)
    (hx : Γ ⊢[PRAAx] rowScale (pw p (succ H)) F c X U i u m)
    (hy : Γ ⊢[PRAAx] rowScale (pw p (succ H)) F d Y V j v m)
    (hk : Γ ⊢[PRAAx] lt k m) :
    Γ ⊢[PRAAx] scaledCoordinates (pw p (succ H)) F (pw c (pw p e) * d)
      (liftPairedTerm p F S H e X Y i j k) (liftPairedTerm p F S H e U V u v k) :=
  scale_mul p F S H _ _ _ _ _ _ hp hF
    (scale_power p F S H _ _ _ (pw p e) hp hF (row_scale_at _ _ _ _ _ _ _ _ _ hx hk))
    (row_scale_at _ _ _ _ _ _ _ _ _ hy hk)

theorem scale_pairing (p F S H e X Y U V i j u v c d m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F)
    (hx : Γ ⊢[PRAAx] rowScale (pw p (succ H)) F c X U i u m)
    (hy : Γ ⊢[PRAAx] rowScale (pw p (succ H)) F d Y V j v m) :
    Γ ⊢[PRAAx] scaledCoordinates (pw p (succ H)) F (pw c (pw p e) * d)
      (liftPairing p F S H e X Y i j m) (liftPairing p F S H e U V u v m) := by
  refine from_scalar _ _ _ _ _ ?_
  ipra_induct_upto m using [subst_scalarVector,subst_liftPairing]
  · ipra_rw [lift_pairing_zero,lift_pairing_zero] using [subst_scalarVector]
    exact to_scalar _ _ _ _ _ ⟨_,_,rfl⟩ (scale_lift_zero _ _ _ _)
  · ipra_step [ih,hk] with [hp,hF,hx,hy] using
      [subst_scalarVector,subst_liftPairing,subst_prime,subst_rowScale]
    ipra_scope k sh Δ shifting [p,F,S,H,e]
    ipra_rw [lift_pairing_next,lift_pairing_next] using [subst_scalarVector]
    refine lifted_to_scalar p' F' S' H' _ _ _ ⟨_,_,rfl⟩ ?_
    dsimp only [addTerm]
    have fields := lift_fields (Γ := Δ) (Syn.shift p) (Syn.shift F) (Syn.shift S) (Syn.shift H)
    ipra_rw [fields.andE₁,fields.andE₂] using [subst_sumVector,subst_scaledCoordinates]
    exact scale_sum _ _ _ _ _ _ _ (pw_one_le (le_trans Common.one_le_two hp.andE₁) _)
      (from_scalar _ _ _ _ _ ih)
      (scale_paired_term p' F' S' H' e' _ _ _ _ _ _ _ _ _ _ _ _ hp hF hx hy hk)

#print axioms row_scale_at
#print axioms scale_paired_term
#print axioms scale_pairing

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLinear
