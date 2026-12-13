import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPowerContractionRead

/-! Columnwise agreement after reduction suffices to recover the full
coupling coefficient at the same precision. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open HeckeColengthResidueSums (scalarVector)

theorem column_contraction (p F S H A X Y N j m l fData : PTm n) (f : PTm 2)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) (hl : Γ ⊢[PRAAx] lt l F)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      rem (inst2 f (var 0) (Syn.shift fData)) (Syn.shift (pw p (succ H))) ≐
        entry (scalarVector (Syn.shift (pw p (succ H))) (Syn.shift F) (Syn.shift (multinomial A N))
          (monomialTerm (Syn.shift p) (Syn.shift F) (Syn.shift S) (Syn.shift H) (Syn.shift A)
            (Syn.shift X) (Syn.shift Y) (Syn.shift N) (Syn.shift j) (var 0))) (Syn.shift l))) :
    Γ ⊢[PRAAx] rem (ap2 (sumF f) m fData) (pw p (succ H)) ≐
      entry (couplingCoefficient p F S H A X Y N j m) l := by
  have pos := Common.pos_pw (Common.pos_of_two_le hp.andE₁) (succ H)
  refine Prf.eqTrans ?_ (contraction_sum _ _ _ _ _ _ _ _ _ _ _ hp hF hl).eqSymm
  refine rem_sum_congr f contractionBody fData (contractionArgs p F S H A X Y N j l) m pos ?_
  ipra_enter [ha] with [pos] using [subst_contractionArgs]
  refine (rem_eq_of_eq_rem pos ?_).eqSymm
  refine (contraction_body_at _ _ _ _ _ _ _ _ _ _ _).eqTrans ?_
  simpa only [Syn.shift,subst_multinomial,pw,subst_ap2,PTm.subst_succ] using
    (h.allOpen.wk.impE ha).eqSymm

#print axioms column_contraction

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
