import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullTupleTriangle

/-! Read the exact last surviving weight at a triangular coordinate, regardless of how many words code invalid tuples. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueSums (weightedVector subst_weightedVector weighted_vector_at coordinateBody coordinate_body_at)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem tuple_isolate (p F S H Q A T L l v : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hl : Γ ⊢[PRAAx] lt l F)
    (hv : Γ ⊢[PRAAx] lt v L) (live : Γ ⊢[PRAAx] neg (rem (entry A v) (pw p (succ H)) ≐ zero))
    (tri : Γ ⊢[PRAAx] tupleTriangle p F S H Q A T L l) :
    let q := pw p (succ H)
    let t := lastResidue q A L
    Γ ⊢[PRAAx] entry (tupleSum p F S H Q A T L) l ≐ rem (entry A t) q := by
  intro q t
  have h := last_residue _ _ _ _ hv live
  have pos := Common.pos_of_one_le (pw_one_le (le_trans Common.one_le_two hp.andE₁) (succ H))
  refine (weighted_vector_at _ _ _ _ _ _ _ hl).eqTrans ?_
  refine .eqTrans ?_ (rem_rem' _ pos)
  refine congrAp2 remF ((isolate_term _ _ t _ h.andE₁ ?_).eqTrans
    (tuple_pivot _ _ _ _ _ _ _ _ _ tri v hv live)) (.eqRefl _)
  dsimp only [t,q]
  ipra_enter [hw,ne] with [tri] using [subst_tupleTriangle,subst_lastResidue,subst_tupleData]
  exact tuple_off _ _ _ _ _ _ _ _ _ tri _ hw ne

#print axioms tuple_isolate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
