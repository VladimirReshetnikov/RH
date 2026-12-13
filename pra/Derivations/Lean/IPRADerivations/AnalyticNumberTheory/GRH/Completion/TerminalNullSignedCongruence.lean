import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSignedMatch

/-! Changing each signed summand by a multiple of the modulus preserves
the residue of the integer sum, even for an internal number of terms. -/

set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueSums (weightedVector subst_weightedVector weighted_vector_at weightedCoordinate
  coordinateBody coordinate_body_at)
open RationalSupMetric (numeratorOf subst_numeratorOf)
open Primes (prime)
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_congr zabs_scale)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_of_eq' dvd_mul')
open RationalSupMetric (denominatorOf)
open LeanProofs.IPRA.Foundations.GapDecision (zabs_ofNat subst_zabs)
open private dvd_zabs_add from IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadCodedPAdicIntegrality

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem sum_subst {k : ℕ} (σ : Fin n → PTm k) (b : ZB) (N x : PTm n) :
    (b.sum N x).subst σ = b.sum (Syn.subst σ N) (Syn.subst σ x) := by
  simp only [ZB.sum,ZT.subst,subst_ap2]

theorem signed_sum_congruence (f g : ZB) (q N x y : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      dvd (Syn.shift q) (zabs (f.val (var 0) (Syn.shift x) - g.val (var 0) (Syn.shift y))))) :
    Γ ⊢[PRAAx] dvd q (zabs (f.sum N x - g.sum N y)) := by
  ipra_induct_upto N using [dvd,subst_zabs,sum_subst]
  · have z : ZT.toZ Γ (f.sum zero x - g.sum zero y) = ZT.toZ Γ (ZT.ofNat zero) := by
      simp only [ZT.toZ_sub,ZB.toZ_sum_zero,ZT.toZ_ofNat,Q.mk_zero,map_zero,sub_self]
    exact dvd_congr ((zabs_congr z).eqTrans (zabs_ofNat _)).eqSymm (rem_zero _)
  · ipra_step [ih,hi] with [hq] using [dvd,subst_zabs,sum_subst]
    ipra_scope i sh Δ shifting [q,x,y]
    have e : ZT.toZ Δ ((f.sum i x' - g.sum i y') + (f.val i x' - g.val i y')) =
        ZT.toZ Δ (f.sum (succ i) x' - g.sum (succ i) y') := by
      simp only [ZT.toZ_add,ZT.toZ_sub,ZB.toZ_sum_succ]
      ring
    exact dvd_congr (zabs_congr e)
      (dvd_zabs_add (Common.pos_of_one_le hq) ih (h.allOpen.wk.wk.impE hi))

#print axioms signed_sum_congruence

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
