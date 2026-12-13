import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesSampleTemplate

/-! Tabulate all shared fractions once for the whole family. The width
is identical for every sample, even when some scalar entries vanish. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open RationalArithmetic (multiply subst_multiply select_zero select_one)
open RationalAlgebra (multiply_congr)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open TerminalJetExponential (multiply_zero_left multiply_zero_right)
variable {n : ℕ} {Γ : List (Fm PTm n)}

def sharedSlot (p V D I N J m R k H G Z C s : PTm n) :=
  let T := seriesStride p N J m R H
  sharedCell p V D I N J m R k (quo s T) (rem s T) G Z C
ipra_subst sharedSlot

def sharedBasis (p V D I N J m R k H G Z C : PTm 1) :=
  sequence (sharedSlot (Syn.shift p) (Syn.shift V) (Syn.shift D) (Syn.shift I)
    (Syn.shift N) (Syn.shift J) (Syn.shift m) (Syn.shift R) (Syn.shift k) (Syn.shift H)
    (Syn.shift G) (Syn.shift Z) (Syn.shift C) (var 0)) (seriesCount p N J m R H) (var 0)

theorem sample_read_shift (x i : PTm 1) : Syn.subst ![i,var 0] (Syn.shift x) = x := by
  simp only [Syn.shift,Syn.subst_subst]
  have e : (fun j : Fin 1 => Syn.subst ![i,var 0] (var j.succ)) = var := by
    funext j
    fin_cases j
    simp [Syn.subst_var]
  rw [e,Syn.subst_id]

theorem shared_basis_at {Δ : List (Fm PTm 1)} (p V D I N J m R k H G Z C s : PTm 1)
    (hs : Δ ⊢[PRAAx] lt s (seriesCount p N J m R H)) :
    Δ ⊢[PRAAx] entry (sharedBasis p V D I N J m R k H G Z C) s ≐
      sharedSlot p V D I N J m R k H G Z C s := by
  refine (sequence_decode _ hs).eqTrans ?_
  simp only [inst2,subst_sharedSlot,sample_read_shift,Syn.subst_var,Matrix.cons_val_zero]
  exact .eqRefl _

def sharedOrEmpty (v b : PTm n) := v ≐ emptyPack ⋎ recordKey v ≐ b
ipra_subst sharedOrEmpty

theorem routed_shared (p V D I W N A J B m R k r i t Y G Z C U v b : PTm n)
    (hy : Γ ⊢[PRAAx] Y ≐ spotVectors p N J m R k i t G Z C U)
    (hv : Γ ⊢[PRAAx] v ≐ routedPack p V D I W N A J B m R k r i t Y)
    (hb : Γ ⊢[PRAAx] b ≐ sharedCell p V D I N J m R k i t G Z C) :
    Γ ⊢[PRAAx] sharedOrEmpty v b := by
  ipra_cases (eq_or_ne (xiCell p D I W N A J B m R k r i t) scalarZero)
    as [zero,nz] with [hy,hv,hb]
  · exact .orI₁ (hv.eqTrans (select_one _ _ _ (eqb_of_eq zero)))
  refine .orI₂ (Prf.eqTrans ?_ hb.eqSymm)
  ipra_rw [hv.eqTrans (select_zero _ _ _ (eqb_of_ne nz))] using [subst_recordKey]
  exact erased_live _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hy

#print axioms sample_read_shift
#print axioms shared_basis_at
#print axioms routed_shared

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
