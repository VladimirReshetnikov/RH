import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullEdge

/-! One block per incident edge. A zero orientation flag uses the local
mark and diagram as the source. Otherwise the opposite endpoint is the
source in both price comparisons. -/

set_option autoImplicit false
set_option maxHeartbeats 1540000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_one sel_zero)
open TerminalNullChoice

variable {n : ℕ} {Γ : List (Fm PTm n)}

def edgeData (p J M K Ms Ks T E N : PTm n) :=
  pairT (pairT (pairT p J) (pairT M K)) (pairT (pairT Ms Ks) (pairT (pairT T E) N))

def edgeBlock (p J M K M' K' t e h N : PTm n) :=
  sel (eqb t zero) (sourceBlock p J e M M' K K' N h) (partnerBlock p J e M' M K' K N h)

ipra_subst edgeData
ipra_subst edgeBlock [sel,subst_sourceBlock,subst_partnerBlock]

def incident (h u z : PTm n) :=
  let a := fstT (fstT z)
  let b := sndT (fstT z)
  let c := fstT (sndT z)
  let t := fstT (sndT (sndT z))
  let N := sndT (sndT (sndT z))
  edgeBlock (fstT a) (sndT a) (fstT b) (sndT b) (entry (fstT c) u) (entry (sndT c) u)
    (entry (fstT t) u) (entry (sndT t) u) h N

ipra_subst incident [subst_edgeBlock]

def edgePriceBody : PTm 2 := incident (fstT (var 1)) (var 0) (sndT (var 1))

def edgePrices (p J M K Ms Ks T E h N L : PTm n) :=
  sequence edgePriceBody L (pairT h (edgeData p J M K Ms Ks T E N))

ipra_subst edgePrices [subst_sequence,subst_edgeData]

theorem incident_at (p J M K Ms Ks T E h N u : PTm n) :
    Γ ⊢[PRAAx] incident h u (edgeData p J M K Ms Ks T E N) ≐
      edgeBlock p J M K (entry Ms u) (entry Ks u) (entry T u) (entry E u) h N := by
  ipra_eval [incident,edgeData,subst_edgeBlock]

theorem edge_prices_at (p J M K Ms Ks T E h N L u : PTm n) (hu : Γ ⊢[PRAAx] lt u L) :
    Γ ⊢[PRAAx] entry (edgePrices p J M K Ms Ks T E h N L) u ≐
      edgeBlock p J M K (entry Ms u) (entry Ks u) (entry T u) (entry E u) h N := by
  refine (sequence_decode edgePriceBody hu).eqTrans ?_
  ipra_eval [edgePriceBody,subst_incident]
  exact incident_at _ _ _ _ _ _ _ _ _ _ _

variable (p J M K Ms Ks T E h N L u e M' K' : PTm n)
    (hu : Γ ⊢[PRAAx] lt u L) (he : Γ ⊢[PRAAx] entry E u ≐ e)
    (hm : Γ ⊢[PRAAx] entry Ms u ≐ M') (hk : Γ ⊢[PRAAx] entry Ks u ≐ K')

include hu he hm hk

theorem source_prices_at (ht : Γ ⊢[PRAAx] entry T u ≐ zero) :
    Γ ⊢[PRAAx] entry (edgePrices p J M K Ms Ks T E h N L) u ≐ sourceBlock p J e M M' K K' N h := by
  ipra_rw [edge_prices_at p J M K Ms Ks T E h N L u hu,he,hm,hk] using [subst_edgeBlock]
  exact sel_one (eqb_of_eq ht)

theorem partner_prices_at (ht : Γ ⊢[PRAAx] neg (entry T u ≐ zero)) :
    Γ ⊢[PRAAx] entry (edgePrices p J M K Ms Ks T E h N L) u ≐ partnerBlock p J e M' M K' K N h := by
  ipra_rw [edge_prices_at p J M K Ms Ks T E h N L u hu,he,hm,hk] using [subst_edgeBlock]
  exact sel_zero (eqb_of_ne ht)

#print axioms incident_at
#print axioms edge_prices_at
#print axioms source_prices_at
#print axioms partner_prices_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
