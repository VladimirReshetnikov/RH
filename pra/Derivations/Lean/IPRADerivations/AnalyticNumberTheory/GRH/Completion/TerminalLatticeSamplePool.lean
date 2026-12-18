import IPRADerivations.Analysis.Polynomials.Products.RationalAddressMap
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleList

/-! Compute a common pool of labelled samples. The address
operation reduces an arbitrary index modulo the pool size so
the source theorem needs no well-formedness assumption on a
subsequent table of indices. -/

set_option autoImplicit false
set_option maxHeartbeats 390000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (length entry_congr)
open RationalGaussianEmbedding (embed embed_congr)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open GaussianRationalHorner (qmul)
open TerminalLatticeCyclic (moments scale packet subst_moments subst_scale subst_packet)
open TerminalTraceRecovery (vector subst_vector signed)
open TerminalLatticeSource (integers subst_integers radius radius_one observed observed_data
  observed_tracks traceCost subst_traceCost subst_observed)
open TerminalLatticeCyclic (normalized labelled_recovery)
open TerminalTraceGenerator (labels relation element)
open TerminalTraceClock (comparison)
open TerminalGeneratorProjection (source subst_source)
open LeanProofs.IPRA.Foundations.MasterCertificate (subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (subst_length)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def poolBody : PTm 2 :=
  samples (fstT (fstT (var 1))) (entry (sndT (sndT (var 1))) (var 0))
    (sndT (fstT (var 1))) (fstT (sndT (var 1)))

def pool (F m L u : PTm n) :=
  pairT (length L) (sequence poolBody (succ (length L)) (pairT (pairT F m) (pairT u L)))

def get (W i : PTm n) := RationalAddressMap.get W i

def ready (A W m D B : PTm n) :=
  Fm.all (source (Syn.shift A) (Syn.shift m) (Syn.shift D) (Syn.shift B) (get (Syn.shift W) (var 0)))

ipra_subst pool
ipra_subst get [RationalAddressMap.subst_get]
ipra_subst ready [Syn.subst_shift,Syn.shift_subst]

theorem pool_at (F m L u i : PTm n) :
    Γ ⊢[PRAAx] get (pool F m L u) i ≐ samples F (entry L (rem i (succ (length L)))) m u := by
  let x := pairT (pairT F m) (pairT u L)
  let k := succ (length L)
  have hi := (div_mod_at (Γ := Γ) (x := i) (.eqRefl k)).andE₂
  have a : Γ ⊢[PRAAx] get (pool F m L u) i ≐ entry (sequence poolBody k x) (rem i k) := by
    exact RationalAddressMap.get_pair _ _ _
  refine a.eqTrans ((sequence_decode poolBody (x := x) hi).eqTrans ?_)
  ipra_eval [poolBody,x,k]

theorem transport_source {A m D B x y : PTm n} (e : Γ ⊢[PRAAx] x ≐ y)
    (h : Γ ⊢[PRAAx] source A m D B y) : Γ ⊢[PRAAx] source A m D B x := by
  ipra_rw [e]
  exact h

theorem ready_at (F m L D u B i : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (int : Γ ⊢[PRAAx] integers F m) (rank : Γ ⊢[PRAAx] TerminalEulerRank.test F m)
    (hd : Γ ⊢[PRAAx] le one D) (hu : Γ ⊢[PRAAx] le (mesh F m L D) u)
    (hb : Γ ⊢[PRAAx] le (limit F m L) B) :
    Γ ⊢[PRAAx] source (observed F m u) m D B (get (pool F m L u) i) := by
  have hi := (div_mod_at (Γ := Γ) (x := i) (.eqRefl (succ (length L)))).andE₂
  exact transport_source (pool_at _ _ _ _ _) (source_data _ _ _ _ _ _ hm int rank hd
    (le_trans (mesh_at _ _ _ _ _ hi) hu) (le_trans (limit_at _ _ _ _ hi) hb))

theorem pool_ready (F m L D u B : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (int : Γ ⊢[PRAAx] integers F m) (rank : Γ ⊢[PRAAx] TerminalEulerRank.test F m)
    (hd : Γ ⊢[PRAAx] le one D) (hu : Γ ⊢[PRAAx] le (mesh F m L D) u)
    (hb : Γ ⊢[PRAAx] le (limit F m L) B) :
    Γ ⊢[PRAAx] ready (observed F m u) (pool F m L u) m D B := by
  unfold ready
  ipra_enter [] with [hm,int,rank,hd,hu,hb] using [subst_integers,TerminalEulerRank.subst_test,
    subst_mesh,subst_limit,subst_observed,subst_pool]
  exact ready_at _ _ _ _ _ _ _ hm int rank hd hu hb

#print axioms pool_at
#print axioms transport_source
#print axioms ready_at
#print axioms pool_ready

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
