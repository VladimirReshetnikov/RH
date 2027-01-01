import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleAlgebraic

/-! # Algebraic packets with independent response and weight lists

The translated entries depend only on the first component of a packet.
Use a dedicated library for the support and a separate recovered group
column. Both selected and auxiliary packets retain the same column. -/

set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence_decode)
open TerminalThetaPolynomial (response support group)
open TerminalTracePacket (fields weights subst_fields subst_weights)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A W V L J m G t : PTm n}

theorem response_fields (A m R Y N G X t : PTm n) (ht : Γ ⊢[PRAAx] lt t G) :
    Γ ⊢[PRAAx] entry (TerminalTracePacket.translations A m (pairT R Y) N G X) t ≐
      fields A m (entry R t) X N := by
  refine (sequence_decode TerminalTracePacket.translationBody
    (x := pairT (pairT A m) (pairT (pairT R Y) (pairT X N))) ht).eqTrans ?_
  ipra_eval [TerminalTracePacket.translationBody,subst_fields]
  unfold response
  ipra_rw [fst_pair R Y]

theorem change_weights (A m R Y Z N G X : PTm n) :
    Γ ⊢[PRAAx] TerminalTracePacket.translations A m (pairT R Y) N G X ≐
      TerminalTracePacket.translations A m (pairT R Z) N G X := by
  refine list_ext _ _ _ _ _ ?_
  unfold sameList
  ipra_enter [ht] using [TerminalTracePacket.subst_translations]
  exact (response_fields _ _ _ _ _ _ _ _ ht).eqTrans (response_fields _ _ _ _ _ _ _ _ ht).eqSymm

def sharedPrimary (L J U S B m N G X : PTm n) :=
  pairT (shifts L m U N G X) (pairT (coefficients J m S X one) B)

def sharedAuxiliary (L U B m N G X : PTm n) :=
  TerminalThetaAuxiliary.packet (coefficients L m (fstT U) G N) B (pred m) G X

ipra_subst sharedPrimary
ipra_subst sharedAuxiliary

theorem shared_primary (U S N X : PTm n) {C B : PTm n} (v : Γ ⊢[PRAAx] faithful A W L m)
    (s : Γ ⊢[PRAAx] faithful A V J m) (e : Γ ⊢[PRAAx] weights A m C G ≐ B) :
    let R := translations W U N G X
    let Y := matrix V S X one
    Γ ⊢[PRAAx] TerminalTracePacket.packet A m (pairT R (pairT Y C)) N G X ≐
      sharedPrimary L J U S B m N G X := by
  intro R Y
  refine Common.congrPairT ?_ ?_
  · have a := primary_eq A W L m U N G X v
    unfold TerminalTracePacket.packet primary at a
    have p := (fst_pair (Γ := Γ) _ _).eqSymm.eqTrans a.fstE
    exact (change_weights _ _ _ _ _ _ _ _).eqTrans p
  · have p := snd_pair (Γ := Γ) R (pairT Y C)
    unfold support group
    ipra_rw [p.fstE,p.sndE]
    exact Common.congrPairT (coefficients_eq _ _ _ _ _ _ _ s) e

theorem shared_auxiliary (U N X : PTm n) {C B : PTm n} (v : Γ ⊢[PRAAx] faithful A W L m)
    (e : Γ ⊢[PRAAx] weights A m C G ≐ B) :
    Γ ⊢[PRAAx] TerminalTraceFamily.auxiliary A m (pairT (matrix W (fstT U) G N) C) N G X ≐
      sharedAuxiliary L U B m N G X := by
  unfold TerminalTraceFamily.auxiliary sharedAuxiliary
  ipra_rw [fst_pair (matrix W (fstT U) G N) C,snd_pair (matrix W (fstT U) G N) C,
    coefficients_eq A W L m (fstT U) G N v,e]

#print axioms response_fields
#print axioms change_weights
#print axioms subst_sharedPrimary
#print axioms subst_sharedAuxiliary
#print axioms shared_primary
#print axioms shared_auxiliary

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
