import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleWeights

/-! Form the translated response matrices, support and group
weights from the coefficient list alone. Trace recovery yields
this complete packet at every sufficiently fine mesh. -/

set_option autoImplicit false
set_option maxHeartbeats 520000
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
open TerminalGeneratorProjection (source subst_source)
open LeanProofs.IPRA.Foundations.MasterCertificate (subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (subst_length)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalFiberVandermonde (table table_lookup)
open GaussianScalarColumnSelection (cell_congr)
open TerminalThetaPolynomial (response support group)
open GaussianRationalFiberVandermonde (row table_row subst_table subst_row)
open LeanProofs.IPRA.Foundations.SequenceComposition (sequence_congr_bounded)
open TerminalLatticeCyclic (normalized subst_normalized)
open TerminalTraceGenerator (element subst_element)
open TerminalTracePacket (fields weights at_fields subst_fields subst_weights)
open RationalPolynomialBuffersGaussianEmbedding (leftPad)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def shiftBody : PTm 2 :=
  let a := fstT (var 1)
  let b := sndT (var 1)
  coefficients (fstT a) (sndT a) (response (fstT b) (var 0)) (fstT (sndT b)) (sndT (sndT b))

def shifts (L m U N G X : PTm n) :=
  sequence shiftBody G (pairT (pairT L m) (pairT U (pairT X N)))

def primary (L m U N G X : PTm n) :=
  pairT (shifts L m U N G X) (pairT (coefficients L m (support U) X one) (padded L m (group U) G))

def auxiliary (L m U N G X : PTm n) :=
  TerminalThetaAuxiliary.packet (coefficients L m (fstT U) G N) (padded L m (sndT U) G) (pred m) G X

ipra_subst shifts
ipra_subst primary
ipra_subst auxiliary

theorem shift_lookup (L m U N G X t : PTm n) (ht : Γ ⊢[PRAAx] lt t G) :
    Γ ⊢[PRAAx] entry (shifts L m U N G X) t ≐ coefficients L m (response U t) X N := by
  refine (sequence_decode shiftBody (x := pairT (pairT L m) (pairT U (pairT X N))) ht).eqTrans ?_
  ipra_eval [shiftBody]

theorem primary_response (L m U N G X t : PTm n) (ht : Γ ⊢[PRAAx] lt t G) :
    Γ ⊢[PRAAx] response (primary L m U N G X) t ≐ coefficients L m (response U t) X N :=
  (entry_congr (fst_pair _ _) (.eqRefl t)).eqTrans (shift_lookup L m U N G X t ht)

theorem primary_support (L m U N G X : PTm n) :
    Γ ⊢[PRAAx] support (primary L m U N G X) ≐ coefficients L m (support U) X one :=
  (snd_pair (Γ := Γ) (shifts L m U N G X)
    (pairT (coefficients L m (support U) X one) (padded L m (group U) G))).fstE

theorem primary_group (L m U N G X : PTm n) :
    Γ ⊢[PRAAx] group (primary L m U N G X) ≐ padded L m (group U) G :=
  (snd_pair (Γ := Γ) (shifts L m U N G X)
    (pairT (coefficients L m (support U) X one) (padded L m (group U) G))).sndE

theorem shift_at (A W L m U N G X t : PTm n) (s : Γ ⊢[PRAAx] faithful A W L m)
    (ht : Γ ⊢[PRAAx] lt t G) :
    Γ ⊢[PRAAx] entry (TerminalTracePacket.translations A m (selected W U N G X) N G X) t ≐
      entry (shifts L m U N G X) t := by
  let V := selected W U N G X
  have a : Γ ⊢[PRAAx] entry (TerminalTracePacket.translations A m V N G X) t ≐
      fields A m (response V t) X N := by
    refine (sequence_decode TerminalTracePacket.translationBody
      (x := pairT (pairT A m) (pairT V (pairT X N))) ht).eqTrans ?_
    ipra_eval [TerminalTracePacket.translationBody]
  have b := shift_lookup L m U N G X t ht
  refine a.eqTrans (Prf.eqTrans ?_ b.eqSymm)
  unfold V
  ipra_rw [response_at W U N G X t ht]
  exact coefficients_eq _ _ _ _ _ _ _ s

theorem primary_eq (A W L m U N G X : PTm n) (s : Γ ⊢[PRAAx] faithful A W L m) :
    Γ ⊢[PRAAx] TerminalTracePacket.packet A m (selected W U N G X) N G X ≐ primary L m U N G X := by
  refine Common.congrPairT ?_ ?_
  · refine list_ext _ _ _ _ _ ?_
    unfold sameList
    ipra_enter [ht] with [s] using [subst_faithful,subst_selected,subst_shifts,TerminalTracePacket.subst_translations]
    exact shift_at _ _ _ _ _ _ _ _ _ s ht
  · have e := snd_pair (Γ := Γ) (translations W U N G X)
      (pairT (matrix W (support U) X one) (matrix W (group U) G one))
    unfold support group
    ipra_rw [e.fstE,e.sndE]
    exact Common.congrPairT (coefficients_eq _ _ _ _ _ _ _ s) (padded_eq _ _ _ _ _ _ s)

theorem auxiliary_eq (A W L m U N G X : PTm n) (s : Γ ⊢[PRAAx] faithful A W L m) :
    Γ ⊢[PRAAx] TerminalTraceFamily.auxiliary A m (direct W U N G) N G X ≐ auxiliary L m U N G X := by
  unfold TerminalTraceFamily.auxiliary auxiliary direct
  ipra_rw [fst_pair (matrix W (fstT U) G N) (matrix W (sndT U) G one),
    snd_pair (matrix W (fstT U) G N) (matrix W (sndT U) G one),
    coefficients_eq A W L m (fstT U) G N s,padded_eq A W L m (sndT U) G s]

#print axioms shift_lookup
#print axioms primary_response
#print axioms primary_support
#print axioms primary_group
#print axioms shift_at
#print axioms primary_eq
#print axioms auxiliary_eq

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
