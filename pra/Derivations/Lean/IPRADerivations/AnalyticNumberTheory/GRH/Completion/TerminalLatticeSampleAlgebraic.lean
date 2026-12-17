import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSamplePacket

/-! The entire table of packets can be built from coefficients
without running a root solver. The equality includes auxiliary
columns after the selected cutoff. -/

set_option autoImplicit false
set_option maxHeartbeats 530000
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
open RationalArithmetic (select select_zero select_one)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def algebraicColumn (L m U N G X r j : PTm n) :=
  select (Signum.sg (monus r j)) (auxiliary L m U N G X) (primary L m U N G X)

def algebraicBody : PTm 3 :=
  let a := fstT (var 2)
  let b := sndT (var 2)
  algebraicColumn (fstT (fstT a)) (sndT (fstT a)) (cell (fstT (sndT a)) (var 0) (var 1))
    (sndT (sndT a)) (fstT (fstT b)) (sndT (fstT b)) (sndT b) (var 1)

def algebraic (L m P c N k G X r : PTm n) :=
  table algebraicBody c k (TerminalTraceFamily.data L m P N G X r)

ipra_subst algebraicColumn
ipra_subst algebraic

theorem algebraic_at (L m P c N k G X r p j : PTm n)
    (hp : Γ ⊢[PRAAx] lt p c) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] cell (algebraic L m P c N k G X r) p j ≐
      algebraicColumn L m (cell P p j) N G X r j := by
  refine (table_lookup algebraicBody c k (TerminalTraceFamily.data L m P N G X r) p j hp hj).eqTrans ?_
  ipra_eval [algebraicBody,TerminalTraceFamily.data]

theorem selected_column (L m P c N k G X r t j : PTm n)
    (ht : Γ ⊢[PRAAx] lt t c) (hj : Γ ⊢[PRAAx] lt j r) (hr : Γ ⊢[PRAAx] le r k) :
    Γ ⊢[PRAAx] cell (algebraic L m P c N k G X r) t j ≐ primary L m (cell P t j) N G X :=
  (algebraic_at _ _ _ _ _ _ _ _ _ _ _ ht (lt_of_lt_of_le hj hr)).eqTrans
    (select_one _ _ _ (Common.sg_of_one_le (Common.one_le_monus_of_lt j r hj)))

theorem auxiliary_column (L m P c N k G X r t j : PTm n)
    (ht : Γ ⊢[PRAAx] lt t c) (hj : Γ ⊢[PRAAx] lt j k) (hr : Γ ⊢[PRAAx] le r j) :
    Γ ⊢[PRAAx] cell (algebraic L m P c N k G X r) t j ≐ auxiliary L m (cell P t j) N G X :=
  (algebraic_at _ _ _ _ _ _ _ _ _ _ _ ht hj).eqTrans
    (select_zero _ _ _ ((Common.congrSg hr).eqTrans Signum.sg_zero))

theorem column_eq (A W L m U N G X r j : PTm n) (s : Γ ⊢[PRAAx] faithful A W L m) :
    Γ ⊢[PRAAx] TerminalTraceFamily.column A m (column W U N G X r j) N G X r j ≐
      algebraicColumn L m U N G X r j := by
  unfold TerminalTraceFamily.column column algebraicColumn
  ipra_cases (lt_or_le j r) as [l,h] with [s]
  · have e := Common.sg_of_one_le (Common.one_le_monus_of_lt j r l)
    refine (select_one _ _ _ e).eqTrans (Prf.eqTrans ?_ (select_one _ _ _ e).eqSymm)
    ipra_rw [select_one _ (direct W U N G) (selected W U N G X) e]
    exact primary_eq _ _ _ _ _ _ _ _ s
  · have e := (Common.congrSg h).eqTrans Signum.sg_zero
    refine (select_zero _ _ _ e).eqTrans (Prf.eqTrans ?_ (select_zero _ _ _ e).eqSymm)
    ipra_rw [select_zero _ (direct W U N G) (selected W U N G X) e]
    exact auxiliary_eq _ _ _ _ _ _ _ _ s

theorem family_cell (A W L m P c N k G X r p j : PTm n) (s : Γ ⊢[PRAAx] faithful A W L m)
    (hp : Γ ⊢[PRAAx] lt p c) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] cell (TerminalTraceFamily.family A m (family W P c N k G X r) c N k G X r) p j ≐
      cell (algebraic L m P c N k G X r) p j := by
  refine (TerminalTraceFamily.lookup _ _ _ _ _ _ _ _ _ _ _ hp hj).eqTrans
    (Prf.eqTrans ?_ (algebraic_at _ _ _ _ _ _ _ _ _ _ _ hp hj).eqSymm)
  ipra_rw [column_at W P c N k G X r p j hp hj]
  exact column_eq _ _ _ _ _ _ _ _ _ _ s

theorem family_eq (A W L m P c N k G X r : PTm n) (s : Γ ⊢[PRAAx] faithful A W L m) :
    Γ ⊢[PRAAx] TerminalTraceFamily.family A m (family W P c N k G X r) c N k G X r ≐
      algebraic L m P c N k G X r := by
  refine table_ext _ _ _ _ _ _ ?_
  unfold sameCells sameList
  ipra_enter [hp,hj] with [s] using [subst_faithful,subst_family,subst_algebraic,TerminalTraceFamily.subst_family]
  exact family_cell _ _ _ _ _ _ _ _ _ _ _ _ _ s hp hj

#print axioms algebraic_at
#print axioms selected_column
#print axioms auxiliary_column
#print axioms column_eq
#print axioms family_cell
#print axioms family_eq

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
