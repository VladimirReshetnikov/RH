import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleExt

/-! Read a table of polynomial addresses directly in canonical
form. On a faithful sample pool this table agrees as a code with
the result of the trace recovery program. -/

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
open TerminalLatticeSource (integers subst_integers observed subst_observed)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def faithful (A W L m : PTm n) := Fm.all
  (element (Syn.shift A) (Syn.shift m) (get (Syn.shift W) (var 0)) ≐
    normalized (polynomial (Syn.shift L) (var 0)) (Syn.shift m))

def raw (L m U i j : PTm n) := normalized (polynomial L (cell U i j)) m

def rawBody : PTm 3 :=
  raw (fstT (var 2)) (fstT (sndT (var 2))) (sndT (sndT (var 2))) (var 0) (var 1)

def coefficients (L m U h k : PTm n) := table rawBody h k (pairT L (pairT m U))

ipra_subst faithful [Syn.subst_shift,Syn.shift_subst]
ipra_subst raw
ipra_subst coefficients

theorem faithful_pool (F m L D u : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (int : Γ ⊢[PRAAx] integers F m) (rank : Γ ⊢[PRAAx] TerminalEulerRank.test F m)
    (hu : Γ ⊢[PRAAx] le (mesh F m L D) u) :
    Γ ⊢[PRAAx] faithful (observed F m u) (pool F m L u) L m := by
  unfold faithful
  ipra_enter [] with [hm,int,rank,hu] using [subst_mesh,subst_pool,subst_observed,
    subst_integers,TerminalEulerRank.subst_test]
  exact (exact_at _ _ _ _ _ _ hm int rank hu).andE₂

theorem raw_at (L m U h k i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i h) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] cell (coefficients L m U h k) i j ≐ raw L m U i j := by
  refine (table_lookup rawBody h k (pairT L (pairT m U)) i j hi hj).eqTrans ?_
  ipra_eval [rawBody]

theorem coefficients_at (A W L m U h k i j : PTm n) (s : Γ ⊢[PRAAx] faithful A W L m)
    (hi : Γ ⊢[PRAAx] lt i h) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] cell (fields A m (matrix W U h k) h k) i j ≐ cell (coefficients L m U h k) i j := by
  have e := raw_at L m U h k i j hi hj
  refine (at_fields _ _ _ _ _ _ _ hi hj).eqTrans (Prf.eqTrans ?_ e.eqSymm)
  ipra_rw [matrix_at W U h k i j hi hj]
  ipra_elim s at (cell U i j) using [faithful,raw]

theorem coefficients_eq (A W L m U h k : PTm n) (s : Γ ⊢[PRAAx] faithful A W L m) :
    Γ ⊢[PRAAx] fields A m (matrix W U h k) h k ≐ coefficients L m U h k := by
  refine table_ext _ _ _ _ _ _ ?_
  unfold sameCells sameList
  ipra_enter [hi,hj] with [s] using [subst_faithful,subst_fields,subst_matrix,subst_coefficients]
  exact coefficients_at _ _ _ _ _ _ _ _ _ s hi hj

#print axioms faithful_pool
#print axioms coefficients_at
#print axioms coefficients_eq

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
