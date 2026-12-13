import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSamplePool
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGeneratorReference

/-! Replace each entry of an address matrix by its
labelled sample. Translate all the response matrices with the
same pool as the support column and the group weights. -/

set_option autoImplicit false
set_option maxHeartbeats 360000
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

variable {n : ℕ} {Γ : List (Fm PTm n)}

def matrixBody : PTm 3 :=
  get (fstT (var 2)) (cell (sndT (var 2)) (var 0) (var 1))

def matrix (W U h k : PTm n) :=
  table matrixBody h k (pairT W U)

def responseBody : PTm 2 :=
  let a := fstT (var 1)
  let b := sndT (var 1)
  matrix (fstT a) (response (sndT a) (var 0)) (fstT b) (sndT b)

def translations (W U N G X : PTm n) :=
  sequence responseBody G (pairT (pairT W U) (pairT X N))

def selected (W U N G X : PTm n) :=
  pairT (translations W U N G X) (pairT (matrix W (support U) X one) (matrix W (group U) G one))

def direct (W U N G : PTm n) :=
  pairT (matrix W (fstT U) G N) (matrix W (sndT U) G one)

ipra_subst matrix
ipra_subst translations
ipra_subst selected
ipra_subst direct

theorem matrix_at (W U h k i j : PTm n) (hi : Γ ⊢[PRAAx] lt i h) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] cell (matrix W U h k) i j ≐ get W (cell U i j) := by
  refine (table_lookup matrixBody h k (pairT W U) i j hi hj).eqTrans ?_
  ipra_eval [matrixBody]

theorem response_at (W U N G X t : PTm n) (ht : Γ ⊢[PRAAx] lt t G) :
    Γ ⊢[PRAAx] response (selected W U N G X) t ≐ matrix W (response U t) X N := by
  refine (entry_congr (fst_pair _ _) (.eqRefl t)).eqTrans
    ((sequence_decode responseBody (x := pairT (pairT W U) (pairT X N)) ht).eqTrans ?_)
  ipra_eval [responseBody]

theorem from_pool {A W m D B T i : PTm n} (h : Γ ⊢[PRAAx] ready A W m D B)
    (e : Γ ⊢[PRAAx] T ≐ get W i) : Γ ⊢[PRAAx] source A m D B T := by
  refine transport_source e ?_
  ipra_elim h at i using [ready]

theorem from_matrix {A W m D B T U h k i j : PTm n} (a : Γ ⊢[PRAAx] ready A W m D B)
    (e : Γ ⊢[PRAAx] T ≐ matrix W U h k) (hi : Γ ⊢[PRAAx] lt i h) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] source A m D B (cell T i j) :=
  from_pool a ((cell_congr e (.eqRefl i) (.eqRefl j)).eqTrans (matrix_at _ _ _ _ _ _ hi hj))

#print axioms matrix_at
#print axioms response_at
#print axioms from_pool
#print axioms from_matrix

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
