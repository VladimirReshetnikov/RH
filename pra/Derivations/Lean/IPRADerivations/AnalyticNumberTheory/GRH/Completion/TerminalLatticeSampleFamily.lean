import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleRows

/-! Use the same selected-column cutoff as the trace
reconstruction. This supplies every source in a whole side of
the determinant from one pool of certified observations. -/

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
open TerminalGeneratorCoordinate (selectedRows directRows)
open TerminalGeneratorTranslate (entries)
open RationalArithmetic (select select_one select_zero)
open TerminalGeneratorReference (live)
open TerminalGeneratorReference (sources coordinateSources classSources)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def column (W U N G X r j : PTm n) :=
  select (Signum.sg (monus r j)) (direct W U N G) (selected W U N G X)

def data (W P N G X r : PTm n) :=
  pairT (pairT W P) (pairT (pairT N G) (pairT X r))

def familyBody : PTm 3 :=
  let a := fstT (var 2)
  let b := sndT (var 2)
  column (fstT a) (cell (sndT a) (var 0) (var 1))
    (fstT (fstT b)) (sndT (fstT b)) (fstT (sndT b)) (sndT (sndT b)) (var 1)

def family (W P c N k G X r : PTm n) :=
  table familyBody c k (data W P N G X r)

ipra_subst column
ipra_subst data
ipra_subst family

theorem column_at (W P c N k G X r p j : PTm n)
    (hp : Γ ⊢[PRAAx] lt p c) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] cell (family W P c N k G X r) p j ≐ column W (cell P p j) N G X r j := by
  refine (table_lookup familyBody c k (data W P N G X r) p j hp hj).eqTrans ?_
  ipra_eval [familyBody,data]

theorem live_column (A W m D B U T N G X r y j : PTm n)
    (a : Γ ⊢[PRAAx] ready A W m D B) (hy : Γ ⊢[PRAAx] lt y N)
    (e : Γ ⊢[PRAAx] T ≐ column W U N G X r j) :
    Γ ⊢[PRAAx] live A T m D B y G X r j := by
  unfold live
  refine .andI ?_ ?_
  · ipra_enter [h] with [a,hy,e]
    ipra_rw [e.eqTrans (select_one _ _ _ (Common.sg_of_one_le (Common.one_le_monus_of_lt j r h)))]
    exact selected_rows _ _ _ _ _ _ _ _ _ _ a hy
  · ipra_enter [h] with [a,hy,e]
    ipra_rw [e.eqTrans (select_zero _ _ _ ((Common.congrSg h).eqTrans Signum.sg_zero))]
    exact direct_rows _ _ _ _ _ _ _ _ _ a hy

theorem family_sources (A W m D B P c N k G X r : PTm n) (a : Γ ⊢[PRAAx] ready A W m D B) :
    Γ ⊢[PRAAx] sources A (family W P c N k G X r) m D B c N k G X r := by
  unfold sources classSources coordinateSources
  ipra_enter [hp,hy,hj] with [a] using [subst_family,subst_ready]
  exact live_column _ _ _ _ _ _ _ _ _ _ _ _ _ a hy (column_at _ _ _ _ _ _ _ _ _ _ hp hj)

#print axioms column_at
#print axioms live_column
#print axioms family_sources

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
