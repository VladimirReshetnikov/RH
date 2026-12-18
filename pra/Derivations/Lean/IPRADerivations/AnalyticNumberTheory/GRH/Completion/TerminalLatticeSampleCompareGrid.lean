import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleGramFloor
import IPRADerivations.Core.SpecializeTactic

/-! # Compare two observations to the same polynomial table

Use the labelled root from the first grid for both queries.
Faithful recovery fixes the polynomial coefficients independently
of the observation grid. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 13500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open TerminalCrossStack (stack)
open TerminalGeneratorFilling (filling rect)
open TerminalGeneratorGap (divisor)
open TerminalGeneratorProjection (query)
open TerminalGeneratorRank (denominator)
open TerminalLatticeSource (observed radius gap observed_labels)
open TerminalTraceGram (Data)
open private pass from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleFixed
open private change_block from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleFrameReadings

variable {Γ : List (Fm PTm 1)}
variable (a : Data 1) (L r K u v i R : PTm 1)

def sharedAccuracy :=
  denominator a.degree (radius a.generator a.degree) (divisor (gap a.generator a.degree)) + R

def sharedGrid := mesh a.generator a.degree L (sharedAccuracy a R) + R

theorem shared_query (ha : Γ ⊢[PRAAx] admissible a) (hi : Γ ⊢[PRAAx] lt i a.degree)
    (hR : Γ ⊢[PRAAx] le one R) (hu : Γ ⊢[PRAAx] le (sharedGrid a L R) u)
    (hv : Γ ⊢[PRAAx] le R v) :
    Γ ⊢[PRAAx] query (observed a.generator a.degree u) a.degree
      (radius a.generator a.degree) (divisor (gap a.generator a.degree))
      (sharedAccuracy a R) i (entry (observed a.generator a.degree v) i) R := by
  unfold admissible at ha
  ipra_rcases ha as ⟨hm,int,rk⟩
  have hd : Γ ⊢[PRAAx] le one (sharedAccuracy a R) := le_trans hR (le_add_left _ _)
  have tr := generator _ _ _ u hm int rk hd
    (le_trans (le_add_right _ _) (le_trans (le_add_right _ _) hu))
  have d := observed_labels _ _ R v u hm rk hR hv (le_trans (le_add_left _ _) hu)
  ipra_specialize d at i as close with [hi] using [TerminalLatticeChart.labels]
  unfold TerminalGeneratorSchedule.traces at tr
  ipra_rcases tr as ⟨len,hH,hQ,images,sep,err⟩
  exact .andI len (.andI hH (.andI hQ (.andI images (.andI sep (.andI (le_add_right _ _)
    (.andI err (.andI hi (.andI hR (.andI (le_add_left _ _) close)))))))))

theorem shared_reading (ha : Γ ⊢[PRAAx] admissible a) (hb : Γ ⊢[PRAAx] le one a.rows)
    (hx : Γ ⊢[PRAAx] le one a.support) (hr : Γ ⊢[PRAAx] le r a.columns)
    (hf : Γ ⊢[PRAAx] filling a.filling a.rows a.coordinates K)
    (hi : Γ ⊢[PRAAx] lt i a.degree) (hR : Γ ⊢[PRAAx] le one R)
    (hu : Γ ⊢[PRAAx] le (sharedGrid a L R) u) (hv : Γ ⊢[PRAAx] le R v) :
    let f := fixed a L r
    let z := entry (observed a.generator a.degree v) i
    Γ ⊢[PRAAx] rect (stack false f.right f.entryDegree f.rowCount f.columnCount z)
      (referenceAt a L r u i) f.rowCount f.columnCount (errorAt a L K zero) (capAt a L K zero) R := by
  intro f z
  let D := sharedAccuracy a R
  have q := shared_query a L u v i R ha hi hR hu hv
  unfold admissible at ha
  ipra_rcases ha as ⟨hm,int,rk⟩
  have hmsh : Γ ⊢[PRAAx] le (mesh a.generator a.degree L D) u := le_trans (le_add_right _ _) hu
  have ready := pool_ready _ _ L D u _ hm int rk (le_trans hR (le_add_left _ _)) hmsh (le_refl _)
  have src := family_sources _ _ _ _ _ a.original a.classes a.coordinates a.columns a.group a.support r ready
  have p := at_source false _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ zero _ q hb hx hr hf src
    (fit_self _ _ _ _ _ hR)
  have exacts := faithful_pool _ _ L D u hm int rk hmsh
  have eq := pass a (family_eq _ _ _ _ a.original a.classes a.coordinates a.columns a.group a.support r exacts)
  exact change_block false _ _ _ _ _ _ _ _ eq p

#print axioms shared_query
#print axioms shared_reading

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
