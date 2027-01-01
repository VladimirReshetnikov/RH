import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryTranslatedTable
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleResponses

/-! # Translated response tables from two polynomial lists

Use the same generator and observation mesh for responses and support
weights. The two lists have separate image bounds. Keep the actual
translated point at each address and let the marked projector supply
the group weights independently. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 36000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalCoefficientColumn (columnSources translatedSources)
open TerminalLatticeSource (integers observed)

namespace TerminalLatticeSample

variable {n : ℕ} {Γ : List (Fm PTm n)} {A m T H : PTm n}

theorem column_of_ready (S X : PTm n) {W : PTm n} (w : Γ ⊢[PRAAx] ready A W m T H) :
    Γ ⊢[PRAAx] columnSources A m T H (matrix W S X one) X := by
  unfold columnSources
  ipra_enter [ha] with [w] using [subst_ready,subst_matrix]
  exact from_matrix w (.eqRefl _) ha (le_refl one)

theorem translated_of_ready {M : PRAModel} {z : M.V} {A W m T H : PTm 1}
    (P c N k G X r : PTm 1) (w : ready A W m T H ∈ theory M z) :
    translatedSources M z A (responseTable W P c N k G X r) m T H c N k G X r := by
  intro h hh j hj l hl t ht
  constructor
  · intro sel a ha
    ipra_derive [hh,hj,sel,ht,ha,hl,w]
    exact from_matrix w (responseTable_selected W P N X hh hj sel ht) ha hl
  · intro aux
    ipra_derive [hh,hj,aux,ht,hl,w]
    exact from_matrix w (responseTable_direct W P N G X hh hj aux) ht hl

#print axioms column_of_ready
#print axioms translated_of_ready

end TerminalLatticeSample

namespace OrdinaryInvolutionBounded.TranslatedTable

open PrincipalSlots (groupSize)
open TerminalLatticeSample (responseTable matrix pool limit mesh pool_ready column_of_ready translated_of_ready)
open TerminalTraceGram renaming Data → TraceData

variable {M : PRAModel} {z : M.V}

def ofPool (x : PTm 1) (d : TraceData 1) (r F u L J P S B : PTm 1) : TranslatedTable :=
  ⟨responseTable (pool F d.degree L u) P d.classes d.coordinates d.columns (groupSize x) d.support r,
    matrix (pool F d.degree J u) S d.support one, B⟩

theorem checks_of_pool (x : PTm 1) (d : TraceData 1) (r F u L J P S B T H Y : PTm 1)
    (hm : le one d.degree ∈ theory M z) (int : integers F d.degree ∈ theory M z)
    (rank : TerminalEulerRank.test F d.degree ∈ theory M z) (ht : le one T ∈ theory M z)
    (fine : le (mesh F d.degree L T) u ∈ theory M z)
    (supportFine : le (mesh F d.degree J T) u ∈ theory M z)
    (cap : le (limit F d.degree L) H ∈ theory M z)
    (supportCap : le (limit F d.degree J) B ∈ theory M z)
    (size : le B H ∈ theory M z) (paid : le (d.support*(two*B)) (pw two Y) ∈ theory M z) :
    (ofPool x d r F u L J P S B).checks M z x
      {d with generator := observed F d.degree u} r T H Y := by
  refine ⟨?_,size,paid,?_⟩
  · ipra_derive [hm,int,rank,ht,supportFine,supportCap]
    exact column_of_ready S d.support (pool_ready F d.degree J T u B hm int rank ht supportFine supportCap)
  · apply translated_of_ready
    ipra_derive [hm,int,rank,ht,fine,cap]
    exact pool_ready F d.degree L T u H hm int rank ht fine cap

#print axioms checks_of_pool

end OrdinaryInvolutionBounded.TranslatedTable

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
