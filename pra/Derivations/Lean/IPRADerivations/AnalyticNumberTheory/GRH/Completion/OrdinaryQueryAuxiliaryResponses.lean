import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQuerySourcePlans

/-! # Sampling the auxiliary columns without a lift or a sign

The address expansion acts only on the selected prefix. A later
column can therefore point directly into the supplementary list
on the same mesh. Its addresses are indexed by translated class
and coordinate, with no support index. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 82000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open_ipra
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.SequenceComposition (length entry_congr)
open LeanProofs.IPRA.Foundations.SequenceRowMajor (prefixAddresses prefixAddress_tail)
open LeanProofs.IPRA.Foundations.Table (cell)

namespace TerminalLatticeSample

open LeanProofs.IPRA.Analysis.GaussianScalarColumnSelection (cell_congr)

theorem direct_sample {n : ℕ} {Γ : List (Fm PTm n)}
    (F m L μ P c N b G X r h j τ l H : PTm n)
    (hh : Γ ⊢[PRAAx] lt h c) (hj : Γ ⊢[PRAAx] lt j b)
    (ha : Γ ⊢[PRAAx] le r j) (ht : Γ ⊢[PRAAx] lt τ G) (hl : Γ ⊢[PRAAx] lt l N)
    (code : Γ ⊢[PRAAx] polynomial L (cell (fstT (cell P h j)) τ l) ≐ H) :
    Γ ⊢[PRAAx] cell (cell (responseTable (pool F m L μ) P c N b G X r) h j) τ l ≐ samples F H m μ := by
  let W := pool F m L μ
  have e := responseTable_direct W P N G X hh hj ha
  refine (cell_congr e (.eqRefl τ) (.eqRefl l)).eqTrans ((matrix_at _ _ _ _ _ _ ht hl).eqTrans ?_)
  refine (pool_at F m L μ _).eqTrans ?_
  change Γ ⊢[PRAAx] samples F (polynomial L _) m μ ≐ _
  ipra_rw [code] using [subst_samples]

#print axioms direct_sample

end TerminalLatticeSample

namespace OrdinaryInvolutionBounded.TranslatedTable.PoolSide

open OrdinaryInvolutionQueryRule (Request)
open PrincipalSlots (groupSize)
open TerminalLatticeSample (direct_sample polynomial subst_polynomial)
open TerminalTraceGram renaming Data → TraceData

variable {M : PRAModel} {z : M.V}

theorem auxiliary_response (y : PoolSide) (q : Request) (d : TraceData 1)
    (b r F J μ L V h j τ l k : PTm 1)
    (hx : dominatesAt M z (var 0)) (classes : d.classes = rowCount b (var 0))
    (hh : lt h d.classes ∈ theory M z) (hj : lt j d.columns ∈ theory M z)
    (ha : le r j ∈ theory M z) (hv : lt j (length V) ∈ theory M z)
    (hs : lt (entry L j) (groupSize (var 0)) ∈ theory M z)
    (ht : lt τ (groupSize (var 0)) ∈ theory M z) (hl : lt l d.coordinates ∈ theory M z)
    (hk : lt k (length y.supplement) ∈ theory M z) :
    let index := responseClass b (var 0) b L h j τ
    let addresses := prefixAddresses V r (liftCount b (var 0)) d.support d.coordinates
    let Y := (y.onLifts b L addresses d.columns).withScalar q F J d.degree
    (entry (entry (entry V j) index) l ≐ length y.values+k) ∈ theory M z →
    (cell (cell (Y.table d r F μ).responses h j) τ l ≐ TerminalLatticeSample.samples F (entry y.supplement k) d.degree μ) ∈
      theory M z := by
  intro index addresses Y addr
  have row := hh
  rw [classes] at row
  have read := hx.response_address_direct b L addresses l row hj hs ht
  ipra_derive [hh,hj,ha,hv,ht,hl,hk,read,addr]
  have e := prefixAddress_tail V r (liftCount b (var 0)) d.support d.coordinates j ha hv
  have atIndex := entry_congr (entry_congr e (.eqRefl index)) (.eqRefl l)
  have key := read.eqTrans (atIndex.eqTrans addr)
  refine direct_sample F d.degree Y.values μ Y.responses d.classes d.coordinates d.columns
    (groupSize (var 0)) d.support r h j τ l _ hh hj ha ht hl ?_
  change _ ⊢[PRAAx] polynomial Y.values
    (cell (fstT (cell (responseAddresses b (var 0) b L addresses d.columns) h j)) τ l) ≐ _
  ipra_rw [key] using [subst_polynomial]
  exact y.auxiliary_polynomial q F J d.degree k hk

#print axioms auxiliary_response

end OrdinaryInvolutionBounded.TranslatedTable.PoolSide
end LeanProofs.IPRA.AnalyticNumberTheory.GRH
