import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesSampleSlot
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesSampleWitness

/-! The same live observations prove the actual value and the replay
property of a raw sample record. Empty records work without any observations. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (subst_digit)
open RationalArithmetic (multiply)
open TerminalJetExponential (coefficients)
open TerminalFillingKronecker (labelRange)
open GaussianRationalFubini (column_entry)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalModelInstances (all_iff)
open TerminalModelNumerals (Generated)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open RationalDeterminantPrimeIntegral (integral integral_multiply)
open Primes (prime)
open private integral_congr from IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalDeterminantPrimeIntegral

namespace FamilyNetwork
variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

theorem sample_ratio_result (g : Generated M x) (D I W N A E J B m R k r H P G Z C U s : PTm 1)
    (hp : prime a.p ∈ theory M x) (hD : le one D ∈ theory M x)
    (ha : xiIntegralInputs a.p N A B m ∈ theory M x)
    (he : couplingInputs a.p N A E m ∈ theory M x)
    (hw : coefficients a.p W (succ N) ∈ theory M x) (hk : lt k R ∈ theory M x)
    (data : a.ratioCoordinates (theory M x) D I N A E J m k P G Z C U)
    (hs : lt s (seriesCount a.p N J m R H) ∈ theory M x) :
    let V := pw a.p a.J
    let L := sampleRecords a.p V D I W N A J B m R k r H G Z C U
    (linearCell a.p D I W N A J B m R k r H s ≐ powerTerm a.p V D (entry L s)) ∈ theory M x ∧
      a.replaySlots D I (theory M x) P (entry L s) := by
  intro V L
  let T := seriesStride a.p N J m R H
  let Y := spotTables a.p N J m R k H G Z C U
  have nil : Uses (theory M x) [] := by simp [Uses]
  have every := a.sample_ratio_at (M := M) (x := x) D I W N A E J B m R k r H P G Z C U s
  constructor
  · have hf : (neg (linearCell a.p D I W N A J B m R k r H s ≐ scalarZero) ⟶
        cellRatios a.p V D I N A J B m R k (quo s T) (rem s T) (entry Y s)) ∈ theory M x := by
      intro nz
      change cellRatios a.p V D I N A J B m R k (quo s T) (rem s T) (entry Y s) ∈ theory M x
      unfold cellRatios ratioFactors
      rw [all_iff g]
      simp only [Fm.subst_imp,subst_lt,subst_ratioFactor,subst_entry,subst_inst3,
        subst_digit,Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero]
      intro j hj
      exact (every j hp ha he hk data hs nz hj).1
    have ctx := prepend hp (prepend hD (prepend ha (prepend hw (prepend hk (prepend hs (prepend hf nil))))))
    exact close (maximal M x) ctx (routed_ratio_term a.p V D I W N A J B m R k r
      (quo s T) (rem s T) (entry Y s) (entry L s) (item ctx 0)
      (pw_one_le (le_trans Common.one_le_two (item ctx 0).andE₁) a.J)
      (item ctx 1) (item ctx 2) (item ctx 3) (item ctx 4)
      (series_record_at a.p V D I W N A J B m R k r H Y s (item ctx 5)) (item ctx 6))
  intro j hj
  have use := prepend hs (prepend hj nil)
  have h := close (maximal M x) use (series_record_slot a.p V D I W N A J B m R k r H Y s j
    (item use 0) (item use 1))
  obtain ⟨l,e,u,F,b,t,y,hl,hb,hu,deg,hb',hy,grade,coord⟩ := (every j hp ha he hk data hs h.1 h.2.1).2
  have read : slotReads a.p (entry L s) (entry Y s) j ∈ theory M x := h.2.2
  have eqs := prepend read (prepend grade (prepend coord nil))
  exact ⟨l,e,u,F,b,t,y,hl,hb,hu,deg,hb',hy,
    close (maximal M x) eqs ((item eqs 0).andE₁.eqTrans (item eqs 1)),
    close (maximal M x) eqs ((item eqs 0).andE₂.eqTrans (item eqs 2))⟩

#print axioms sample_ratio_result

end FamilyNetwork

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
