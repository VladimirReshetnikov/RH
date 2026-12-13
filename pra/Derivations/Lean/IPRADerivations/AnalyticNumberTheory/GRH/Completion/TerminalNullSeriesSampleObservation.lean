import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesSampleGrid

/-! One live sample provides all spot inequalities for the column.
The resulting valuation depends only on its exponential order. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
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

theorem sample_charge_value (g : Generated M x) (p V D I W N A E J B m R k r H G Z C s : PTm 1)
    (hp : prime p ∈ theory M x) (hV : le one V ∈ theory M x) (hD : le one D ∈ theory M x)
    (ha : xiIntegralInputs p N A B m ∈ theory M x) (he : couplingInputs p N A E m ∈ theory M x)
    (hk : lt k R ∈ theory M x)
    (data : ∀ b z : PTm 1, seriesSpot p N A E J m k b z ∈ theory M x →
      chargedSlot p V D I (tableItem G b z) (tableItem Z b z) (tableItem C b z) ∈ theory M x)
    (live : neg (linearCell p D I W N A J B m R k r H s ≐ scalarZero) ∈ theory M x) :
    let i := quo s (seriesStride p N J m R H)
    let b := sharedSlot p V D I N J m R k H G Z C s
    ZT.eq (RationalPrimeValuation.value p (blendFactor p V D b)) (orderCost p D I i) ∈ theory M x := by
  intro i b
  let t := rem s (seriesStride p N J m R H)
  let vec := spotVector p N J m R k i t
  have nil : Uses (theory M x) [] := by simp [Uses]
  have h : chargedSpots p V D I (vec G) (vec Z) (vec C) i ∈ theory M x := by
    unfold chargedSpots
    rw [all_iff g]
    simp only [Fm.subst_imp,subst_lt,subst_chargedSlot,subst_entry,Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero]
    intro j hj
    change lt j i ∈ theory M x at hj
    have ctx := prepend hp (prepend ha (prepend he (prepend hk (prepend live (prepend hj nil)))))
    have spot := close (maximal M x) ctx (cell_spot p D I W N A E J B m R k r i t j
      (item ctx 0) (item ctx 1) (item ctx 2) (item ctx 3) (item ctx 4) (item ctx 5)).andE₁
    have pay := data _ _ spot
    have use := prepend hj (prepend pay nil)
    change chargedSlot p V D I (entry (vec G) j) (entry (vec Z) j) (entry (vec C) j) ∈ theory M x
    apply close (maximal M x) use
    unfold vec
    ipra_rw [spot_vector_at p N J m R k i t G j (item use 0),spot_vector_at p N J m R k i t Z j (item use 0),
      spot_vector_at p N J m R k i t C j (item use 0)] using [subst_chargedSlot]
    exact item use 1
  have use := prepend hp (prepend hV (prepend hD (prepend h nil)))
  exact close (maximal M x) use (charged_value p V D I (cellIndices p N J m R i t) (vec G) (vec Z) (vec C) i
    (item use 0) (item use 1) (item use 2) (item use 3))

#print axioms sample_charge_value

end FamilyNetwork

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
