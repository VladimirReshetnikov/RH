import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesSampleRoute

/-! Read a sample quotient at a live series slot and locate its
source network occurrence. No quotient has to be integral here. -/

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

def ratioCoordinates (Ω : Set (Fm PTm 1)) (D I N A E J m k P G Z C U : PTm 1) : Prop :=
  ∀ b z : PTm 1, seriesSpot a.p N A E J m k b z ∈ Ω →
    inputRatio a.p (pw a.p a.J) D I A G Z C U b z ∈ Ω ∧
      outerFactorRealized Ω a.p a.degree a.S (succ P) a.m a.J a.N a.directions a.marks a.counts
        a.forward a.inverse a.edges a.r a.Q D I (tableItem G b z) (tableItem Z b z)

theorem sample_ratio_at (D I W N A E J B m R k r H P G Z C U s j : PTm 1)
    (hp : prime a.p ∈ theory M x) (ha : xiIntegralInputs a.p N A B m ∈ theory M x)
    (he : couplingInputs a.p N A E m ∈ theory M x) (hk : lt k R ∈ theory M x)
    (data : a.ratioCoordinates (theory M x) D I N A E J m k P G Z C U)
    (hs : lt s (seriesCount a.p N J m R H) ∈ theory M x)
    (nz : neg (linearCell a.p D I W N A J B m R k r H s ≐ scalarZero) ∈ theory M x)
    (hj : lt j (quo s (seriesStride a.p N J m R H)) ∈ theory M x) :
    let T := seriesStride a.p N J m R H
    let Y := spotTables a.p N J m R k H G Z C U
    slotRatio a.p (pw a.p a.J) D I N A J B m R k (quo s T) (rem s T) (entry Y s) j ∈ theory M x ∧
      a.networkSlot (theory M x) D I P (entry Y s) j := by
  intro T Y
  let b := spotSlot a.p N J m R (quo s T) (rem s T) j
  let z := spotDegree a.p N J m R k (quo s T) (rem s T) j
  have nil : Uses (theory M x) [] := by simp [Uses]
  have use := prepend hp (prepend ha (prepend he (prepend hk (prepend hs (prepend nz (prepend hj nil))))))
  have q := close (maximal M x) use (spot_data a.p D I W N A E J B m R k r H G Z C U s j
    (item use 0) (item use 1) (item use 2) (item use 3) (item use 4) (item use 5) (item use 6))
  obtain ⟨claim,src⟩ := data b z q.1
  refine ⟨?_,a.slot_realized D I P (entry Y s) j G Z C U b z q.2.1 src⟩
  have ctx := prepend q (prepend claim nil)
  exact close (maximal M x) ctx (ratio_from_input a.p (pw a.p a.J) D I N A J B m R k
    (quo s T) (rem s T) G Z C U (entry Y s) b z j (item ctx 0).andE₂.andE₁
      (item ctx 0).andE₂.andE₂ (item ctx 1))

#print axioms sample_ratio_at

end FamilyNetwork

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
