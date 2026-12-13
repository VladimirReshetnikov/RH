import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesInput

/-! Use the original tables of coefficients to realize all live
slots, even when many slots select the same coefficient. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open RationalGaussianEmbedding (scalarZero scalarOne subst_scalarZero subst_scalarOne)
open RationalArithmetic (select subst_select select_zero select_one multiply subst_multiply)
open RationalAlgebra (multiply_congr multiply_commutative multiply_associative)
open TerminalJetExponential (multiply_zero_left multiply_zero_right)
open Primes (prime)
open TerminalFillingKronecker (totalDegree)
open private degreeBody degree_body_at from IPRADerivations.Foundations.KroneckerSubstitution
open private input_next from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullGradedProduct
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalModelInstances (all_iff)
open TerminalModelNumerals (Generated)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open TerminalJetExponential (coefficients scales)
open RationalDeterminantPrimeIntegral (integral)

namespace FamilyNetwork
variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

def inputCoordinates (Ω : Set (Fm PTm 1)) (D I N A E J m k P G Z C U : PTm 1) : Prop :=
  ∀ b z : PTm 1, seriesSpot a.p N A E J m k b z ∈ Ω →
    inputClaim a.p (pw a.p a.J) D I A G Z C U b z ∈ Ω ∧
      outerFactorRealized Ω a.p a.degree a.S (succ P) a.m a.J a.N a.directions a.marks a.counts
        a.forward a.inverse a.edges a.r a.Q D I (tableItem G b z) (tableItem Z b z)

def networkSlot (Ω : Set (Fm PTm 1)) (D I P Y j : PTm 1) : Prop :=
  outerFactorRealized Ω a.p a.degree a.S (succ P) a.m a.J a.N a.directions a.marks a.counts
    a.forward a.inverse a.edges a.r a.Q D I (entry (fstT (fstT Y)) j) (entry (sndT (fstT Y)) j)

theorem slot_realized (D I P Y j G Z C U b z : PTm 1)
    (read : tableReads Y G Z C U b z j ∈ theory M x)
    (src : outerFactorRealized (theory M x) a.p a.degree a.S (succ P) a.m a.J a.N
      a.directions a.marks a.counts a.forward a.inverse a.edges a.r a.Q D I
      (tableItem G b z) (tableItem Z b z)) :
    a.networkSlot (theory M x) D I P Y j := by
  obtain ⟨l,e,u,F,q,t,y,hl,he,hu,deg,hq,hy,grade,coord⟩ := src
  have nil : Uses (theory M x) [] := by simp [Uses]
  have eqs := prepend read (prepend grade (prepend coord nil))
  exact ⟨l,e,u,F,q,t,y,hl,he,hu,deg,hq,hy,
    close (maximal M x) eqs ((item eqs 0).andE₁.eqTrans (item eqs 1)),
    close (maximal M x) eqs ((item eqs 0).andE₂.andE₁.eqTrans (item eqs 2))⟩

theorem actual_slot (D I W N A E J B m R k r H P G Z C U s j : PTm 1)
    (hp : prime a.p ∈ theory M x) (ha : xiIntegralInputs a.p N A B m ∈ theory M x)
    (he : couplingInputs a.p N A E m ∈ theory M x) (hk : lt k R ∈ theory M x)
    (data : a.inputCoordinates (theory M x) D I N A E J m k P G Z C U)
    (hs : lt s (seriesCount a.p N J m R H) ∈ theory M x)
    (nz : neg (linearCell a.p D I W N A J B m R k r H s ≐ scalarZero) ∈ theory M x)
    (hj : lt j (quo s (seriesStride a.p N J m R H)) ∈ theory M x) :
    let T := seriesStride a.p N J m R H
    let Y := spotTables a.p N J m R k H G Z C U
    slotClaim a.p (pw a.p a.J) D I N A J B m R k (quo s T) (rem s T) (entry Y s) j ∈ theory M x ∧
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
  exact close (maximal M x) ctx (slot_from_input a.p (pw a.p a.J) D I N A J B m R k
    (quo s T) (rem s T) G Z C U (entry Y s) b z j (item ctx 0).andE₂.andE₁
      (item ctx 0).andE₂.andE₂ (item ctx 1))

#print axioms slot_realized
#print axioms actual_slot

end FamilyNetwork

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
