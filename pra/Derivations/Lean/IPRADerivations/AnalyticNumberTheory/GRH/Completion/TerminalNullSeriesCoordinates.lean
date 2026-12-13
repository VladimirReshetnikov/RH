import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesRows

/-! Only live slots require replay data. The factors are attached to
the concrete selected coefficients, with no supplied power term or
equality of sums. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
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

def seriesCoordinates (Ω : Set (Fm PTm 1)) (D I W N A J B m R k r H P Y : PTm 1) : Prop :=
  ∀ s : PTm 1, lt s (seriesCount a.p N J m R H) ∈ Ω →
    neg (linearCell a.p D I W N A J B m R k r H s ≐ scalarZero) ∈ Ω →
    linearFactors a.p (pw a.p a.J) D I N A J B m R k H Y s ∈ Ω ∧
      ∀ j : PTm 1, lt j (quo s (seriesStride a.p N J m R H)) ∈ Ω →
        outerFactorRealized Ω a.p a.degree a.S (succ P) a.m a.J a.N a.directions a.marks a.counts
          a.forward a.inverse a.edges a.r a.Q D I
          (entry (fstT (fstT (entry Y s))) j) (entry (sndT (fstT (entry Y s))) j)

theorem series_result (D I W N A J B m R k r H P Y s : PTm 1)
    (hp : prime a.p ∈ theory M x) (hD : le one D ∈ theory M x)
    (ha : xiIntegralInputs a.p N A B m ∈ theory M x)
    (hw : coefficients a.p W (succ N) ∈ theory M x) (hk : lt k R ∈ theory M x)
    (data : a.seriesCoordinates (theory M x) D I W N A J B m R k r H P Y)
    (hs : lt s (seriesCount a.p N J m R H) ∈ theory M x) :
    let V := pw a.p a.J
    let L := seriesRecords a.p V D I W N A J B m R k r H Y
    cellResult a.p V D (linearCell a.p D I W N A J B m R k r H s) (entry L s) ∈ theory M x := by
  intro V L
  have hf : (neg (linearCell a.p D I W N A J B m R k r H s ≐ scalarZero) ⟶
      linearFactors a.p V D I N A J B m R k H Y s) ∈ theory M x :=
    fun nz => (data s hs nz).1
  have nil : Uses (theory M x) [] := by simp [Uses]
  have use := prepend hp (prepend hD (prepend ha (prepend hw (prepend hk (prepend hs (prepend hf nil))))))
  exact close (maximal M x) use
    (series_record_result a.p V D I W N A J B m R k r H Y s (item use 0)
      (pw_one_le (le_trans Common.one_le_two (item use 0).andE₁) a.J)
      (item use 1) (item use 2) (item use 3) (item use 4) (item use 5) (item use 6))

#print axioms series_result

end FamilyNetwork

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
