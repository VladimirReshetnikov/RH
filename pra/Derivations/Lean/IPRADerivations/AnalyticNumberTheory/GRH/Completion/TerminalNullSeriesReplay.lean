import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesCoordinates

/-! Every replay request points to a site supplied for a live slot of
the original series, with its grade and coordinate unchanged. -/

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

theorem series_rows (D I W N A J B m R k r H P Y : PTm 1)
    (hp : prime a.p ∈ theory M x) (hD : le one D ∈ theory M x)
    (ha : xiIntegralInputs a.p N A B m ∈ theory M x)
    (hw : coefficients a.p W (succ N) ∈ theory M x) (hk : lt k R ∈ theory M x)
    (data : a.seriesCoordinates (theory M x) D I W N A J B m R k r H P Y) :
    let L := seriesRecords a.p (pw a.p a.J) D I W N A J B m R k r H Y
    a.powerRows D I (theory M x) P L (seriesCount a.p N J m R H) := by
  intro L s hs
  refine ⟨(a.series_result _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hD ha hw hk data hs).1,?_⟩
  intro j hj
  have nil : Uses (theory M x) [] := by simp [Uses]
  have use := prepend hs (prepend hj nil)
  have h := close (maximal M x) use (series_record_slot a.p (pw a.p a.J) D I W N A J B m R k r H Y s j
    (item use 0) (item use 1))
  obtain ⟨l,e,u,C,b,t,y,hl,he,hu,deg,hb,hy,grade,coord⟩ := (data s hs h.1).2 j h.2.1
  have read : slotReads a.p (entry L s) (entry Y s) j ∈ theory M x := h.2.2
  have eqs := prepend read (prepend grade (prepend coord nil))
  exact ⟨l,e,u,C,b,t,y,hl,he,hu,deg,hb,hy,
    close (maximal M x) eqs ((item eqs 0).andE₁.eqTrans (item eqs 1)),
    close (maximal M x) eqs ((item eqs 0).andE₂.eqTrans (item eqs 2))⟩

#print axioms series_rows

end FamilyNetwork

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
