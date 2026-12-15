import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullGridProductScalar
import IPRADerivations.Analysis.Exponential.FiniteSeries.Graded.Constants
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPowerBlockCoefficient

/-! A direct integral estimate on a canonical rational suffices for every replay precision. -/

set_option autoImplicit false
set_option maxHeartbeats 180000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalModelNumerals (Generated)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open RationalDeterminantPrimeIntegral (integral subst_integral)
open RationalNormalForm (wellFormed)
open LeanProofs.IPRA.Analysis.GradedExponential (singleton_at singleton_sum)
open private integral_congr from IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalDeterminantPrimeIntegral

variable {Γ : List (Fm PTm 1)}

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

theorem constant_rows (D I P V T z : PTm 1)
    (hi : integral a.p z ∈ theory M x)
    (read : ∀ i : PTm 1, lt i T ∈ theory M x →
      (entry V i ≐ packPower zero zero zero zero zero z) ∈ theory M x) :
    a.powerRows D I (theory M x) P V T := by
  intro i h
  have ctx := prepend (read i h) (prepend hi (by simp [Uses] : Uses (theory M x) []))
  refine ⟨?_,?_⟩
  · exact close (maximal M x) ctx (integral_congr a.p
      ((congrSnd (congrSnd (congrSnd (item ctx 0)))).eqTrans
        (pack_scalar zero zero zero zero zero z)) (item ctx 1))
  · intro j hj
    have use := prepend hj ctx
    have len := (congrSnd (congrFst (item use 1))).eqTrans (pack_length zero zero zero zero zero z)
    exact False.elim ((maximal M x).1 use (lt_zero_absurd _ (lt_congr (.eqRefl _) len (item use 0))))

theorem integral_powered (D I P z : PTm 1)
    (hz : wellFormed z ∈ theory M x) (hi : integral a.p z ∈ theory M x) :
    a.poweredCoefficient D I (theory M x) P z := by
  refine ⟨GradedExponential.singleton z,one,a.constant_rows D I P _ _ z hi ?_,?_⟩
  · intro i h
    have ctx := prepend h (by simp [Uses] : Uses (theory M x) [])
    exact close (maximal M x) ctx (singleton_at z i (item ctx 0))
  · have ctx := prepend hz (by simp [Uses] : Uses (theory M x) [])
    exact close (maximal M x) ctx
      (singleton_sum a.p (pw a.p a.J) D z (item ctx 0)).eqSymm

#print axioms constant_rows
#print axioms integral_powered

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork
