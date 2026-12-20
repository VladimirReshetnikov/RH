import IPRADerivations.Foundations.GeneratedModels.Derivations
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftDualBudgetGradedSelectors
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayStripPowers
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullWideJetPrices
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.ClearedAgreement

/-! Test a powered expansion at the same clearing order used for the transposed jet. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftDual

open_ipra
open LeanProofs.IPRA.Analysis

export RationalPrimeDivisibility (integral_of_cleared_agreement)

open Primes (prime)
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (Generated theory of_derivation)
open LeanProofs.IPRA.Foundations.MaximalContexts (item)
open TerminalJetExponential (scales)
open RationalDeterminantPrimeIntegral (integral)
open ReplayLinear (commonOrder)
open GaussianRationalSyntheticBounds (natCode)
open RationalArithmetic (multiply)
open ReplayLinear (edgePowers edge_powers_integral common_scale_order)
open Products (fact)

variable {Γ : List (Fm PTm 1)}

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

def clearing (d U J : PTm 1) (G : PTm 2) :=
  VectorJet.common (jetFunctional d U G) J (var 0) * fact d

/-- Compare at exactly the valuation of the common denominator times the degree factorial. -/
def matchesPowers (Ω : Set (Fm PTm 1)) (P b d U J D I z : PTm 1) (G : PTm 2) : Prop :=
  let c := clearing d U J G
  let K := commonOrder a.p d J (jetFunctional d U G)
  ∃ V T : PTm 1, edgePowers a Ω P b I V T ∧
    agreesAt a.p K (multiply (natCode c) z)
      (multiply (natCode c) (powerSum a.p (pw a.p a.J) D V T)) ∈ Ω

theorem matches_integral (g : Generated M x) (P b d U J D I C z : PTm 1) (G : PTm 2)
    (hp : prime a.p ∈ theory M x) (hI : le I D ∈ theory M x) (hs : scales a.p D I C ∈ theory M x)
    (hb : le b a.N ∈ theory M x) (perm : a.permutation ∈ theory M x) (lim : a.limited ∈ theory M x)
    (hz : RationalNormalForm.wellFormed z ∈ theory M x)
    (h : matchesPowers a (theory M x) P b d U J D I z G) :
    integral a.p z ∈ theory M x := by
  obtain ⟨V,T,rows,eq⟩ := h
  let F := jetFunctional d U G
  have paid := edge_powers_integral a g P b D I C V T hp hI hs hb perm lim rows
  have ctx := ipra_uses [hp, hz, paid, eq]
  let pos {Δ : List (Fm PTm 1)} : Δ ⊢[PRAAx] le one (clearing d U J G) := Common.one_le_mul _ _ (VectorJet.common_positive (Γ := Δ) F J (var 0))
    (LeanProofs.IPRA.Probability.SortingBound.fact_pos d)
  apply of_derivation ctx
  refine integral_of_cleared_agreement a.p (clearing d U J G) z (powerSum a.p (pw a.p a.J) D V T)
    (item ctx 0) pos (item ctx 1) (item ctx 2) ?_
  exact SpreadCodedPAdicIntegrality.sDivisible_congr_exp _ _
    (common_scale_order a.p d J F (item ctx 0)).eqSymm (item ctx 3)

#print axioms matches_integral

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftDual
