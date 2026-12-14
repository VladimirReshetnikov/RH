import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingNetworkPolynomial
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingScaledTable
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingProjection

/-! Give the exact rational value of the table for a powered network polynomial with its monomial prefactor. -/

set_option autoImplicit false
set_option maxHeartbeats 2140000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open Primes (prime)
open Fermat (subst_prime)
open MinorSubst (address subst_address volume subst_volume)
open TerminalFillingKronecker (labelRange subst_labelRange)
open ReplayLinear (transposeInput tariffsAt)
open RationalDeterminantPrimeIntegral (integral subst_integral)
open RationalArithmetic (multiply subst_multiply)
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalDeterminantPrimeIntegral (integral_multiply)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open LiftDual (subst_flipMatrix)
open GaussianRationalFiberVandermonde (subst_table)
open SiteRead (unitInput)
open TerminalFillingKronecker (totalDegree substitutedExponent)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def coordinateTable (a : FamilyNetwork n) (H b d A J L R c B l : PTm n) :=
  networkCatalogue a b d A J L R c
    (basisWeights a.p a.degree a.S H (repeatedCount a.p J L) B l)

def tableLength (a : FamilyNetwork n) (b d J L : PTm n) :=
  catalogueSize a.p a.Q b a.degree (pw (succ d) (slotCount a.Q b)) J L

def coordinateData (a : FamilyNetwork n) (H b d A J L R c B l : PTm n) :=
  let K := repeatedCount a.p J L
  rowsData a.p (networkDataAt a H b d) (coordinateTable a H b d A J L R c B l)
    (basisWeights a.p a.degree a.S H K B l) (pw a.degree K)

def networkDegree (a : FamilyNetwork n) (b A J L R : PTm n) :=
  combinedDegree a.p a.edges A J L R (slotCount a.Q b)

theorem polynomial_indices (a : FamilyNetwork n) (H b d A J L R B : PTm n)
    (hp : Γ ⊢[PRAAx] prime a.p) (hF : Γ ⊢[PRAAx] le one a.degree)
    (hW : Γ ⊢[PRAAx] le one (a.Q*b*pw (succ d) (slotCount a.Q b)))
    (ha : Γ ⊢[PRAAx] labelRange A L a.r) :
    Γ ⊢[PRAAx] matchesIndices a.p a.Q b a.degree (pw (succ d) (slotCount a.Q b))
      A J L R (slotCount a.Q b) d (networkPolynomial a H b d A J L R B) := by
  have cnt := polynomial_count (Γ := Γ) a H b d A J L R B
  unfold matchesIndices commonIndex
  ipra_enter [ht,hw] with [hp,hF,hW,ha,cnt] using [subst_prime,subst_labelRange,subst_repeatedCount,subst_slotCount,subst_count,
      networkPolynomial,subst_attach,networkBlocks,subst_blocks,networkSeries,
      subst_selectedSeries,substitutedExponent,subst_pairT,
      FamilyNetwork.degree,FamilyNetwork.spacing,subst_tupleWidth,
      MinorBudget.rows,subst_table,MinorBudget.net,subst_networkData,tariffsAt,
      GradeBudget.tariffs,GradeBudget.subst_neighbors,GradeBudget.opposite,GradeBudget.subst_envelope,
      transposeInput,subst_flipMatrix,ReplayLinear.network,ReplayLinear.subst_coefficients,unitInput,
      subst_unitTable,subst_volume,ReplaySource.replayTables,ReplaySource.subst_tables,
      ReplaySource.subst_powers,FamilyNetwork.directions,subst_radixNetwork,subst_tupleRadices,
      pw,subst_valueData,subst_entry]
  exact polynomial_index (ReplayLinear.extend (ReplayLinear.extend a)) _ _ _ _ _ _ _ _ _ _
    hp hF hW ha (lt_congr (.eqRefl _) cnt ht) hw

theorem network_table (a : FamilyNetwork n) (H b D d A J L R c B l j : PTm n)
    (hp : Γ ⊢[PRAAx] prime a.p) (hF : Γ ⊢[PRAAx] le one a.degree)
    (hW : Γ ⊢[PRAAx] le one (a.Q*b*pw (succ d) (slotCount a.Q b)))
    (ha : Γ ⊢[PRAAx] labelRange A L a.r) :
    let V := coordinateTable a H b d A J L R c B l
    let P := networkPolynomial a H b d A J L R B
    let X := coordinateData a H b d A J L R c B l
    Γ ⊢[PRAAx] wordSum a H b D d j V (tableLength a b d J L) ≐
      onTarget d (networkDegree a b A J L R) j j (multiply (unitScale a.p D d L c)
        (natCode (maskedTotal rowValue P X j))) :=
  scaled_table a.p a.Q b a.degree (pw (succ d) (slotCount a.Q b)) A J L R c
    (basisWeights a.p a.degree a.S H (repeatedCount a.p J L) B l)
    D d (slotCount a.Q b) j a.edges (networkDataAt a H b d) (networkPolynomial a H b d A J L R B)
    hp (polynomial_count a H b d A J L R B) (polynomial_indices a H b d A J L R B hp hF hW ha)

#print axioms polynomial_indices
#print axioms network_table

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
