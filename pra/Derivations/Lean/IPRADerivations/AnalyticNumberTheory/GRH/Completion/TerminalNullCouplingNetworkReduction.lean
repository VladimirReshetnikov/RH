import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingNetworkTable

/-! Reduce the selected numerator sum to the actual coefficient of the network polynomial at full lift precision. -/

set_option autoImplicit false
set_option maxHeartbeats 2060000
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

theorem polynomial_projection (a : FamilyNetwork n) (H b d A J L R c B l t : PTm n)
    (hp : Γ ⊢[PRAAx] prime a.p) (hl : Γ ⊢[PRAAx] lt l a.degree)
    (hW : Γ ⊢[PRAAx] le one (a.Q*b*pw (succ d) (slotCount a.Q b)))
    (ha : Γ ⊢[PRAAx] labelRange A L a.r)
    (ht : Γ ⊢[PRAAx] lt t (count (networkPolynomial a H b d A J L R B))) :
    Γ ⊢[PRAAx] rem (inst2 rowValue t (coordinateData a H b d A J L R c B l)) (pw a.p (succ H)) ≐
      entry (vector (networkPolynomial a H b d A J L R B) t) l := by
  have pos := lt_congr (.eqRefl _) (polynomial_count a H b d A J L R B) ht
  refine Prf.eqTrans ?_ (entry_congr (polynomial_vector a H b d A J L R B t hp
    (le_trans (Common.one_le_succ _) hl) hW pos).eqSymm (.eqRefl _))
  dsimp only [coordinateData]
  refine (congrAp2 remF (row_value_at _ _ _ _ _ _) (.eqRefl _)).eqTrans ?_
  exact raw_network_projection a H b d A J L R c B l t hp hl ha pos

theorem network_reduction (a : FamilyNetwork n) (H b d A J L R c B l j : PTm n)
    (hp : Γ ⊢[PRAAx] prime a.p) (hl : Γ ⊢[PRAAx] lt l a.degree)
    (hW : Γ ⊢[PRAAx] le one (a.Q*b*pw (succ d) (slotCount a.Q b)))
    (ha : Γ ⊢[PRAAx] labelRange A L a.r) :
    let P := networkPolynomial a H b d A J L R B
    let X := coordinateData a H b d A J L R c B l
    Γ ⊢[PRAAx] rem (maskedTotal rowValue P X j) (pw a.p (succ H)) ≐
      entry (coeff (pw a.p (succ H)) a.degree P j) l := by
  dsimp only
  have hq := pw_one_le (le_trans Common.one_le_two hp.andE₁) (succ H)
  refine masked_coefficient rowValue _ _ _ _ _ _ hq hl ?_
  ipra_enter [ht] with [hp,hl,hW,ha] using [subst_prime,subst_labelRange,subst_repeatedCount,subst_slotCount,subst_count,
      networkPolynomial,subst_attach,networkBlocks,subst_blocks,networkSeries,
      subst_selectedSeries,substitutedExponent,subst_pairT,
      FamilyNetwork.degree,FamilyNetwork.spacing,subst_tupleWidth,
      MinorBudget.rows,subst_table,MinorBudget.net,subst_networkData,tariffsAt,
      GradeBudget.tariffs,GradeBudget.subst_neighbors,GradeBudget.opposite,GradeBudget.subst_envelope,
      transposeInput,subst_flipMatrix,ReplayLinear.network,ReplayLinear.subst_coefficients,unitInput,
      subst_unitTable,subst_volume,ReplaySource.replayTables,ReplaySource.subst_tables,
      ReplaySource.subst_powers,FamilyNetwork.directions,subst_radixNetwork,subst_tupleRadices,
      pw,subst_valueData,subst_entry,coordinateData,coordinateTable,networkCatalogue,subst_catalogue,
      subst_basisWeights,subst_rowsData,networkDataAt]
  ipra_scope t sh Δ shifting [H,b,d,A,J,L,R,c,B,l]
  exact polynomial_projection (ReplayLinear.extend a) H' b' d' A' J' L' R' c' B' l' t hp hl hW ha ht

#print axioms polynomial_projection
#print axioms network_reduction

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
