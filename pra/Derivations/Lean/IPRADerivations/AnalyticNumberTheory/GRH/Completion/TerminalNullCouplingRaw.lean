import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingNumerator
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingNetworkWeight

/-! Each row of the catalogue contains precisely the coordinate products of the selected vectors, before filtering by output label. -/

set_option autoImplicit false
set_option maxHeartbeats 1680000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Foundations.SequenceProducts
open LeanProofs.IPRA.Foundations.PowerBlocks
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

variable {n : ℕ} {Γ : List (Fm PTm n)}

def networkCatalogue (a : FamilyNetwork n) (b d A J L R c Y : PTm n) :=
  catalogue a.p a.Q b a.degree (pw (succ d) (slotCount a.Q b)) A J L R c Y

theorem raw_record (p X J T L R c : PTm n) :
    Γ ⊢[PRAAx] rawProduct p X (wordRecord J T L R c) ≐
      entryProduct (blockMap blockProduct p J (mapBlocks atomValue p J T L X) L) L := by
  dsimp only [rawProduct]
  ipra_rw [recJ_wordRecord,recLen_wordRecord,recT_wordRecord]
    using [subst_entryProduct,subst_blockMap,subst_mapBlocks]

theorem raw_network_cell (a : FamilyNetwork n) (H b d A J L R c Y t w : PTm n)
    (ha : Γ ⊢[PRAAx] labelRange A L a.r)
    (ht : Γ ⊢[PRAAx] lt t (pw (a.Q*b*pw (succ d) (slotCount a.Q b)) (repeatedCount a.p J L)))
    (hw : Γ ⊢[PRAAx] lt w (pw a.degree (repeatedCount a.p J L))) :
    let V := networkCatalogue a b d A J L R c Y
    let T := networkVectors a H b d A J L t
    let K := repeatedCount a.p J L
    Γ ⊢[PRAAx] inst2 rawCell w (rawData a.p (networkDataAt a H b d) V Y t (pw a.degree K)) ≐
      inst2 projectionCell w (pairT (pairT a.degree T) (pairT K Y)) := by
  intro V T K
  refine (raw_at _ _ _ _ _ _ _).eqTrans ?_
  have z := catalogue_pair a.p a.Q b a.degree (pw (succ d) (slotCount a.Q b)) A J L R c Y t w ht hw
  have cell : Γ ⊢[PRAAx] inst2 projectionCell w (pairT (pairT a.degree T) (pairT K Y)) ≐
      wordWeight a.degree T K w * entry Y w := by
    ipra_eval [projectionCell,subst_wordWeight,subst_entry]
  refine Prf.eqTrans ?_ cell.eqSymm
  refine congrMul ?_ (.eqRefl _)
  refine Prf.eqTrans ?_ (network_weight a H b d A J L t w ha ht hw).eqSymm
  unfold V K networkCatalogue
  ipra_rw [z] using [subst_rawProduct]
  exact raw_record _ _ _ _ _ _ _

#print axioms raw_record
#print axioms raw_network_cell

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
