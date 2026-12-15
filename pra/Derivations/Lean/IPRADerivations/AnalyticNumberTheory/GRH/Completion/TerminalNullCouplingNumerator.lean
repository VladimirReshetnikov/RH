import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingCatalogueSum

/-! Read the unscaled product and the natural basis multiplier directly from the generated table before the rational prefactor and filtering. -/

set_option autoImplicit false
set_option maxHeartbeats 1270000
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

variable {n : ℕ} {Γ : List (Fm PTm n)}

def rawProduct (p X z : PTm n) :=
  let J := recJ z
  let L := recLen z
  entryProduct (blockMap blockProduct p J (mapBlocks atomValue p J (recT z) L X) L) L
ipra_subst rawProduct [subst_entryProduct,subst_blockMap,subst_mapBlocks,subst_recJ,subst_recLen,subst_recT]

def rawCell : PTm 2 :=
  let x := fstT (fstT (var 1))
  let y := sndT (fstT (var 1))
  let i := sndT (var 1) + var 0
  rawProduct (fstT x) (sndT x) (entry (fstT y) i) * entry (sndT y) (var 0)

def rawData (p X V Y t f : PTm n) := pairT (pairT (pairT p X) (pairT V Y)) (t*f)
ipra_subst rawData

def rawSum (p X V Y t f : PTm n) := ap2 (sumF rawCell) f (rawData p X V Y t f)
ipra_subst rawSum [subst_rawData]

theorem raw_at (p X V Y t f w : PTm n) :
    Γ ⊢[PRAAx] inst2 rawCell w (rawData p X V Y t f) ≐
      rawProduct p X (entry V (t*f+w)) * entry Y w := by
  ipra_eval [rawCell,rawData,subst_rawProduct,subst_entry]

theorem catalogue_pair (p Q b F W A J L R c Y t w : PTm n)
    (ht : Γ ⊢[PRAAx] lt t (pw (Q*b*W) (repeatedCount p J L)))
    (hw : Γ ⊢[PRAAx] lt w (pw F (repeatedCount p J L))) :
    let f := pw F (repeatedCount p J L)
    Γ ⊢[PRAAx] entry (catalogue p Q b F W A J L R c Y) (t*f+w) ≐
      wordRecord J (enumerated p Q b F W A J L t w) L R (multiply c (natCode (entry Y w))) := by
  dsimp only
  refine (catalogue_at p Q b F W A J L R c Y _ (Order.mul_add_lt_mul ht hw)).eqTrans ?_
  have a := div_mod_unique_at (Common.pos_of_one_le (le_trans (Common.one_le_succ _) hw))
    (congrAdd (mul_comm t (pw F (repeatedCount p J L))) (.eqRefl w)) hw
  dsimp only [catalogueRecord]
  ipra_rw [a.andE₁,a.andE₂] using
    [subst_wordRecord,subst_enumerated,subst_multiply,subst_natCode,subst_entry]

#print axioms raw_at
#print axioms catalogue_pair

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
