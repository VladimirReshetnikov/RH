import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexMirrorCertified
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexUnitPartners
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleGramFloor

/-! # Build the conjugate table for the unit sample

Use one observation of the conjugate of the field generator.
The expanded dictionary and the shared rational suffix then give
the comparison on all columns. A lower bound on one Gram determinant
suffices for independence and the inverse height estimate. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 25000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length append stores_right)
open GaussianRationalMonicReduction (singleton)
open RationalConstantMatrix (segment)
open TerminalGeneratorFilling (filling)
open TerminalGramProducer (Rates)
open TerminalTraceGram (Data)

variable {Γ : List (Fm PTm 1)} (a : Data 1) (L C r Y : PTm 1)

def pairedList := Pairing.expanded a.generator C L a.degree

def pairedTrace :=
  let P := pairedList a L C
  mirrorTrace a r (unitDictionary a P r (Pairing.dictionary L)) (unitBasisSize a P r)

def pairedBasis :=
  let P := pairedList a L C
  (unitData (pairedTrace a L C r) P).withBasis r
    (length (append P (singleton (unitEntry a))))

def pairedCut := unitBasisList a (pairedList a L C) r Y

variable (b : Margins) (U i : PTm 1)

def unitLoss := a.coordinates * (b.filling * one)
def unitHeight := advanceHeight a (pairedCut a L C r Y) b.filling U

def partnerCost :=
  let M := pairedCut a L C r Y
  let R := precisionFor a M b.filling (unitLoss a b) (unitHeight a L C r Y b U)
  Pairing.fullCost a.generator C L a.degree
    (pairedPrecision (limit a.generator a.degree M) a.group a.support R)

def unitMesh (z : Rates) :=
  let M := pairedCut a L C r Y
  grid (pairedBasis a L C r) M r z b +
    advanceGrid a M b.filling (unitLoss a b) (unitHeight a L C r Y b U) +
    partnerCost a L C r Y b U

theorem unit_comparison (u v : PTm 1)
    (hi : Γ ⊢[PRAAx] lt i a.degree) (hr : Γ ⊢[PRAAx] le r a.columns)
    (hx : Γ ⊢[PRAAx] le one a.support) (hb : Γ ⊢[PRAAx] le one a.rows)
    (hn : Γ ⊢[PRAAx] le one a.coordinates)
    (rank : Γ ⊢[PRAAx] TerminalEulerRank.test a.generator a.degree)
    (hf : Γ ⊢[PRAAx] filling a.filling a.rows a.coordinates b.filling)
    (conj : Γ ⊢[PRAAx] Pairing.witness a.generator C a.degree i v)
    (hu : Γ ⊢[PRAAx] le (partnerCost a L C r Y b U) u) :
    let M := pairedCut a L C r Y
    let R := precisionFor a M b.filling (unitLoss a b) (unitHeight a L C r Y b U)
    Γ ⊢[PRAAx] discrepancy (compile (pairedBasis a L C r) M r u) r i (unitLoss a b) R := by
  intro M R
  let P := pairedList a L C
  let D := unitDictionary a P r (Pairing.dictionary L)
  let T := pairedPrecision (limit a.generator a.degree M) a.group a.support R
  have hR : Γ ⊢[PRAAx] le one R := le_trans (Common.one_le_succ _) (le_add_right _ _)
  have hT : Γ ⊢[PRAAx] le one T := paired_positive _ _ _ _ hR
  have matched := Pairing.observed_prefix (F := a.generator) (C := C) (L := L) (A := P)
    (m := a.degree) (u := u) (i := i) hi rank hT hu conj (.eqRefl _)
  have p := unit_partners a P r Y u i (Pairing.dictionary L) T hi matched hT
  let B := append P (singleton (unitEntry a))
  exact mirror_discrepancy (unitData a P) M r (length B) u i D (unitBasisSize a P r)
    Y b.filling R (unit_basis_size a P r Y) hi hr hx hb hn rank
    (stores_right B (segment Y a.support r (pred a.degree))) hf p hR

theorem unit_frame (z : Rates) (v u : PTm 1)
    (hi : Γ ⊢[PRAAx] lt i a.degree) (pos : Γ ⊢[PRAAx] le one r)
    (hr : Γ ⊢[PRAAx] le r a.columns) (hx : Γ ⊢[PRAAx] le one a.support)
    (hb : Γ ⊢[PRAAx] le one a.rows) (hn : Γ ⊢[PRAAx] le one a.coordinates)
    (field : Γ ⊢[PRAAx] fieldInput a L r)
    (hf : Γ ⊢[PRAAx] filling a.filling a.rows a.coordinates b.filling)
    (conj : Γ ⊢[PRAAx] Pairing.witness a.generator C a.degree i v) :
    let M := pairedCut a L C r Y
    let f := pairedBasis a L C r
    (Γ ⊢[PRAAx] le (unitMesh a L C r Y b U z) u) →
    (Γ ⊢[PRAAx] gramFloor f M r u i U) →
    (Γ ⊢[PRAAx] frameChecks f M r b (unitLoss a b) (unitHeight a L C r Y b U) u i) := by
  intro M f late floor
  have ha := source_of_field a L r field
  have hu : Γ ⊢[PRAAx] le (advanceGrid a M b.filling (unitLoss a b)
      (unitHeight a L C r Y b U)) u := le_trans (le_add_left _ _) (le_trans (le_add_right _ _) late)
  have h := frame_of_gram f M r b.filling (unitLoss a b) (unitHeight a L C r Y b U)
    u i U ha (le_trans pos hr) hx hr hf hi hu (le_refl _) floor
  have cmp := unit_comparison a L C r Y b U i u v hi hr hx hb hn ha.andE₂.andE₂ hf conj
    (le_trans (le_add_left _ _) late)
  exact .andI hi (.andI hu (.andI h.andE₁ (.andI h.andE₂ cmp)))

#print axioms unit_comparison
#print axioms unit_frame

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
