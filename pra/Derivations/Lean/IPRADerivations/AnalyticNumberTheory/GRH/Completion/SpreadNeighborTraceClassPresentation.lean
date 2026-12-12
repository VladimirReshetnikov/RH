import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassUnit

/-! A presentation is checked before taking traces of larger
lattices. The unit coefficient and reference identities are on
a single copy, and the basis test concerns only coefficient
forms. Derive the simultaneous equations of the stored atlas. -/

set_option autoImplicit false
set_option maxHeartbeats 155000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborCoefficientCount

open_ipra
open LeanProofs.IPRA.Analysis

open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open SourceCoefficientReductionSignedScalar (signed signed_congr_parts subst_signed)
open SpreadNeighborSeries.Family.Regular (Structure forms targets)
open SpreadNeighborSquareShell (trace subst_trace value subst_value shell subst_shell)
open SpreadNeighborTraceFamily (Family)
open SpreadNeighborRankWeights (Program)
open SpreadMatrixTrace (same subst_same)
open SpreadNeighborObservation
open SpreadNeighborObservation.Basis (traces functional traceMatrix subst_traceMatrix traceTargets)
variable {n : ℕ} {Γ : List (Fm PTm n)}

open SpreadNeighborTraceFamily.Family (subst_width)

def reference (A : Program) (Z : Family) (T : PTm 2) (B : Structure) (j t i x : PTm n) :=
  let z := pairT t (pairT i x)
  observes (actual (family T)) (weights (pairing A B)) (inst2 Z.reference j x)
    (Z.width x) (inst1 (degree A) z) (pairT j z)

def presentation (A : Program) (Z : Family) (T : PTm 2) (B : Structure) (t i x : PTm n) :=
  let z := pairT t (pairT i x)
  charts A Z T B t i x ⋏ normalized T (inst1 (degree A) z) z ⋏
    Fm.all (lt (var 0) (inst1 (degree A) (pairT (Syn.shift t) (pairT (Syn.shift i) (Syn.shift x)))) ⟶
      reference A Z T B (var 0) (Syn.shift t) (Syn.shift i) (Syn.shift x))

def presented (A : Program) (Z : Family) (T : PTm 2) (B : Structure) (i x : PTm n) :=
  Fm.all (lt (var 0) (inst1 A.compact.counts (pairT (Syn.shift i) (Syn.shift x))) ⟶
    presentation A Z T B (var 0) (Syn.shift i) (Syn.shift x))

ipra_subst reference [subst_width,subst_inst1,subst_observes]
ipra_subst presentation [subst_charts,subst_normalized,subst_inst1,subst_reference,Syn.shift_subst,Syn.subst_shift]

theorem aligned_of_presentation (A : Program) (Z : Family) (T : PTm 2) (B : Structure)
    (hs : A.base.size = Z.size) (t i x : PTm n)
    (hm : Γ ⊢[PRAAx] le one (Z.width x))
    (h : Γ ⊢[PRAAx] presentation A Z T B t i x) :
    Γ ⊢[PRAAx] aligned A Z.generated B t (pairT i x) := by
  ipra_enter [hj] with [hm,h] using [subst_width,subst_inst1,subst_presentation,subst_row]
  have a := lt_congr (.eqRefl _) (degree_at A (Syn.shift t) _).eqSymm hj
  refine generated_row A Z T B hs _ _ _ _ hm ?_ h.andE₁
  refine model_of_unit A Z T B _ _ _ _ hm a h.andE₂.andE₁ ?_
  change _ ⊢[PRAAx] reference A Z T B (var 0) (Syn.shift t) (Syn.shift i) (Syn.shift x)
  have v := h.andE₂.andE₂
  simp only [Syn.shift] at a ⊢
  ipra_elim v at (var 0) with [a] using [subst_reference,subst_inst1]

theorem aligned_classes (A : Program) (Z : Family) (T : PTm 2) (B : Structure)
    (hs : A.base.size = Z.size) (i x : PTm n)
    (hm : Γ ⊢[PRAAx] le one (Z.width x))
    (h : Γ ⊢[PRAAx] presented A Z T B i x) :
    Γ ⊢[PRAAx] alignedClasses A Z.generated B (pairT i x) := by
  ipra_enter [ht] with [hm] using [subst_width,subst_inst1,subst_aligned]
  exact aligned_of_presentation A Z T B hs _ _ _ hm (h.allOpen.wk.impE ht)

#print axioms aligned_classes

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborCoefficientCount
