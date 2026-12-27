import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.VoronoiProductParameter
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.CyclicCompletionAndClassImageCompletion

/-! # Projecting a pair reader to a cyclic character

The source reader and the character use the same parameter y. Pair it
with R so that the target operation can read its modulus without losing
the parameters of the order. Only labels occurring in the relation
must satisfy the character equation. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.AnalyticNumberTheory.DescendingPrimeFactors.CyclicCharacter

open_ipra
open LeanProofs.IPRA.Analysis.RationalBoundedInputs (PairLabels reader readerOp readerOp_at)
open LeanProofs.IPRA.Foundations.GeneratedModels (of_derivation theory)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.SumLabelFold (preservesAdd preservesAt map_add)
open Voronoi (placeData placeReader placeReader_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def projected (f χ : PTm 2) : PTm 2 :=
  inst2 χ (inst2 f (var 0) (fstT (var 1))) (fstT (var 1))

def completion : PTm 3 := inst3 cyclicCompletionOp (var 0) (var 1) (sndT (var 2))

def residues : PTm 2 := Voronoi.withPayload cyclicLabelMap

theorem projected_at (f χ : PTm 2) (a y R : PTm n) :
    Γ ⊢[PRAAx] inst2 (projected f χ) a (pairT y R) ≐ inst2 χ (inst2 f a y) y := by
  ipra_eval! [projected,subst_inst2]

theorem completion_at (i j y R : PTm n) :
    Γ ⊢[PRAAx] inst3 completion i j (pairT y R) ≐ inst3 cyclicCompletionOp i j R := by
  refine Prf.eqTrans ?_ (cyclicCompletionOp_at i j R).eqSymm
  ipra_eval! [completion,subst_inst3]

theorem residues_at (i o y R : PTm n) :
    Γ ⊢[PRAAx] inst2 residues i (pairT o (pairT y R)) ≐ inst2 cyclicLabelMap i (pairT zero R) :=
  ipra_chain [Voronoi.withPayload_at cyclicLabelMap i o (pairT y R),
    cyclicLabelMap_at i y R,← cyclicLabelMap_at i zero R]

theorem place_at (f χ : PTm 2) (q h T m E C y R i : PTm n) :
    Γ ⊢[PRAAx] inst2 (placeReader (projected f χ)) i (placeData q h T m E C (pairT y R)) ≐
      inst2 χ (inst2 (placeReader f) i (placeData q h T m E C y)) y := by
  refine (placeReader_at (projected f χ) q h T m E C (pairT y R) i).eqTrans ?_
  refine Prf.eqTrans ?_ (congrInst2 χ (placeReader_at f q h T m E C y i).eqSymm (.eqRefl y))
  unfold reader Analysis.RationalBoundedInputs.projectorLabel
  exact projected_at f χ _ y R

theorem readerOp_at_pair (i j o y R : PTm n) :
    Γ ⊢[PRAAx] inst3 (readerOp completion) i j (pairT o (pairT y R)) ≐
      inst3 (readerOp cyclicCompletionOp) i j (pairT o R) :=
  ipra_chain [readerOp_at completion i j o (pairT y R),completion_at _ _ y R,
    congrInst3 cyclicCompletionOp (completion_at o i y R) (completion_at o j y R) (.eqRefl R),
    ← readerOp_at cyclicCompletionOp i j o R]

private theorem map_step (i j y : PTm n) {R : PTm n} (hr : Γ ⊢[PRAAx] le one R) :
    let w := pairT zero (pairT y R)
    Γ ⊢[PRAAx] inst2 residues (i+j) w ≐
      inst3 (readerOp completion) (inst2 residues i w) (inst2 residues j w) w := by
  intro w
  exact ipra_chain [residues_at (i+j) zero y R,
    map_add cyclicLabelMap (readerOp cyclicCompletionOp) (pairT zero R) i j
      (cyclicLabelMap_preservesAdd hr),
    congrInst3 (readerOp cyclicCompletionOp) (residues_at i zero y R).eqSymm
      (residues_at j zero y R).eqSymm (.eqRefl _),
    ← readerOp_at_pair _ _ zero y R]

theorem preserves (y : PTm n) {R : PTm n} (hr : Γ ⊢[PRAAx] le one R) :
    Γ ⊢[PRAAx] preservesAdd residues (readerOp completion) (pairT zero (pairT y R)) := by
  unfold preservesAdd preservesAt
  ipra_enter [] with [hr] using [subst_pairT,subst_inst2,subst_inst3]
  exact map_step _ _ _ hr

variable {D : PRAModel} {x : D.V} {E e m C y R : PTm 1}
  {f χ : PTm 2} {g : PTm 3} {L : PTm 1 → PTm 1 → PTm 1 → Prop}

/-- A cyclic character takes the inverse of a product to the negative
sum of the two residues. No surjectivity hypothesis is needed. -/
def compatible (D : PRAModel) (x : D.V) (L : PTm 1 → PTm 1 → PTm 1 → Prop)
    (g : PTm 3) (χ : PTm 2) (y R : PTm 1) : Prop :=
  ∀ {r s X Y i j}, L r X i → L s Y j →
    (inst2 χ (inst3 g i j y) y ≐ inst3 cyclicCompletionOp (inst2 χ i y) (inst2 χ j y) R)
      ∈ theory D x

def relation (D : PRAModel) (x : D.V) (L : PTm 1 → PTm 1 → PTm 1 → Prop)
    (χ : PTm 2) (y r X i : PTm 1) : Prop :=
  ∃ a, L r X a ∧ (i ≐ inst2 χ a y) ∈ theory D x

theorem pairLabels (labels : PairLabels D x E e m C f g y L)
    (hom : compatible D x L g χ y R) :
    PairLabels D x E e m C (projected f χ) completion (pairT y R) (relation D x L χ y) := by
  constructor
  · intro a ha
    exact ⟨_,labels.read a ha,of_derivation .nil (projected_at f χ a y R)⟩
  · intro r s X Y i Z eq ix gx iy gy iz shift
    constructor
    · rintro ⟨a,ha,ea⟩
      exact ⟨a,(labels.transport eq ix gx iy gy iz shift).mp ha,ea⟩
    · rintro ⟨a,ha,ea⟩
      exact ⟨a,(labels.transport eq ix gx iy gy iz shift).mpr ha,ea⟩
  · rintro r s X Y i j t β h Z k W u ⟨a,ha,ea⟩ ⟨b,hb,eb⟩ ⟨c,hc,ec⟩ rs mul rel
    have law := labels.principal ha hb hc rs mul rel
    ipra_derive [ea,eb,ec,law,add := hom ha hb]
    exact ipra_chain [ec,congrInst2 χ law (.eqRefl y),add,
      ← congrInst3 cyclicCompletionOp ea eb (.eqRefl R),← completion_at i j y R]

#print axioms projected_at
#print axioms completion_at
#print axioms residues_at
#print axioms place_at
#print axioms readerOp_at_pair
#print axioms preserves
#print axioms pairLabels

end LeanProofs.IPRA.AnalyticNumberTheory.DescendingPrimeFactors.CyclicCharacter
