import IPRADerivations.Analysis.FiniteOperations.FiniteDifferences.BoundedIndicatorVariation
import IPRADerivations.Analysis.FiniteOperations.FiniteSums.CoordinateBlocks
import IPRADerivations.Analysis.FiniteOperations.FiniteSums.CoordinateSizes
import IPRADerivations.Foundations.GeneratedModels.SumEquality

/-! # Comparing two box counts along one coordinate

Fix all digits except digit i of a word in base L. Along each
resulting line, suppose the two tests sample the same indicator
with different offsets. Only its variation bound must be uniform. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.CoordinateLines

open_ipra
open LeanProofs.IPRA.Foundations
open GeneratedModels (theory of_derivation sum_eq_model)
open ModelCompleteness (PRAModel)
open NaturalDistance

open RowVariation

variable {M : PRAModel} {x : M.V} {F G : PTm 2} {L D h l y z K i d : PTm 1}

def samples (M : PRAModel) (x : M.V) (F P : PTm 2) (L D h l y q r : PTm 1) : Prop :=
  ∀ j, lt j L ∈ theory M x →
    (inst2 F ((h*L+j)*D+l) y ≐ inst2 P (q*j+r) (var 0)) ∈ theory M x

theorem samples.count {P : PTm 2} {q r : PTm 1} (e : samples M x F P L D h l y q r) :
    (lineSum F L D h l y ≐ sampledSum P q r L) ∈ theory M x := by
  refine sum_eq_model _ _ _ _ _ ?_
  intro j hj
  rw [inst2_sample,progression_at]
  exact ipra_fact [eq := e j hj] => (line_at _ _ _ _ _ _).eqTrans eq

def comparable (M : PRAModel) (x : M.V) (F G : PTm 2) (L D h l y z K : PTm 1) : Prop :=
  ∃ P q r s, le r q ∈ theory M x ∧ le s q ∈ theory M x ∧
    boundedIndicator M x P (q*L) K ∧ samples M x F P L D h l y q r ∧ samples M x G P L D h l z q s

theorem comparable.distance (c : comparable M x F G L D h l y z K) :
    le (absd (lineSum F L D h l y) (lineSum G L D h l z)) K ∈ theory M x := by
  obtain ⟨P,q,r,s,hr,hs,hP,left,right⟩ := c
  have gap := hP.progressions hr hs (of_derivation .nil (le_refl _))
  ipra_derive [gap,a := left.count,b := right.count]
  exact le_congr (absd_congr a.eqSymm b.eqSymm) (.eqRefl _) gap

theorem axis_distance (hi : lt i d ∈ theory M x)
    (lines : ∀ h, lt h (pw L (monus d (succ i))) ∈ theory M x →
      ∀ l, lt l (pw L i) ∈ theory M x → comparable M x F G L (pw L i) h l y z K) :
    le (absd (ap2 (sumF F) (pw L d) y) (ap2 (sumF G) (pw L d) z)) (pw L (pred d)*K) ∈ theory M x := by
  have gap := block_distance F G _ L _ y z (fun h hh l hl => (lines h hh l hl).distance)
  ipra_derive [hi,gap]
  exact le_congr (absd_congr (congrAp2 _ (sizes L hi).eqSymm (.eqRefl _))
    (congrAp2 _ (sizes L hi).eqSymm (.eqRefl _))) (congrMul (surface L hi).eqSymm (.eqRefl _)) gap

#print axioms samples.count
#print axioms comparable.distance
#print axioms axis_distance

end LeanProofs.IPRA.Analysis.CoordinateLines
