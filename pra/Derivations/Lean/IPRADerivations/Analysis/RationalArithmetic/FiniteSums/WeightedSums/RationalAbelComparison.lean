import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.WeightedSums.RationalAbelPrefix
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalAbsoluteGap
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalTwoSidedGap
import IPRADerivations.Foundations.GeneratedModels.BoundedTermInduction

/-! # Finite Abel comparison

A uniform bound for the differences of the ordinary prefixes survives
multiplication by the same decreasing weights in [0,1]. The two lists
may have different supports. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalAbel

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory mem_and_iff)
open LeanProofs.IPRA.Foundations.GeneratedModels.TermHull (bounded_induction)
open GaussianRationalL1 (scalarAbs)
open RationalArgmin (rationalEq rationalLE)
open RationalArithmetic (add multiply)
open RationalDivision (subtract)
open RationalFiniteSum (sum)
open RationalGaussianEmbedding (scalarZero scalarOne)
open RationalTwoSidedGap (gap)

def descending (M : PRAModel) (x : M.V) (w : PTm 2) (N y : PTm 1) : Prop :=
  rationalLE (inst2 w zero y) scalarOne ∈ theory M x ∧
  rationalLE scalarZero (inst2 w (pred N) y) ∈ theory M x ∧
  ∀ i, lt i N ∈ theory M x →
    rationalLE (inst2 w i y) (inst2 w (pred i) y) ∈ theory M x

def weighted (M : PRAModel) (x : M.V) (w P A : PTm 2) (N y : PTm 1) : Prop :=
  ∀ i, lt i N ∈ theory M x →
    rationalEq (inst2 A i y) (multiply (inst2 w i y) (inst2 P i y)) ∈ theory M x

variable {M : PRAModel} {x : M.V} {A B P Q w : PTm 2} {N y H : PTm 1}

theorem upper (hH : rationalLE scalarZero H ∈ theory M x)
    (hw : descending M x w N y) (ha : weighted M x w P A N y) (hb : weighted M x w Q B N y)
    (cap : ∀ k, le k N ∈ theory M x →
      rationalLE (sum P k y) (add (sum Q k y) H) ∈ theory M x) :
    rationalLE (sum A N y) (add (sum B N y) H) ∈ theory M x := by
  let φ := prefixBound A B P Q w (var 0) (Syn.shift y) (Syn.shift H)
  let R := fun k => prefixBound A B P Q w k y H ∈ theory M x
  suffices h : R N by
    unfold R at h
    have endCap := cap N (by ipra_derive []; exact le_refl _)
    ipra_derive [h,endCap,pos := hw.2.1]
    exact finish h endCap pos
  refine bounded_induction (P := R) (M := M) (x := x) (φ := φ) N (.qf trivial) ?_ ?_ ?_
  · intro i
    simp only [φ,R,subst_prefixBound,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift]
  · unfold R
    ipra_derive [hH,first := hw.1]
    exact prefix_zero A B P Q hH first
  · intro k hk ih
    unfold R at ih ⊢
    have before := cap k (ipra_fact [hk] => le_of_lt hk)
    ipra_derive [ih,before,desc := hw.2.2 k hk,l := ha k hk,r := hb k hk]
    exact prefix_step ih before desc l r

theorem comparison (hH : rationalLE scalarZero H ∈ theory M x)
    (hw : descending M x w N y) (ha : weighted M x w P A N y) (hb : weighted M x w Q B N y)
    (cap : ∀ k, le k N ∈ theory M x → gap (sum P k y) (sum Q k y) H ∈ theory M x) :
    rationalLE (scalarAbs (subtract (sum A N y) (sum B N y))) H ∈ theory M x := by
  have lo := upper hH hw ha hb fun k hk => (mem_and_iff.mp (cap k hk)).1
  have hi := upper hH hw hb ha fun k hk => (mem_and_iff.mp (cap k hk)).2
  exact ipra_fact [lo,hi] => RationalAbsoluteProduct.abs_sub_le lo hi

#print axioms upper
#print axioms comparison

end LeanProofs.IPRA.Analysis.RationalAbel
