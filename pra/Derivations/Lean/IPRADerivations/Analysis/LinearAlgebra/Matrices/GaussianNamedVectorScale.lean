import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianNamedScalarMatrix

/-! # A common named scalar on a flat vector

Each entry is its own line in a single phase. The singleton sum
evaluates one ordinary product, with the extra precision requested
by the finite sum program. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianNamedVectorScale

open_ipra

open LeanProofs.IPRA.Combinatorics.AxisIndex (flat)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry_congr)
open GaussianEuclideanDistanceName (pointCN subst_pointCN)
open GaussianFastValueCut (exponent)
open GaussianNameArithmetic (multiplyF multiplyData subst_multiplyData multiply_fast multiply_canonical)
open GaussianNameEquivalence (crossEquivalent point_at)
open GaussianNamedAxisAction (address line lineData line_at output_at)
open GaussianNamedFiniteProductFamily (regularRows regular_at)
open GaussianNamedFiniteSumFamily (sample_at term_at)
open GaussianNamedScalarMatrix (addr addr_at table table_at)
open GaussianRationalDistanceOrder (distance_congr distance_at_earlier_precisions)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def nameF (f g : PR 2) (t : PTm 2) := GaussianNamedAxisAction.nameF f g t addr
def data (x y : PTm n) := GaussianNamedAxisAction.data one one one one x (table one y)

ipra_subst data [GaussianNamedAxisAction.subst_data,GaussianNamedScalarMatrix.subst_table,one]

private theorem index (k : PTm n) : Γ ⊢[PRAAx] flat one one k zero zero ≐ k := by
  unfold flat
  ipra_ring

theorem address_at (x y k : PTm n) :
    Γ ⊢[PRAAx] inst2 address k (data x y) ≐
      GaussianNamedLinearForm.data one (lineData one one k zero x) (pairT zero y) := by
  have eq := (entry_congr (Γ := Γ) (.eqRefl (table one y)) (rem_zero one)).eqTrans
    (table_at one y zero Order.zero_lt_one)
  exact (congrInst2 address (index k).eqSymm (.eqRefl _)).eqTrans
    ((output_at one one one one k zero zero x (table one y) Order.zero_lt_one Order.zero_lt_one).eqTrans
      ((GaussianNamedMatrixAction.address_at _ _ _ _).eqTrans
        (congrPairT (.eqRefl one) (congrPairT (.eqRefl _) (congrPairT (.eqRefl zero) eq)))))

theorem sample (f g : PR 2) (t : PTm 2) (x y k p : PTm n) :
    Γ ⊢[PRAAx] ap2 (nameF f g t) p (inst2 address k (data x y)) ≐
      ap2 (multiplyF g f) (exponent one p) (multiplyData g f y (inst2 t k x)) := by
  let a := GaussianNamedLinearForm.address f g (line t) addr
  let z := pairT (lineData one one k zero x) (pairT zero y)
  have read : Γ ⊢[PRAAx] inst2 a zero z ≐ multiplyData g f y (inst2 t k x) := by
    refine (GaussianNamedLinearForm.address_at f g (line t) addr zero
      (lineData one one k zero x) (pairT zero y)).eqTrans ?_
    have input := (line_at (Γ := Γ) t one one k zero zero x).eqTrans
      (congrInst2 t (index k) (.eqRefl _))
    ipra_congr (multiplyData g f (var 0) (var 1) : PTm 2)
      with [addr_at zero zero y,input] using [subst_multiplyData]
  refine (congrAp2 _ (.eqRefl p) (address_at x y k)).eqTrans ?_
  exact (sample_at (multiplyF g f) a p one z).eqTrans
    (GaussianRationalFiniteSum.sum_singleton _ _
      ((term_at (multiplyF g f) a zero (exponent one p) z).eqTrans
        (congrAp2 _ (.eqRefl _) read)) (multiply_canonical g f y _ _))

theorem coordinate (f g : PR 2) (t : PTm 2) (N x y k : PTm n)
    (hf : Γ ⊢[PRAAx] regularRows f t N x) (hg : Γ ⊢[PRAAx] pointCN g y)
    (hk : Γ ⊢[PRAAx] lt k N) :
    Γ ⊢[PRAAx] crossEquivalent (nameF f g t) (multiplyF g f)
      (inst2 address k (data x y)) (multiplyData g f y (inst2 t k x)) := by
  have prod := multiply_fast g f y _ hg (regular_at f t N x k hf hk)
  ipra_enter with [prod] using [subst_data,subst_multiplyData,subst_pointCN,subst_inst2]
  ipra_scope [p,q] sh Δ shifting [x,y,k]
  exact distance_congr (sample f g t x' y' k' p).eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (distance_at_earlier_precisions p q (exponent one p) q (le_add_right _ _) (le_refl q)
      (point_at _ _ _ _ prod))

#print axioms address_at
#print axioms sample
#print axioms coordinate

end LeanProofs.IPRA.Analysis.GaussianNamedVectorScale
