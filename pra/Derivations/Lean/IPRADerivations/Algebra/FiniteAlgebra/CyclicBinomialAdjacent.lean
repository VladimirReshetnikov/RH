import IPRADerivations.Algebra.FiniteAlgebra.CyclicBinomialSeed
import IPRADerivations.Algebra.FiniteAlgebra.RationalBinomialVectorShift
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalBinomialLinearity

/-! # Multiplication by the sum of consecutive terms

Write Yᵢ = Fᵢ₊₁ + Fᵢ. By Pascal's rule the transform of Y in degree i
is the transform of F in degree i+1. Thus the forward law for F
gives a decomposition of every term of the product with Y. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 10000

namespace LeanProofs.IPRA.Algebra.FiniteAlgebra.CyclicBinomial

open_ipra
open LeanProofs.IPRA.Analysis
open RationalArithmetic (add subst_add)
open RationalAlgebra (add_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)} {d k c i m x : PTm n} {f : PTm 2}

def adjacent (f : PTm 2) : PTm 2 :=
  rationalAdd (fstT (var 1)) (inst2 f (succ (var 0)) (sndT (var 1)))
    (inst2 f (var 0) (sndT (var 1)))

theorem adjacent_at (f : PTm 2) (d i x : PTm n) :
    Γ ⊢[PRAAx] inst2 (adjacent f) i (pairT d x) ≐
      rationalAdd d (inst2 f (succ i) x) (inst2 f i x) := by
  ipra_eval! [adjacent,subst_rationalAdd,subst_inst2]

theorem adjacent_transform (f : PTm 2) (d i x : PTm n) :
    Γ ⊢[PRAAx] binomialVector f d (succ i) x ≐
      binomialVector (adjacent f) d i (pairT d x) := by
  refine binomial_vector_pascal f (adjacent f) d i x _ ?_
  ipra_enter [_hj] using [subst_pairT]
  exact adjacent_at f _ _ _

theorem adjacent_next (h : Γ ⊢[PRAAx] forward f d k (succ m) x) (hi : Γ ⊢[PRAAx] le i m) :
    Γ ⊢[PRAAx] inst2 f (succ i) x ≐
      phaseVector d k (binomialVector (adjacent f) d i (pairT d x)) := by
  refine (forward_at h (Common.one_le_succ i) (Common.succ_le_succ hi)).eqTrans ?_
  ipra_congr_app phaseVector [.eqRefl d,.eqRefl k,adjacent_transform f d i x] using [subst_phaseVector]

theorem coord_adjacent (X : PTm n) (hk : Γ ⊢[PRAAx] lt k d) (hc : Γ ⊢[PRAAx] lt c d)
    (h : Γ ⊢[PRAAx] forward f d k (succ m) x) (hi : Γ ⊢[PRAAx] le i m) :
    Γ ⊢[PRAAx] coord d X (inst2 (adjacent f) i (pairT d x)) c ≐
      add (coord d X (inst2 f i x) c)
        (coord d X (inst2 (translate (adjacent f)) i (pairT d (pairT d x))) (back d k c)) := by
  exact ipra_chain [
    coord_congr (.eqRefl X) (adjacent_at f d i x),
    rational_coordinate_add_right (cyclicTensor d) d X _ _ c,
    RationalAlgebra.add_commutative _ _,
    add_congr (.eqRefl _) (coord_congr (.eqRefl X) (adjacent_next h hi)),
    add_congr (.eqRefl _) (coord_phase X _ hk hc),
    add_congr (.eqRefl _) (coord_congr (.eqRefl X) (translate_at (adjacent f) d i _).eqSymm)]

theorem product_adjacent (g : PTm 2) (y : PTm n)
    (hk : Γ ⊢[PRAAx] lt k d) (hc : Γ ⊢[PRAAx] lt c d)
    (h : Γ ⊢[PRAAx] forward f d k (succ m) x) :
    Γ ⊢[PRAAx] product g (adjacent f) d c m y (pairT d x) ≐
      add (product g f d c m y x)
        (product g (translate (adjacent f)) d (back d k c) m y (pairT d (pairT d x))) := by
  refine RationalBinomial.transform_add _ _ _ _ _ _ _ ?_
  ipra_bind i _hi with [hk,hc,h] shifting [d,c,k,m,x,y] using
    [subst_pairT,subst_args,subst_back,subst_forward]
  exact ipra_chain [
    diagonal_at g (adjacent f) d' c' m' y' (pairT d' x') i,
    coord_adjacent _ hk hc h (Common.monus_le_self m' i),
    ← add_congr (diagonal_at g f d' c' m' y' x' i)
      (diagonal_at g (translate (adjacent f)) d' (back d' k' c') m' y'
        (pairT d' (pairT d' x')) i)]

#print axioms adjacent_at
#print axioms adjacent_transform
#print axioms adjacent_next
#print axioms coord_adjacent
#print axioms product_adjacent

end LeanProofs.IPRA.Algebra.FiniteAlgebra.CyclicBinomial
