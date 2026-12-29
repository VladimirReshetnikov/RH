import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCrossedBlocks

/-! # Changing a transition by fractional shears on both sides

The linear term loses a digits and the quadratic term loses 2a.
A small lower left block controls the quadratic term even when
the two shears use frames with different widths. -/

set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 23500

namespace LeanProofs.IPRA.Analysis.RationalSlicedFrame

open_ipra

open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalBlockTriangular (zeroMat matAdd)
open RationalIndependentColumns (complement)
open RationalMatrixAlgebra
open RationalMatrixValuation
open RationalRadicalConjugacy (embed compress shear)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p a k m b r c t F B U X V y z A D : PTm n}

theorem crossed_corner_bound (hp : Γ ⊢[PRAAx] prime p)
    (ix : Γ ⊢[PRAAx] integralRect p X m c) (iu : Γ ⊢[PRAAx] integralRect p U r m)
    (iy : Γ ⊢[PRAAx] integralRect p y c t) (iz : Γ ⊢[PRAAx] integralRect p z b r)
    (corner : Γ ⊢[PRAAx] bound p (compress V B F m t b) t b (ZT.ofNat k)) :
    let Y := embed X V y m c t
    let Z := embed B U z m b r
    Γ ⊢[PRAAx] bound p (matMul (matMul Y F m m m) Z m m m) m m (ZT.ofNat k) := by
  have h := integral_left hp ix (integral_left hp iy corner)
  refine of_equal hp ?_ (integral_right hp (integral_right hp h iz) iu)
  unfold embed compress
  ipra_mat_mul

theorem integral_product_pair (hp : Γ ⊢[PRAAx] prime p)
    (ifx : Γ ⊢[PRAAx] integralRect p F m m)
    (h : Γ ⊢[PRAAx] modAt p k (matMul A D m m m) F m m) :
    Γ ⊢[PRAAx] integralRect p (matMul A D m m m) m m ⋏ modAt p k (matMul A D m m m) F m m :=
  .andI (integral_of_bound hp (wellFormedRect_matMul _ _ _ _ _)
    (from_difference hp (lowerAt (zero_le _) h) (of_integral hp ifx))) h

theorem crossed_shears (hp : Γ ⊢[PRAAx] prime p) (ifx : Γ ⊢[PRAAx] integralRect p F m m)
    (ix : Γ ⊢[PRAAx] integralRect p X m c) (iu : Γ ⊢[PRAAx] integralRect p U r m)
    (iy : Γ ⊢[PRAAx] integralRect p y c t) (iz : Γ ⊢[PRAAx] integralRect p z b r)
    (corner : Γ ⊢[PRAAx] bound p (compress V B F m t b) t b (ZT.ofNat (a+(a+k))))
    (linear : let Y := embed X V y m c t
      let Z := embed B U z m b r
      Γ ⊢[PRAAx] modAt p (a+k) (matAdd (matMul Y F m m m) (matMul F Z m m m) m m)
        (zeroMat m m) m m) :
    let N := fractionalMove p a X V y m c t
    let M := fractionalMove p a B U z m b r
    let P := crossPlus N F M m
    let Q := crossMinus N F M m
    Γ ⊢[PRAAx] (integralRect p P m m ⋏ modAt p k P F m m) ⋏
      (integralRect p Q m m ⋏ modAt p k Q F m m) := by
  intro N M P Q
  have l := divide_power_bound hp linear
  have q := divide_power_bound hp (divide_power_bound hp (crossed_corner_bound hp ix iu iy iz corner))
  have plus : Γ ⊢[PRAAx] modAt p k P F m m := by
    refine of_equal hp ?_ (sum_bound hp l q)
    unfold P N M crossPlus fractionalMove shear
    ipra_mat_expr
  have minus : Γ ⊢[PRAAx] modAt p k Q F m m := by
    refine of_equal hp ?_ (difference hp q l)
    unfold Q N M crossMinus fractionalMove complement
    ipra_mat_expr
  exact .andI (integral_product_pair hp ifx plus) (integral_product_pair hp ifx minus)

#print axioms crossed_corner_bound
#print axioms integral_product_pair
#print axioms crossed_shears

end LeanProofs.IPRA.Analysis.RationalSlicedFrame
