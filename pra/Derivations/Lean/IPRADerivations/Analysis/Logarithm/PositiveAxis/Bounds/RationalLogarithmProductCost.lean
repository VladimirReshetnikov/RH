import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalLogarithmAffineProduct
import IPRADerivations.Core.IntegerBounds
import IPRADerivations.Core.SumTactics

/-! # Preserve a linear decomposition while estimating a product

The quantity R is split as E times the main term J plus V times
a second quantity S. Only J enters the logarithmic bound, together
with an additive error of t units. Products add all four quantities. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000

namespace LeanProofs.IPRA.Analysis.RationalLogarithmRate

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

def productCost (Z R J S E V M F t : PTm n) :=
  (R ≐ E*J+S*V) ⋏ under Z one (M*F) (ZT.ofNat (M*J+F*t))

ipra_subst productCost [subst_under,ZT.subst_ofNat]

variable {Z R J S E V M F t Z' R' J' S' t' : PTm n}

theorem productCost_congr (hz : Γ ⊢[PRAAx] Z ≐ Z') (hr : Γ ⊢[PRAAx] R ≐ R')
    (hj : Γ ⊢[PRAAx] J ≐ J') (hs : Γ ⊢[PRAAx] S ≐ S')
    (h : Γ ⊢[PRAAx] productCost Z R J S E V M F t) :
    Γ ⊢[PRAAx] productCost Z' R' J' S' E V M F t := by
  ipra_rw [← hz,← hr,← hj,← hs] using [subst_productCost]
  exact h

theorem productCost_mono (hd : Γ ⊢[PRAAx] le one (M*F)) (ht : Γ ⊢[PRAAx] le t t')
    (h : Γ ⊢[PRAAx] productCost Z R J S E V M F t) :
    Γ ⊢[PRAAx] productCost Z R J S E V M F t' :=
  .andI h.andE₁ (under_weaken hd h.andE₂ (ZT.ofNat_le (by ipra_le 𝔞 F*sl ht)))

theorem productCost_mul (hd : Γ ⊢[PRAAx] le one (M*F))
    (a : Γ ⊢[PRAAx] productCost Z R J S E V M F t)
    (b : Γ ⊢[PRAAx] productCost Z' R' J' S' E V M F t') :
    Γ ⊢[PRAAx] productCost (Z*Z') (R+R') (J+J') (S+S') E V M F (t+t') := by
  refine .andI ((congrAdd a.andE₁ b.andE₁).eqTrans (by ipra_ring)) ?_
  exact under_congr hd (.eqRefl _) (one_mul _) (.eqRefl _) (by ipra_ring) (product hd a.andE₂ b.andE₂)

theorem product_cost (f g : PTm 2) (x y z w N E V M F t : PTm n)
    (hd : Γ ⊢[PRAAx] le one (M*F))
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      productCost (inst2 f (var 0) (Syn.shift x)) (inst2 g (var 0) (Syn.shift y))
        (inst2 g (var 0) (Syn.shift z)) (inst2 g (var 0) (Syn.shift w))
        (Syn.shift E) (Syn.shift V) (Syn.shift M) (Syn.shift F) (Syn.shift t))) :
    Γ ⊢[PRAAx] productCost (ap2 (prodF f) N x) (ap2 (sumF g) N y)
      (ap2 (sumF g) N z) (ap2 (sumF g) N w) E V M F (N*t) := by
  refine .andI ?_ ?_
  · ipra_sum_lin [hi]
    exact (h.allOpen.wk.impE hi).andE₁
  · have price := under_affine_product f g x z N M (F*t) (M*F) hd
      (by
        ipra_enter [hi]
        exact (h.allOpen.wk.impE hi).andE₂)
    exact under_congr hd (.eqRefl _) (.eqRefl _) (.eqRefl _) (by ipra_ring) price

#print axioms productCost_congr
#print axioms productCost_mono
#print axioms productCost_mul
#print axioms product_cost

end LeanProofs.IPRA.Analysis.RationalLogarithmRate
