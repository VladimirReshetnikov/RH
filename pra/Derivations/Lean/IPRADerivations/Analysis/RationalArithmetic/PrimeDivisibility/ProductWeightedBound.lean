import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.ProductUpperBound
import IPRADerivations.Analysis.Polynomials.RootFinding.RealRoots.PolynomialBisection

/-! # Fractional shares for a signed valuation sum

A factor charged weight zero may have any nonpositive valuation.
The total charge depends on the sum of the weights, independently
of how many factors occur. The common denominator M permits sharing
a natural budget between more factors than its size. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.Analysis.RationalProductValues

open_ipra
open PolynomialBisection (zle_scale_cancel)
open RationalPrimeValuation (value subst_value)
open SignedBlocks (subst_zle)

variable {n : ℕ} {Γ : List (Fm PTm n)} {f g : PTm 2} {p N i d L M c x y : PTm n}

def shares (f g : PTm 2) (p N x y d L : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    zle (ZT.ofNat (Syn.shift d)*value (Syn.shift p) (inst2 f (var 0) (Syn.shift x)))
      (ZT.ofNat (inst2 g (var 0) (Syn.shift y)*Syn.shift L)))

ipra_subst shares [subst_zle,ZT.subst_mul,ZT.subst_ofNat,subst_value,subst_inst2,
  Syn.shift_subst,Syn.subst_shift]

private theorem share_step
    (ih : Γ ⊢[PRAAx] zle (ZT.ofNat d*total f p i x) (ZT.ofNat (ap2 (sumF g) i y*L)))
    (term : Γ ⊢[PRAAx] zle (ZT.ofNat d*value p (inst2 f i x)) (ZT.ofNat (inst2 g i y*L))) :
    Γ ⊢[PRAAx] zle (ZT.ofNat d*total f p (succ i) x) (ZT.ofNat (ap2 (sumF g) (succ i) y*L)) := by
  ipra_zle zsl ih + zsl term with 𝔞 L*natEq (sum_succ' g i y) - 𝔞 d*ZT.toZ_eq (total_succ f p i x)

theorem shares_total (h : Γ ⊢[PRAAx] shares f g p N x y d L) :
    Γ ⊢[PRAAx] zle (ZT.ofNat d*total f p N x) (ZT.ofNat (ap2 (sumF g) N y*L)) := by
  ipra_induct_upto N using [subst_zle,ZT.subst_mul,ZT.subst_ofNat,subst_total,subst_ap2]
  · refine zle_of_comb (𝔞 (ap2 (sumF g) zero y*L)) ?_ (by znn)
    ipra_close [total,ZB.toZ_sum_zero]
  ipra_step [ih,hi] using [subst_zle,ZT.subst_mul,ZT.subst_ofNat,subst_total,subst_ap2]
  have term := h.allOpen.wk.wk.impE hi
  simp only [InductTactics.ztShift,ZT.subst_ofNat,Syn.shift] at ih term ⊢
  exact share_step ih term

theorem fractional_shares (hm : Γ ⊢[PRAAx] le one M)
    (hc : Γ ⊢[PRAAx] le (ap2 (sumF g) N y) (M*c))
    (h : Γ ⊢[PRAAx] shares f g p N x y (M*d) L) :
    Γ ⊢[PRAAx] zle (ZT.ofNat d*total f p N x) (ZT.ofNat (c*L)) := by
  apply zle_scale_cancel hm
  ipra_zle zsl (shares_total h) + 𝔞 L*sl hc

#print axioms shares_total
#print axioms fractional_shares

end LeanProofs.IPRA.Analysis.RationalProductValues
