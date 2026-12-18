import IPRADerivations.Analysis.FiniteOperations.FiniteSums.SignedBlocks
import IPRADerivations.Foundations.SignedSumLemmas

/-! # A common bound for paired signed sums

The first summand can be positive and the second negative, or vice
versa. Only their linear combination needs a uniform upper bound.
For a rectangular array in the second summand one can change the
order of summation after applying the bound. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.Analysis.SignedUniform

open_ipra
open SignedBlocks (subst_zle)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem step (a b : ZB) (K L i x y : PTm n) (H : ZT n)
    (ih : Γ ⊢[PRAAx] zle (ZT.ofNat K*a.sum i x + ZT.ofNat L*b.sum i y) (ZT.ofNat i*H))
    (pt : Γ ⊢[PRAAx] zle (ZT.ofNat K*a.val i x + ZT.ofNat L*b.val i y) H) :
    Γ ⊢[PRAAx] zle (ZT.ofNat K*a.sum (succ i) x + ZT.ofNat L*b.sum (succ i) y)
      (ZT.ofNat (succ i)*H) := by
  refine zle_of_comb (zsl ih + zsl pt) ?_ (by znn)
  ipra_close [ZB.toZ_sum_succ]

theorem paired (a b : ZB) (K L m x y : PTm n) (H : ZT n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      zle (ZT.ofNat (Syn.shift K)*a.val (var 0) (Syn.shift x)+
        ZT.ofNat (Syn.shift L)*b.val (var 0) (Syn.shift y))
        (H.subst (fun i => var i.succ)))) :
    Γ ⊢[PRAAx] zle (ZT.ofNat K*a.sum m x + ZT.ofNat L*b.sum m y) (ZT.ofNat m*H) := by
  ipra_induct_upto m using [subst_zle,ZT.subst_add,ZT.subst_mul,ZT.subst_ofNat,ZB.subst_sum]
  · refine zle_of_comb 0 ?_ (by znn)
    ipra_close [ZB.toZ_sum_zero]
  ipra_step [ih,hi] using [subst_zle,ZT.subst_add,ZT.subst_mul,ZT.subst_ofNat,ZB.subst_sum]
  have pt := h.allOpen.wk.wk.impE hi
  simp only [InductTactics.ztShift,ZT.subst_ofNat] at ih pt ⊢
  exact step a b (Syn.shift K) (Syn.shift L) (var 0) (Syn.shift x) (Syn.shift y)
    (InductTactics.ztShift H) ih pt

theorem rectangle (a : ZB) (R : ZB3) (K L m N x y : PTm n) (H : ZT n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      zle (ZT.ofNat (Syn.shift K)*a.val (var 0) (Syn.shift x)+
        ZT.ofNat (Syn.shift L)*R.rowBody.sum (Syn.shift N) (pairT (var 0) (Syn.shift y)))
        (H.subst (fun i => var i.succ)))) :
    Γ ⊢[PRAAx] zle (ZT.ofNat K*a.sum m x + ZT.ofNat L*R.cols.sum N (pairT m y))
      (ZT.ofNat m*H) := by
  have e := R.toZ_fubini (Γ := Γ) m N y
  have step : Γ ⊢[PRAAx] zle (ZT.ofNat K*a.sum m x+ZT.ofNat L*R.rows.sum m (pairT N y))
      (ZT.ofNat m*H) := by
    apply paired
    ipra_enter [hi]
    have pt := h.allOpen.wk.impE hi
    ipra_zle [Syn.shift] zsl pt with -𝔞 (Syn.shift L)*ZT.toZ_eq (R.rows_val (var 0) (Syn.shift N) (Syn.shift y))
  ipra_zle zsl step with 𝔞 L*e

#print axioms paired
#print axioms rectangle

end LeanProofs.IPRA.Analysis.SignedUniform
