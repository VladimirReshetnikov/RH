import IPRADerivations.Core.RewriteTactics
import IPRADerivations.Foundations.SignedSums
import IPRADerivations.Foundations.BoundedFormulas
import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.SumSplit
import IPRADerivations.Core.LinearCombination
import IPRADerivations.Core.Fubini

/-! # Single-index support and one-term changes of bounded sums -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.SingleIndexSums

open_ipra
open LeanProofs.IPRA.Foundations.BoundedFormulas (subst_up_shift')

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- An equality bit in a bounded sum selects the corresponding value of a weight body. -/
theorem sum_weight_at (h f : PTm 2) {N c x z : PTm n} (hc : Γ ⊢[PRAAx] lt c N)
    (hf : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      (inst2 h (var 0) (Syn.shift z) ≐ eqb (Syn.shift c) (var 0) * inst2 f (var 0) (Syn.shift x)))) :
    Γ ⊢[PRAAx] ap2 (sumF h) N z ≐ inst2 f c x := by
  refine Prf.eqTrans ?_ (sum_delta f hc)
  refine sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hi]
  rw [inst2_dB]
  refine (hf.allOpen.wk.impE hi).eqTrans ?_
  ipra_rw [fst_pair, snd_pair]

/-- A sum whose terms below `N` vanish away from one index `c < N` is its term at `c`. -/
theorem sum_supported_at (h : PTm 2) {N c z : PTm n} (hc : Γ ⊢[PRAAx] lt c N)
    (hz : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      (neg (Syn.shift c ≐ var 0) ⟶ (inst2 h (var 0) (Syn.shift z) ≐ zero)))) :
    Γ ⊢[PRAAx] ap2 (sumF h) N z ≐ inst2 h c z := by
  refine sum_weight_at h h hc ?_
  ipra_enter [hi]
  refine .orE (eq_or_ne (Syn.shift c) (var 0)) ?_ ?_
  · exact ((congrMul (eqb_of_eq Prf.hyp0) (.eqRefl _)).eqTrans (one_mul _)).eqSymm
  · exact (((hz.allOpen.wk.impE hi).wk).impE Prf.hyp0).eqTrans
      (mul_eq_zero_of_left (eqb_of_ne Prf.hyp0)).eqSymm

theorem single_sum (f : PTm 2) (N a u x : PTm n) (ha : Γ ⊢[PRAAx] lt a N)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      inst2 f (var 0) (Syn.shift x) ≐ eqb (Syn.shift a) (var 0) * Syn.shift u)) :
    Γ ⊢[PRAAx] ap2 (sumF f) N x ≐ u :=
  sum_weight_at f (var 1) (x := u) (z := x) ha h

/-! ## Two sums that differ at one index -/

/-- The summands `f` with the data `x` and `g` with the data `y` agree at every index below `m`
other than `j`. -/
def agreeExcept (f g : PTm 2) (x y m j : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift m) ⟶ neg (var 0 ≐ Syn.shift j) ⟶
    inst2 f (var 0) (Syn.shift x) ≐ inst2 g (var 0) (Syn.shift y))

ipra_subst agreeExcept [subst_up_shift', Syn.subst_shift, Syn.shift_subst]

theorem agree_except_at (f g : PTm 2) (x y m j i : PTm n) (h : Γ ⊢[PRAAx] agreeExcept f g x y m j)
    (hi : Γ ⊢[PRAAx] lt i m) (hne : Γ ⊢[PRAAx] neg (i ≐ j)) : Γ ⊢[PRAAx] inst2 f i x ≐ inst2 g i y := by ipra_elim h at i with [hi, hne] using [agreeExcept]

private theorem middle_term (f : PTm 2) (x j : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF (offB f)) one (pairT j x) ≐ inst2 f j x :=
  (sum_singleton (offB f) (pairT j x)).eqTrans
    ((inst2_offB_pair f zero j x).eqTrans (congrInst2 f (add_zero j) (.eqRefl x)))

/-- Two bounded sums whose summands agree at every index below the bound other than `j < m` agree after
exchanging the two summands at `j`. -/
theorem sum_single_change (f g : PTm 2) (x y m j : PTm n) (hj : Γ ⊢[PRAAx] lt j m)
    (h : Γ ⊢[PRAAx] agreeExcept f g x y m j) :
    Γ ⊢[PRAAx] ap2 (sumF f) m x + inst2 g j y ≐ ap2 (sumF g) m y + inst2 f j x := by
  let t := monus m (succ j)
  have span : Γ ⊢[PRAAx] m ≐ j + one + t := (eq_add_of_le hj).eqTrans (by ipra_ring)
  have left : Γ ⊢[PRAAx] ap2 (sumF f) m x ≐
      ap2 (sumF f) j x + inst2 f j x + ap2 (sumF (offB f)) t (pairT (j + one) x) :=
    (congrAp2 (sumF f) span (.eqRefl _)).eqTrans
      ((sum_split₃ f j one t x).eqTrans (congrAdd (congrAdd (.eqRefl _) (middle_term f x j)) (.eqRefl _)))
  have right : Γ ⊢[PRAAx] ap2 (sumF g) m y ≐
      ap2 (sumF f) j x + inst2 g j y + ap2 (sumF (offB f)) t (pairT (j + one) x) := by
    refine (congrAp2 (sumF g) span (.eqRefl _)).eqTrans
      ((sum_split₃ g j one t y).eqTrans (congrAdd (congrAdd ?_ (middle_term g y j)) ?_))
    · refine (sum_congr_bounded _ _ _ _ _ ?_).eqSymm
      ipra_enter [hi] with [hj, h]
      exact agree_except_at f g _ _ _ _ (var 0) h (lt_of_lt_of_le hi (le_of_lt hj)) (Common.ne_of_lt hi)
    · refine (sum_congr_bounded _ _ _ _ _ ?_).eqSymm
      ipra_enter [hi] with [span, h] using [one]
      exact (inst2_offB_pair f (var 0) _ _).eqTrans
        ((agree_except_at f g _ _ _ _ (Syn.shift j + one + var 0) h
          (lt_congr (.eqRefl _) span.eqSymm
            (le_congr (by ipra_ring) (.eqRefl _) (Common.add_le_add (le_refl (Syn.shift j + one)) hi)))
          (Order.ne_symm (Common.ne_of_lt (le_congr (.eqRefl _) (by ipra_ring)
            (le_add_right (succ (Syn.shift j)) (var 0)))))).eqTrans
          (inst2_offB_pair g (var 0) _ _).eqSymm)
  ipra_lc natEq left - natEq right

def delta (g : ZB) : ZB := ⟨dB g.pos,dB g.neg⟩

theorem delta_at (g : ZB) (i j x : PTm n) :
    ZT.toZ Γ ((delta g).val j (pairT i x)) = ZT.toZ Γ (ZT.ofNat (eqb i j) * g.val j x) := by
  have e (g : PTm 2) : Γ ⊢[PRAAx] inst2 (dB g) j (pairT i x) ≐ eqb i j*inst2 g j x := by
    rw [inst2_dB]
    ipra_rw [fst_pair,snd_pair]
  rw [ZB.toZ_val,ZT.toZ_mul,ZT.toZ_ofNat,ZB.toZ_val]
  unfold delta
  rw [natEq (e _),natEq (e _)]
  simp only [Q.mk_mul,map_mul,mul_sub]

theorem delta_sum (g : ZB) (N i x : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    ZT.toZ Γ ((delta g).sum N (pairT i x)) = ZT.toZ Γ (g.val i x) := by
  rw [ZB.toZ_sum,ZB.toZ_val]
  unfold delta
  rw [natEq (sum_delta _ hi),natEq (sum_delta _ hi)]

#print axioms sum_weight_at
#print axioms sum_supported_at
#print axioms single_sum
#print axioms sum_single_change
#print axioms delta_sum

end LeanProofs.IPRA.Foundations.SingleIndexSums
