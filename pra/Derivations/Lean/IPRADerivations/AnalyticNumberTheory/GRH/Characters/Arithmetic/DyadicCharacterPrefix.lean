import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Arithmetic.CharPartialSums
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Arithmetic.DyadicCharacterIntervals
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.ModArith

/-!
# Reducing periodic signed sums to one period

If the positive and negative parts have the same complete sum,
their difference over any prefix has the same magnitude as the
window of length given by the remainder at the same starting point.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.DyadicCharacterPrefix

open_ipra
open DyadicCharacterIntervals (window windowAbs)
open AbsDiff (absd absd_congr absd_shift_eq)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The whole-period part and the zero-start remainder of a periodic prefix. -/
private theorem prefix_split (f : PTm 2) (N q x : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) :
    Γ ⊢[PRAAx] ap2 (sumF (perB f)) N (pairT q x) ≐
      quo N q*ap2 (sumF f) q x + ap2 (sumF f) (rem N q) x := by
  ipra_rw [cps_split f hq N x, per_aligned_sum f (quo N q) x hq (.eqRefl _)
    (le_of_lt (Multiplicative.rem_lt' hq N))]

/-- Equal full-period sums cancel exactly in the magnitude of the prefix. -/
theorem prefix_reduce (f g : PTm 2) (N q x : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q))
    (mean : Γ ⊢[PRAAx] ap2 (sumF f) q x ≐ ap2 (sumF g) q x) :
    Γ ⊢[PRAAx] absd (ap2 (sumF (perB f)) N (pairT q x))
        (ap2 (sumF (perB g)) N (pairT q x)) ≐
      windowAbs (perB f) (perB g) zero (rem N q) (pairT q x) := by
  refine (absd_congr (prefix_split f N q x hq) (prefix_split g N q x hq)).eqTrans ?_
  have small := le_of_lt (Multiplicative.rem_lt' hq N)
  unfold windowAbs window
  ipra_rw [← mean, per_aligned_sum f zero x hq (mul_zero q).eqSymm small,
    per_aligned_sum g zero x hq (mul_zero q).eqSymm small]
  have cancel := absd_shift_eq (Γ := Γ) (ap2 (sumF f) (rem N q) x) (ap2 (sumF g) (rem N q) x)
    (quo N q*ap2 (sumF f) q x)
  ipra_transport cancel with [add_comm _ _, add_comm _ _]

/-- Congruent starts give equal windows of every length. -/
theorem window_congr_residue (f : PTm 2) (s t L m x : PTm n)
    (hm : Γ ⊢[PRAAx] m ≐ succ (pred m)) (same : Γ ⊢[PRAAx] rem s m ≐ rem t m) :
    Γ ⊢[PRAAx] window (perB f) s L (pairT m x) ≐ window (perB f) t L (pairT m x) := by
  refine sum_congr_bounded _ _ _ _ L ?_
  ipra_enter [_hi] with [hm, same] using [subst_pairT, subst_ap2]
  let i : PTm (n+1) := var 0
  let M := Syn.shift m
  let X := Syn.shift x
  have residue := rem_add_congr hm same (.eqRefl (rem i M))
  exact (offPer_at f i (Syn.shift s) M X).eqTrans
    ((congrInst2 f residue (.eqRefl X)).eqTrans (offPer_at f i (Syn.shift t) M X).eqSymm)

/-- Adding a multiple of the period to the start leaves every window unchanged. -/
theorem window_shift_period (f : PTm 2) (s N q x k : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) :
    Γ ⊢[PRAAx] window (perB f) (s+q*k) N (pairT q x) ≐ window (perB f) s N (pairT q x) := by
  refine sum_congr_bounded _ _ _ _ N ?_
  ipra_enter [_hi] with [hq] using [subst_pairT]
  let i : PTm (n+1) := var 0
  let S := Syn.shift s
  let Q := Syn.shift q
  let X := Syn.shift x
  let K := Syn.shift k
  have reorder : (lt i (Syn.shift N) :: Γ.map Fm.shift) ⊢[PRAAx] (S+Q*K)+i ≐ (S+i)+Q*K := by ipra_ring
  have indices := (congrAp2 remF reorder (.eqRefl Q)).eqTrans (rem_add_mul' hq)
  exact (offPer_at f i (S+Q*K) Q X).eqTrans
    ((congrInst2 f indices (.eqRefl X)).eqTrans (offPer_at f i S Q X).eqSymm)

/-- Reading one whole period gives the complete sum at any starting point. -/
theorem whole_period (f : PTm 2) (s q x : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) :
    Γ ⊢[PRAAx] window (perB f) s q (pairT q x) ≐ ap2 (sumF f) q x := by
  let w := pairT q x
  have left := DyadicCharacterIntervals.window_split (Γ := Γ) (perB f) zero s q w
  have right := DyadicCharacterIntervals.window_split (Γ := Γ) (perB f) zero q s w
  ipra_rw [zero_add s] at left
  ipra_rw [zero_add q] at right
  have swap : Γ ⊢[PRAAx] window (perB f) zero (s+q) w ≐ window (perB f) zero (q+s) w :=
    congrAp2 (sumF (offB (perB f))) (add_comm s q) (.eqRefl _)
  have rotate := window_shift_period f zero s q x one hq
  ipra_rw [Common.mul_one_right q, zero_add q] at rotate
  have aligned := per_aligned_sum f zero x hq (mul_zero q).eqSymm (le_refl q)
  ipra_lc natEq (left.eqSymm.eqTrans (swap.eqTrans right)) + natEq rotate + natEq aligned

private theorem periodized_window (f : PTm 2) (s N q x : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) :
    Γ ⊢[PRAAx] ap2 (sumF (perB (offB (perB f)))) N (pairT q (pairT s (pairT q x))) ≐
      window (perB f) s N (pairT q x) := by
  refine sum_congr_bounded _ _ _ _ N ?_
  ipra_enter [_hi] with [hq] using [subst_pairT]
  let i : PTm (n+1) := var 0
  let S := Syn.shift s
  let Q := Syn.shift q
  let X := Syn.shift x
  have same : _ ⊢[PRAAx] rem (S+rem i Q) Q ≐ rem (S+i) Q :=
    rem_add_congr hq (.eqRefl (rem S Q)) (Division.rem_idempotent hq)
  exact (perB_at (offB (perB f)) i Q (pairT S (pairT Q X))).eqTrans
    ((offPer_at f (rem i Q) S Q X).eqTrans
      ((congrInst2 f same (.eqRefl X)).eqTrans (offPer_at f i S Q X).eqSymm))

/-- Equal period sums cancel from a signed window at any start. -/
theorem window_reduce (f g : PTm 2) (s N q x : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q))
    (mean : Γ ⊢[PRAAx] ap2 (sumF f) q x ≐ ap2 (sumF g) q x) :
    Γ ⊢[PRAAx] windowAbs (perB f) (perB g) s N (pairT q x) ≐
      windowAbs (perB f) (perB g) s (rem N q) (pairT q x) := by
  let w := pairT q x
  let split (a : PTm 2) : Γ ⊢[PRAAx] window (perB a) s N w ≐
      quo N q*window (perB a) s q w + window (perB a) s (rem N q) w :=
    (periodized_window a s N q x hq).eqSymm.eqTrans (prefix_split (offB (perB a)) N q (pairT s w) hq)
  have full := (whole_period f s q x hq).eqTrans (mean.eqTrans (whole_period g s q x hq).eqSymm)
  unfold windowAbs
  refine (absd_congr (split f) (split g)).eqTrans ?_
  ipra_rw [← full]
  have cancel := absd_shift_eq (Γ := Γ) (window (perB f) s (rem N q) w)
    (window (perB g) s (rem N q) w) (quo N q*window (perB f) s q w)
  ipra_transport cancel with [add_comm _ _, add_comm _ _]

#print axioms prefix_reduce
#print axioms window_reduce
#print axioms window_congr_residue

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.DyadicCharacterPrefix
