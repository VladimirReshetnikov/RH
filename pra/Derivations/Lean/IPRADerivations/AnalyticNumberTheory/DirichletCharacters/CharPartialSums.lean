import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Convolution.Multiplicative
import IPRADerivations.Core.BlockSum
import IPRADerivations.Foundations.NaturalDistance
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.ModArith
import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.OrderCertificates

/-!
# Periodic sums at arbitrary starting points

The body `perB f` reads `f(i mod q,t)` at `(i,⟨q,t⟩)`. The sum over a window
starting at `s` reads the same body at `s+i`. A window of length `q·M`
contains exactly `M` complete periods, even when `s` is not a multiple of
`q` (`per_window_block`). Splitting off these periods leaves a window
of length `x mod q` at the original start.

For two rows with the same complete sum `B`, the whole periods cancel in
the signed difference. The remaining parts each lie between zero and `B`,
so the absolute difference is at most `B` at every start and length.
If the two rows sum pointwise to at most one, then `2B ≤ q`. The cases
`s = 0` and `s = 1` give the prefix bounds used in Abel summation.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open_ipra
open AbsDiff (absd absd_le absd_shift_eq)

variable {k : Nat} {Γ : List (Fm PTm k)}

/-! ## Shifts and small readings -/

theorem cps_sh_ap2 (F : PR 2) (a b : PTm k) :
    Syn.shift (ap2 F a b) = ap2 F (Syn.shift a) (Syn.shift b) := by
  simp only [Syn.shift, subst_ap2]

theorem cps_sh_one : Syn.shift (succ zero : PTm k) = succ zero := by
  simp only [Syn.shift, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]

/-- The body that reads its parameter: `inst2 (var 1) i x = x`. -/
theorem cps_inst2_var1 (i x : PTm k) : inst2 (var 1 : PTm 2) i x = x := by simp [inst2]

/-- `|a − b|` respects equations in both arguments. -/
theorem cps_absd_congr {a a' b b' : PTm k} (ha : Γ ⊢[PRAAx] a ≐ a') (hb : Γ ⊢[PRAAx] b ≐ b') :
    Γ ⊢[PRAAx] absd a b ≐ absd a' b' :=
  AbsDiff.absd_congr ha hb

/-- A sum of `N` terms each equal to `L` is `N · L`. -/
theorem cps_sum_const (f : PTm 2) {N L x : PTm k}
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ (inst2 f (var 0) (Syn.shift x) ≐ Syn.shift L))) :
    Γ ⊢[PRAAx] ap2 (sumF f) N x ≐ N * L := by
  refine (sum_congr_bounded f (var 1) x L N ?_).eqTrans (sum_const_param N L)
  rw [cps_inst2_var1]
  exact h

/-! ## The periodic reading -/

/-- `χ(n mod q, t)`, over `0 = n`, `1 = ⟨q, t⟩`. -/
def perB (χ : PTm 2) : PTm 2 := Syn.subst ![rem (var 0) (fstT (var 1)), sndT (var 1)] χ

theorem inst2_perB (χ : PTm 2) (i w : PTm k) :
    inst2 (perB χ) i w = inst2 χ (rem i (fstT w)) (sndT w) := by
  simp only [inst2, perB, Syn.subst_subst]; congr 1; funext l; fin_cases l <;> simp

/-- The reading of the periodic body: `perB χ (n, ⟨q, t⟩) = χ(n mod q, t)`. -/
theorem perB_at (χ : PTm 2) (i q t : PTm k) :
    Γ ⊢[PRAAx] inst2 (perB χ) i (pairT q t) ≐ inst2 χ (rem i q) t := by
  rw [inst2_perB]
  exact congrInst2 χ (congrAp2 remF (.eqRefl i) (fst_pair q t)) (snd_pair q t)

/-- Reading a body on a window with offset `s`. -/
theorem offB_at (f : PTm 2) (i s t : PTm k) :
    Γ ⊢[PRAAx] inst2 (offB f) i (pairT s t) ≐ inst2 f (s + i) t :=
  inst2_offB_pair f i s t

/-- The tail reading: `offB (perB χ) (n, ⟨A, ⟨q, t⟩⟩) = χ((A + n) mod q, t)`. -/
theorem offPer_at (χ : PTm 2) (i A q t : PTm k) :
    Γ ⊢[PRAAx] inst2 (offB (perB χ)) i (pairT A (pairT q t)) ≐ inst2 χ (rem (A + i) q) t :=
  (offB_at (perB χ) i A (pairT q t)).eqTrans (perB_at χ (A + i) q t)

/-- A window through one period, starting at a multiple of `q`, reads the initial character rows. -/
theorem per_aligned_sum (χ : PTm 2) {q r A : PTm k} (M t : PTm k) (hq : Γ ⊢[PRAAx] q ≐ succ (pred q))
    (hA : Γ ⊢[PRAAx] A ≐ q * M) (hr : Γ ⊢[PRAAx] le r q) :
    Γ ⊢[PRAAx] ap2 (sumF (offB (perB χ))) r (pairT A (pairT q t)) ≐ ap2 (sumF χ) r t := by
  refine sum_congr_bounded _ _ _ _ r ?_
  ipra_enter [hi] with [hq, hA, hr] using [subst_pairT]
  exact (offPer_at χ _ _ _ _).eqTrans (congrInst2 χ
    (Multiplicative.rem_eq' hq (congrAdd hA (.eqRefl _)) (lt_of_lt_of_le hi hr)) (.eqRefl _))

/-! ## Whole periods -/

/-- `χ(j, x)`, a body over `(i, j, x)` that ignores `i`. -/
def perA (χ : PTm 2) : PTm 3 := Syn.subst ![var 1, var 2] χ

theorem inst3_perA (χ : PTm 2) (i j x : PTm k) : inst3 (perA χ) i j x = inst2 χ j x := by
  simp only [inst3, inst2, perA, Syn.subst_subst]; congr 1; funext l; fin_cases l <;> rfl

theorem perA_at (χ : PTm 2) (i j x : PTm k) : Γ ⊢[PRAAx] inst3 (perA χ) i j x ≐ inst2 χ j x := by
  rw [inst3_perA]
  exact .eqRefl _

/-- A row of the flattened sum is a full period: `Σ_{j<q} perA χ (i, j, t) = Σ_{j<q} χ(j, t)`. -/
theorem cps_row (χ : PTm 2) (i q t : PTm k) :
    Γ ⊢[PRAAx] ap2 (sumF (rowB (perA χ))) q (pairT i t) ≐ ap2 (sumF χ) q t := by
  refine sum_congr_bounded (rowB (perA χ)) χ (pairT i t) t q (.allI (.impI ?_))
  simp only [shift_pairT]
  rw [inst2_rowB, inst3_perA]
  exact congrInst2 χ (.eqRefl _) (snd_pair _ _)

/-- `Σ_{n<qM} χ(n mod q, t) = M · Σ_{c<q} χ(c, t)` for `q ≥ 1`. -/
theorem per_block (χ : PTm 2) {q : PTm k} (M t : PTm k) (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) :
    Γ ⊢[PRAAx] ap2 (sumF (perB χ)) (q * M) (pairT q t) ≐ M * ap2 (sumF χ) q t := by
  refine (congrAp2 (sumF (perB χ)) (mul_comm q M) (.eqRefl _)).eqTrans
    ((BlockSum.block_sum (perB χ) M q (pairT q t)).eqTrans ?_)
  refine cps_sum_const (BlockSum.blkB (perB χ)) ?_
  ipra_enter [_hi] with [hq] using [subst_pairT, subst_ap2]
  exact (BlockSum.blk_at (perB χ) _ _ _).eqTrans
    (per_aligned_sum χ (var 0) (Syn.shift t) hq (mul_comm _ _) (le_refl _))

/-- A window of length `x` starting at `s` in a row read modulo `q`. -/
abbrev perWindow (f : PTm 2) (s x q t : PTm k) : PTm k :=
  ap2 (sumF (offB (perB f))) x (pairT s (pairT q t))

/-- Splitting the same prefix first at `s` and then at `q·M` shows that
every length-`q·M` window has the same sum. -/
theorem per_window_block (f : PTm 2) (s M q t : PTm k)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) :
    Γ ⊢[PRAAx] perWindow f s (q*M) q t ≐ M * ap2 (sumF f) q t := by
  let w := pairT q t
  have rotate : Γ ⊢[PRAAx] perWindow f (q*M) s q t ≐ ap2 (sumF (perB f)) s w := by
    refine sum_congr_bounded _ _ _ _ s ?_
    ipra_enter [_hi] with [hq] using [w, subst_pairT]
    refine (offPer_at f _ _ _ _).eqTrans (Prf.eqTrans ?_ (perB_at f _ _ _).eqSymm)
    exact congrInst2 f ((congrAp2 remF (add_comm _ _) (.eqRefl _)).eqTrans (rem_add_mul' hq)) (.eqRefl _)
  apply add_left_cancel (a := ap2 (sumF (perB f)) s w)
  refine (sum_split (perB f) s (q*M) w).eqSymm.eqTrans ?_
  refine (congrAp2 (sumF (perB f)) (add_comm s (q*M)) (.eqRefl w)).eqTrans ?_
  exact (sum_split (perB f) (q*M) s w).eqTrans
    ((congrAdd (per_block f M t hq) rotate).eqTrans (add_comm _ _))

/-- A complete period gives the sum of the original row at every offset. -/
theorem per_window_whole (f : PTm 2) (s q t : PTm k)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) :
    Γ ⊢[PRAAx] perWindow f s q q t ≐ ap2 (sumF f) q t :=
  (congrAp2 (sumF (offB (perB f))) (Common.mul_one_right q).eqSymm (.eqRefl _)).eqTrans
    ((per_window_block f s one q t hq).eqTrans (one_mul _))

/-- Keep the initial remainder and remove complete periods from the right. -/
theorem per_window_split (f : PTm 2) (s x q t : PTm k)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) :
    Γ ⊢[PRAAx] perWindow f s x q t ≐
      perWindow f s (rem x q) q t + quo x q * ap2 (sumF f) q t := by
  let w := pairT q t
  let r := rem x q
  let M := quo x q
  have cut : Γ ⊢[PRAAx] s+x ≐ (s+r)+q*M :=
    (congrAdd (.eqRefl s) (div_mod_at (x := x) hq).andE₁).eqTrans (by
      dsimp only [r, M]
      ipra_ring)
  apply add_left_cancel (a := ap2 (sumF (perB f)) s w)
  refine (sum_split (perB f) s x w).eqSymm.eqTrans ?_
  refine (congrAp2 (sumF (perB f)) cut (.eqRefl w)).eqTrans ?_
  exact (sum_split (perB f) (s+r) (q*M) w).eqTrans
    ((congrAdd (sum_split (perB f) s r w) (per_window_block f (s+r) M q t hq)).eqTrans (add_assoc _ _ _))

/-- Complete periods cancel from the signed difference at any offset. -/
theorem per_window_reduce (f g : PTm 2) (s x q t : PTm k)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q))
    (hc : Γ ⊢[PRAAx] ap2 (sumF f) q t ≐ ap2 (sumF g) q t) :
    Γ ⊢[PRAAx] absd (perWindow f s x q t) (perWindow g s x q t) ≐
      absd (perWindow f s (rem x q) q t) (perWindow g s (rem x q) q t) :=
  (cps_absd_congr ((per_window_split f s x q t hq).eqTrans (congrAdd (.eqRefl _) (congrMul (.eqRefl _) hc)))
    (per_window_split g s x q t hq)).eqTrans (absd_shift_eq _ _ _)

/-- A window at zero is an ordinary prefix. -/
theorem per_window_zero (f : PTm 2) (x q t : PTm k) :
    Γ ⊢[PRAAx] perWindow f zero x q t ≐ ap2 (sumF (perB f)) x (pairT q t) := by
  refine sum_congr_bounded _ _ _ _ x ?_
  ipra_enter [_hi] using [subst_pairT]
  exact (offB_at (perB f) _ _ _).eqTrans (congrInst2 (perB f) (zero_add _) (.eqRefl _))

/-- A window at one is a prefix of the shifted body. -/
theorem per_window_one (f : PTm 2) (x q t : PTm k) :
    Γ ⊢[PRAAx] perWindow f one x q t ≐ ap2 (sumF (shiftBody (perB f))) x (pairT q t) := by
  refine sum_congr_bounded _ _ _ _ x ?_
  ipra_enter [_hi] using [subst_pairT]
  rw [inst2_shiftBody]
  exact (offB_at (perB f) _ _ _).eqTrans (congrInst2 (perB f) (by ipra_ring) (.eqRefl _))

/-! ## Incomplete periods -/

/-- for `r ≤ q`, `Σ_{n<r} χp((qM + n) mod q, t) + Σ_{n<r} χm((qM + n) mod q, t) ≤ r`. -/
theorem per_rest_le (χp χm : PTm 2) {q t r : PTm k} (M : PTm k) (hq : Γ ⊢[PRAAx] q ≐ succ (pred q))
    (hb : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift q) ⟶
      le (inst2 χp (var 0) (Syn.shift t) + inst2 χm (var 0) (Syn.shift t)) (succ zero)))
    (hr : Γ ⊢[PRAAx] le r q) :
    Γ ⊢[PRAAx] le (ap2 (sumF (offB (perB χp))) r (pairT (q * M) (pairT q t)) +
      ap2 (sumF (offB (perB χm))) r (pairT (q * M) (pairT q t))) r := by
  have e := congrAdd (per_aligned_sum χp M t hq (.eqRefl _) hr) (per_aligned_sum χm M t hq (.eqRefl _) hr)
  refine le_congr (e.eqTrans (sum_add χp χm r t).eqSymm).eqSymm (Common.mul_one_right r) ?_
  refine sum_le_uniform_bound (addBody χp χm) (.allI (.impI ?_))
  rw [cps_sh_one, inst2_addBody]
  exact .impE hb.allOpen.wk (lt_of_lt_of_le Prf.hyp0 (Order.shift_le hr).wk)

/-! ## Splitting a prefix -/

/-- The cut at `q · (x div q)`: `Σ_{n<x} χ(n mod q) = (x div q) Σ_{c<q} χ(c) + Σ_{n < x mod q} χ((q (x div q) + n) mod q)`. -/
theorem cps_split (χ : PTm 2) {q : PTm k} (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (x t : PTm k) :
    Γ ⊢[PRAAx] ap2 (sumF (perB χ)) x (pairT q t) ≐
      quo x q * ap2 (sumF χ) q t + ap2 (sumF (offB (perB χ))) (rem x q) (pairT (q * quo x q) (pairT q t)) := by
  refine (congrAp2 (sumF (perB χ)) (div_mod_at (x := x) hq).andE₁ (.eqRefl _)).eqTrans ?_
  exact (sum_split (perB χ) _ _ _).eqTrans (congrAdd (per_block χ (quo x q) t hq) (.eqRefl _))

/-- Dropping a common additive term preserves a bound on the distance. -/
theorem cps_absd_cancel {U V A B X c : PTm k} (eU : Γ ⊢[PRAAx] U ≐ A + X) (eV : Γ ⊢[PRAAx] V ≐ B + X)
    (h : Γ ⊢[PRAAx] le (absd A B) c) : Γ ⊢[PRAAx] le (absd U V) c :=
  le_congr ((cps_absd_congr eU eV).eqTrans (absd_shift_eq A B X)).eqSymm (.eqRefl _) h

/-- `P = B + u`, `M = B + v`, `u + v ≤ r ≤ c` give `|P − M| ≤ c`. -/
theorem cps_absd_rest {P M B u v r c : PTm k} (eP : Γ ⊢[PRAAx] P ≐ B + u) (eM : Γ ⊢[PRAAx] M ≐ B + v)
    (huv : Γ ⊢[PRAAx] le (u + v) r) (hr : Γ ⊢[PRAAx] le r c) : Γ ⊢[PRAAx] le (absd P M) c :=
  cps_absd_cancel (eP.eqTrans (add_comm B u)) (eM.eqTrans (add_comm B v))
    (le_trans (Common.add_le_add (Common.monus_le_self u v) (Common.monus_le_self v u)) (le_trans huv hr))

/-! ## Common-count bounds -/

/-- The common count is at most half the modulus for disjoint bit rows. -/
theorem real_char_count_bound (χp χm : PTm 2) {q t : PTm k}
    (hb : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift q) ⟶
      le (inst2 χp (var 0) (Syn.shift t) + inst2 χm (var 0) (Syn.shift t)) one))
    (hc : Γ ⊢[PRAAx] ap2 (sumF χp) q t ≐ ap2 (sumF χm) q t) :
    Γ ⊢[PRAAx] le (two * ap2 (sumF χm) q t) q :=
  le_congr ((sum_add χp χm q t).eqTrans ((congrAdd hc (.eqRefl _)).eqTrans (by ipra_ring)))
    (Common.mul_one_right _)
    (sum_le_uniform_bound (addBody χp χm) (N := q) (L := one) (x := t) (by simpa [Syn.shift, inst2_addBody] using hb))

/-- Compare a half-period count with the period length and the original two-period allowance. -/
theorem period_count_le_modulus {B q : PTm k} (h : Γ ⊢[PRAAx] le (two * B) q) :
    Γ ⊢[PRAAx] le B q := by ipra_le sl h + 𝔞 B

theorem period_count_le_budget {B q : PTm k} (h : Γ ⊢[PRAAx] le (two * B) q) :
    Γ ⊢[PRAAx] le B (two * q) := by ipra_le sl (period_count_le_modulus h) + 𝔞 q

/-- Equal period sums bound the absolute difference over every interval.
This estimate alone does not require a pointwise bound. -/
theorem per_window_le_count (f g : PTm 2) (s x q t : PTm k)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q))
    (hc : Γ ⊢[PRAAx] ap2 (sumF f) q t ≐ ap2 (sumF g) q t) :
    Γ ⊢[PRAAx] le (absd (perWindow f s x q t) (perWindow g s x q t)) (ap2 (sumF g) q t) := by
  have small := le_of_lt (Multiplicative.rem_lt' hq x)
  have part (a : PTm 2) : Γ ⊢[PRAAx] le (perWindow a s (rem x q) q t) (ap2 (sumF a) q t) := by
    refine le_congr (.eqRefl _) (per_window_whole a s q t hq) ?_
    exact le_of_eq_add ((congrAp2 (sumF (offB (perB a))) (eq_add_of_le small) (.eqRefl _)).eqTrans
      (sum_split (offB (perB a)) _ _ _))
  refine le_congr (per_window_reduce f g s x q t hq hc).eqSymm (.eqRefl _) ?_
  exact absd_le (le_trans (le_congr (.eqRefl _) hc (part f)) (le_add_left _ _))
    (le_trans (part g) (le_add_left _ _))

/-- The common period count bounds every signed prefix and is at most half the modulus. -/
theorem real_char_prefix_budget (χp χm : PTm 2) {q t : PTm k}
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q))
    (hb : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift q) ⟶
      le (inst2 χp (var 0) (Syn.shift t) + inst2 χm (var 0) (Syn.shift t)) one))
    (hc : Γ ⊢[PRAAx] ap2 (sumF χp) q t ≐ ap2 (sumF χm) q t) (x : PTm k) :
    let B := ap2 (sumF χm) q t
    Γ ⊢[PRAAx] le (absd (ap2 (sumF (perB χp)) x (pairT q t)) (ap2 (sumF (perB χm)) x (pairT q t))) B ⋏
      le (two * B) q :=
  .andI (le_congr (cps_absd_congr (per_window_zero χp x q t) (per_window_zero χm x q t))
    (.eqRefl _) (per_window_le_count χp χm zero x q t hq hc)) (real_char_count_bound χp χm hb hc)

/-- The same budget for a prefix starting at the first positive argument. -/
theorem real_char_shifted_prefix_budget (χp χm : PTm 2) {q t : PTm k}
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q))
    (hb : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift q) ⟶
      le (inst2 χp (var 0) (Syn.shift t) + inst2 χm (var 0) (Syn.shift t)) one))
    (hc : Γ ⊢[PRAAx] ap2 (sumF χp) q t ≐ ap2 (sumF χm) q t)
    (x : PTm k) :
    let B := ap2 (sumF χm) q t
    Γ ⊢[PRAAx] le
      (absd (ap2 (sumF (shiftBody (perB χp))) x (pairT q t))
        (ap2 (sumF (shiftBody (perB χm))) x (pairT q t))) B ⋏
      le (two * B) q :=
  .andI (le_congr (cps_absd_congr (per_window_one χp x q t) (per_window_one χm x q t))
    (.eqRefl _) (per_window_le_count χp χm one x q t hq hc)) (real_char_count_bound χp χm hb hc)

/-- For a real character modulo `q ≥ 1` with parts of equal period sums,
`|Σ_{n<x} χp(n mod q, t) − Σ_{n<x} χm(n mod q, t)| ≤ q` for every `x`. -/
theorem char_partial_le (χp χm : PTm 2) {q t : PTm k} (hq : Γ ⊢[PRAAx] q ≐ succ (pred q))
    (hb : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift q) ⟶
      le (inst2 χp (var 0) (Syn.shift t) + inst2 χm (var 0) (Syn.shift t)) (succ zero)))
    (hm : Γ ⊢[PRAAx] ap2 (sumF χp) q t ≐ ap2 (sumF χm) q t) (x : PTm k) :
    Γ ⊢[PRAAx] le (absd (ap2 (sumF (perB χp)) x (pairT q t)) (ap2 (sumF (perB χm)) x (pairT q t))) q := by
  have h := real_char_prefix_budget χp χm hq hb hm x
  exact le_trans h.andE₁ (period_count_le_modulus h.andE₂)

/-! ## Distances between suffixes -/

theorem cps_add_rotate (a w b : PTm k) : Γ ⊢[PRAAx] (a + w) + b ≐ w + (a + b) :=
  (congrAdd (add_comm a w) (.eqRefl b)).eqTrans (add_assoc w a b)

/-- The signed distance of two suffixes is the distance of the crossed prefix sums. -/
theorem cps_absd_cut {a b w v A B : PTm k} (eA : Γ ⊢[PRAAx] A ≐ a + w) (eB : Γ ⊢[PRAAx] B ≐ b + v) :
    Γ ⊢[PRAAx] absd (A + b) (B + a) ≐ absd w v := by
  have e₁ := (congrAdd eA (.eqRefl b)).eqTrans (cps_add_rotate a w b)
  have e₂ := (congrAdd eB (.eqRefl a)).eqTrans
    ((cps_add_rotate b v a).eqTrans (congrAdd (.eqRefl v) (add_comm b a)))
  exact (cps_absd_congr e₁ e₂).eqTrans (absd_shift_eq w v (a + b))

/-- `A = a + w`, `B = b + v`, `|A − B| ≤ c` and `|a − b| ≤ c` give `|w − v| ≤ 2c`. -/
theorem cps_absd_window {a b w v A B c : PTm k} (eA : Γ ⊢[PRAAx] A ≐ a + w) (eB : Γ ⊢[PRAAx] B ≐ b + v)
    (hA : Γ ⊢[PRAAx] le (absd A B) c) (ha : Γ ⊢[PRAAx] le (absd a b) c) :
    Γ ⊢[PRAAx] le (absd w v) (two * c) := by
  have h := Common.add_le_add hA (le_congr (AbsDiff.absd_symm a b) (.eqRefl _) ha)
  exact le_congr (cps_absd_cut eA eB) (by ipra_ring) (le_trans (AbsDiff.absd_add A b B a) h)

/-- Every window of a mean-zero real character modulo `q ≥ 1` is bounded by `2q`:
`|Σ_{n<x} χp((s + n) mod q, t) − Σ_{n<x} χm((s + n) mod q, t)| ≤ 2q` (the window read through `offPer_at`). -/
theorem char_window_le (χp χm : PTm 2) {q t : PTm k} (hq : Γ ⊢[PRAAx] q ≐ succ (pred q))
    (hb : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift q) ⟶
      le (inst2 χp (var 0) (Syn.shift t) + inst2 χm (var 0) (Syn.shift t)) (succ zero)))
    (hm : Γ ⊢[PRAAx] ap2 (sumF χp) q t ≐ ap2 (sumF χm) q t) (s x : PTm k) :
    Γ ⊢[PRAAx] le (absd (ap2 (sumF (offB (perB χp))) x (pairT s (pairT q t)))
      (ap2 (sumF (offB (perB χm))) x (pairT s (pairT q t)))) (two * q) :=
  le_trans (per_window_le_count χp χm s x q t hq hm) (period_count_le_budget (real_char_count_bound χp χm hb hm))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
