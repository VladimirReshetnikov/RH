import IPRADerivations.Core.BinderTactics
import IPRADerivations.Probability.MedianSorted
import IPRADerivations.Foundations.BoundedReflection
import IPRADerivations.Core.OrderCertificates
import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.RewriteTactics
import IPRADerivations.Core.OrderTactics

/-!
# The finite-sample replacement breakdown of the median

Packet: `probability/median_ipra_constructive_proofs`, Theorem `thm:breakdown`, in the
division-free balance form of `MedianCounts` (`t` is a balance median of data `y` of length `N`
when `2B(t) ≤ N` and `2A(t) ≤ N`).

A contamination `z` of the data `x` replaces at most `r` coordinates: the mismatch count
`D = #{i < N : z_i ≠ x_i}` is at most `r`.

* `below_cmp`, `above_cmp`: `B_x(t) ≤ B_z(t) + D` and `A_x(t) ≤ A_z(t) + D` (each changed coordinate
  moves one bit);
* `bounded` (fewer than half replaced): if `2r < N`, every balance median `t` of `z` lies between
  bounds `m ≤ x_i ≤ M` of the original data, whatever the replacement values;
* `zB`: replacing the first `s` coordinates by `H`, with `#{i : z_i ≠ x_i} ≤ s` (`rep_count`);
* `driven_med` (half replaced): if `N ≤ 2s` and `x_i ≤ H`, then `H` itself is a balance median of
  `z`, so the median set reaches every `H`; `driven_above`: if `N < 2s`, every balance median of
  `z` is at least `H`.

So `⌈N/2⌉`, the least `s` with `N ≤ 2s`, is the minimal number of replacements that can drive the
median without bound, and the breakdown fraction is `⌈N/2⌉ / N`.
-/

set_option linter.unusedSimpArgs false

namespace LeanProofs.IPRA.Probability.MedianBreakdown

open_ipra
open LeanProofs.IPRA.Algebra.CubeRootTwo (sg)
open LeanProofs.IPRA.AnalyticNumberTheory.Totatives (sg_lt sg_le)
open LeanProofs.IPRA.AnalyticNumberTheory.EulerDomination (sg_le_one)
open LeanProofs.IPRA.Probability.Expectation (le_zero_of)
open LeanProofs.IPRA.Probability.MedianCounts (belowB aboveB Bc Ac below_pt above_pt isMed congrSg subst_data)
open LeanProofs.IPRA.Probability.MedianSorted (geB inst2_geB count_ge le_shift)
open LeanProofs.IPRA.Combinatorics.LegendreFact (ltB inst2_ltB count_lt)
open LeanProofs.IPRA.AnalyticNumberTheory.TotientCorollaries (eqb_le_one)
open LeanProofs.IPRA.Foundations.BoundedReflection (eqb_cases eq_of_eqb)

variable {n : ℕ} {Γ : List (Fm PTm n)}

local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk _ t)

theorem subst_dataG (i z : PTm n) (g f : PTm 2) :
    Syn.subst ![i, z] (Syn.subst ![var 0, g] f) = inst2 f i (Syn.subst ![i, z] g) := by
  unfold inst2
  rw [Syn.subst_subst]; congr 1; funext k; fin_cases k <;> simp

theorem lt_shift {a b : PTm n} (h : Γ ⊢[PRAAx] lt a b) : Γ.map Fm.shift ⊢[PRAAx] lt (Syn.shift a) (Syn.shift b) :=
  LeanProofs.IPRA.Order.shift_lt h

theorem monus_one_le (e : PTm n) (h : Γ ⊢[PRAAx] le e one) : Γ ⊢[PRAAx] le (monus one e) one :=
  le_of_eq_add (d := e) ((eq_add_of_le h).eqTrans (add_comm _ _))

/-! ## One changed coordinate moves one bit -/

theorem bit_cmp_below (x z t : PTm n) :
    Γ ⊢[PRAAx] le (sg (monus t x)) (sg (monus t z) + monus one (eqb z x)) := by
  ipra_cases eq_or_ne z x as hz
  · ipra_rw [Common.eqb_compl_zero_of_eq hz, ← hz]; ipra_le!
  · ipra_rw [Common.eqb_compl_one_of_ne hz]; ipra_le! with [sg_le_one (monus t x)]

theorem bit_cmp_above (x z t : PTm n) :
    Γ ⊢[PRAAx] le (sg (monus x t)) (sg (monus z t) + monus one (eqb z x)) := by
  ipra_cases eq_or_ne z x as hz
  · ipra_rw [Common.eqb_compl_zero_of_eq hz, ← hz]; ipra_le!
  · ipra_rw [Common.eqb_compl_one_of_ne hz]; ipra_le! with [sg_le_one (monus x t)]

section Compare

variable (X Z : PTm 2)

/-- `[z_i ≠ x_i]`, over `0 = i`, `1 = ⟨q, p⟩` (`z` read at `q`, `x` at `p`). -/
def dB : PTm 2 := monus one (eqb (Syn.subst ![var 0, fstT (var 1)] Z) (Syn.subst ![var 0, sndT (var 1)] X))

/-- The mismatch count `D = #{i < N : z_i ≠ x_i}`. -/
abbrev Dc (N q p : PTm n) : PTm n := ap2 (sumF (dB X Z)) N (pairT q p)

/-- Bodies over `0 = i`, `1 = ⟨t, ⟨q, p⟩⟩`. -/
def bZ : PTm 2 := sg (monus (fstT (var 1)) (Syn.subst ![var 0, fstT (sndT (var 1))] Z))
def aZ : PTm 2 := sg (monus (Syn.subst ![var 0, fstT (sndT (var 1))] Z) (fstT (var 1)))
def dT : PTm 2 :=
  monus one (eqb (Syn.subst ![var 0, fstT (sndT (var 1))] Z) (Syn.subst ![var 0, sndT (sndT (var 1))] X))

theorem dB_eq (i P : PTm n) :
    inst2 (dB X Z) i P = monus one (eqb (inst2 Z i (fstT P)) (inst2 X i (sndT P))) := by
  simp [inst2, dB, subst_dataG]

theorem bZ_eq (i P : PTm n) : inst2 (bZ Z) i P = sg (monus (fstT P) (inst2 Z i (fstT (sndT P)))) := by
  simp [inst2, bZ, subst_dataG]

theorem aZ_eq (i P : PTm n) : inst2 (aZ Z) i P = sg (monus (inst2 Z i (fstT (sndT P))) (fstT P)) := by
  simp [inst2, aZ, subst_dataG]

theorem dT_eq (i P : PTm n) :
    inst2 (dT X Z) i P = monus one (eqb (inst2 Z i (fstT (sndT P))) (inst2 X i (sndT (sndT P)))) := by
  simp [inst2, dT, subst_dataG]

theorem dB_at (i q p : PTm n) :
    Γ ⊢[PRAAx] inst2 (dB X Z) i (pairT q p) ≐ monus one (eqb (inst2 Z i q) (inst2 X i p)) := by
  rw [dB_eq]
  exact congrMonus (.eqRefl _) (LeanProofs.IPRA.AnalyticNumberTheory.Euler.congrEqb
    (congrInst2 Z (.eqRefl _) (fst_pair _ _)) (congrInst2 X (.eqRefl _) (snd_pair _ _)))

theorem tq_parts (t q p : PTm n) :
    Γ ⊢[PRAAx] (fstT (pairT t (pairT q p)) ≐ t) ⋏ ((fstT (sndT (pairT t (pairT q p))) ≐ q) ⋏
      (sndT (sndT (pairT t (pairT q p))) ≐ p)) :=
  .andI (fst_pair _ _) (.andI (snd_pair _ _).fstE (snd_pair _ _).sndE)

theorem bZ_at (i t q p : PTm n) :
    Γ ⊢[PRAAx] inst2 (bZ Z) i (pairT t (pairT q p)) ≐ sg (monus t (inst2 Z i q)) := by
  rw [bZ_eq]
  have h := tq_parts (Γ := Γ) t q p
  exact congrSg (congrMonus h.andE₁ (congrInst2 Z (.eqRefl _) h.andE₂.andE₁))

theorem aZ_at (i t q p : PTm n) :
    Γ ⊢[PRAAx] inst2 (aZ Z) i (pairT t (pairT q p)) ≐ sg (monus (inst2 Z i q) t) := by
  rw [aZ_eq]
  have h := tq_parts (Γ := Γ) t q p
  exact congrSg (congrMonus (congrInst2 Z (.eqRefl _) h.andE₂.andE₁) h.andE₁)

theorem dT_at (i t q p : PTm n) :
    Γ ⊢[PRAAx] inst2 (dT X Z) i (pairT t (pairT q p)) ≐ monus one (eqb (inst2 Z i q) (inst2 X i p)) := by
  rw [dT_eq]
  have h := tq_parts (Γ := Γ) t q p
  exact congrMonus (.eqRefl _) (LeanProofs.IPRA.AnalyticNumberTheory.Euler.congrEqb
    (congrInst2 Z (.eqRefl _) h.andE₂.andE₁) (congrInst2 X (.eqRefl _) h.andE₂.andE₂))

theorem sum_bZ (N t q p : PTm n) : Γ ⊢[PRAAx] ap2 (sumF (bZ Z)) N (pairT t (pairT q p)) ≐ Bc Z N t q := by
  ipra_sum_congr [_hi]
  exact (bZ_at Z _ _ _ _).eqTrans (below_pt Z _ _ _).eqSymm

theorem sum_aZ (N t q p : PTm n) : Γ ⊢[PRAAx] ap2 (sumF (aZ Z)) N (pairT t (pairT q p)) ≐ Ac Z N t q := by
  ipra_sum_congr [_hi]
  exact (aZ_at Z _ _ _ _).eqTrans (above_pt Z _ _ _).eqSymm

theorem sum_dT (N t q p : PTm n) : Γ ⊢[PRAAx] ap2 (sumF (dT X Z)) N (pairT t (pairT q p)) ≐ Dc X Z N q p := by
  ipra_sum_congr [_hi]
  exact (dT_at X Z _ _ _ _).eqTrans (dB_at X Z _ _ _).eqSymm

/-- `B_x(t) ≤ B_z(t) + D`. -/
theorem below_cmp (N t q p : PTm n) : Γ ⊢[PRAAx] le (Bc X N t p) (Bc Z N t q + Dc X Z N q p) := by
  have s : Γ ⊢[PRAAx] le (Bc X N t p) (ap2 (sumF (addBody (bZ Z) (dT X Z))) N (pairT t (pairT q p))) := by
    ipra_sum_le [_hi] using [inst2_addBody]
    ipra_rw [below_pt X _ _ _, bZ_at Z _ _ _ _, dT_at X Z _ _ _ _]
    exact bit_cmp_below _ _ _
  ipra_rw [← sum_bZ Z N t q p, ← sum_dT X Z N t q p, ← sum_add (bZ Z) (dT X Z) N (pairT t (pairT q p))]
  exact s

/-- `A_x(t) ≤ A_z(t) + D`. -/
theorem above_cmp (N t q p : PTm n) : Γ ⊢[PRAAx] le (Ac X N t p) (Ac Z N t q + Dc X Z N q p) := by
  have s : Γ ⊢[PRAAx] le (Ac X N t p) (ap2 (sumF (addBody (aZ Z) (dT X Z))) N (pairT t (pairT q p))) := by
    ipra_sum_le [_hi] using [inst2_addBody]
    ipra_rw [above_pt X _ _ _, aZ_at Z _ _ _ _, dT_at X Z _ _ _ _]
    exact bit_cmp_above _ _ _
  ipra_rw [← sum_aZ Z N t q p, ← sum_dT X Z N t q p, ← sum_add (aZ Z) (dT X Z) N (pairT t (pairT q p))]
  exact s

/-! ## Fewer than half replaced: the median stays bounded -/

/-- The counting contradiction: `N ≤ C_x ≤ C_z + D`, `D ≤ r`, `2 C_z ≤ N` and `2r < N` are inconsistent. -/
theorem count_contra {N cx cz D r : PTm n} (φ : Fm PTm n) (h1 : Γ ⊢[PRAAx] le N cx) (h2 : Γ ⊢[PRAAx] le cx (cz + D))
    (h3 : Γ ⊢[PRAAx] le D r) (h4 : Γ ⊢[PRAAx] le (two * cz) N) (h5 : Γ ⊢[PRAAx] lt (two * r) N) : Γ ⊢[PRAAx] φ :=
  not_succ_le_self N φ (by ipra_le!)

/-- `thm:breakdown`, bounded half: if at most `r` coordinates of `x` are replaced (`D ≤ r`) and `2r < N`,
every balance median of the contaminated data lies in `[m, M]` for any bounds `m ≤ x_i ≤ M`. -/
theorem bounded {N t q p r m M : PTm n} (hD : Γ ⊢[PRAAx] le (Dc X Z N q p) r) (hr : Γ ⊢[PRAAx] lt (two * r) N)
    (hM : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ le (inst2 X (var 0) (Syn.shift p)) (Syn.shift M)))
    (hm : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ le (Syn.shift m) (inst2 X (var 0) (Syn.shift p))))
    (hmed : Γ ⊢[PRAAx] isMed Z N t q) : Γ ⊢[PRAAx] le m t ⋏ le t M := by
  refine .andI ?_ ?_
  · refine .orE (lt_or_le t m) ?_ Prf.hyp0
    ipra_branch ht with [hD, hr, hmed]
    refine count_contra _ ?_ (above_cmp X Z N t q p) hD hmed.andE₂ hr
    refine le_sum_of_one_le (aboveB X) ?_
    ipra_enter [hi] with [ht]
    ipra_rw [above_pt X _ _ _, sg_lt (lt_of_lt_of_le ht (hm.allOpen.wk.wk.impE hi))]
    exact le_refl _
  · refine .orE (lt_or_le M t) ?_ Prf.hyp0
    ipra_branch ht with [hD, hr, hmed]
    refine count_contra _ ?_ (below_cmp X Z N t q p) hD hmed.andE₁ hr
    refine le_sum_of_one_le (belowB X) ?_
    ipra_enter [hi] with [ht]
    ipra_rw [below_pt X _ _ _, sg_lt (lt_of_le_of_lt (hM.allOpen.wk.wk.impE hi) ht)]
    exact le_refl _

end Compare

/-! ## Half replaced: the median is driven -/

section Driven

variable (X : PTm 2)

/-- Replace the first `s` coordinates by `H`: `z_i = [i < s] H + (1 ∸ [i < s]) x_i`, over `0 = i`,
`1 = ⟨⟨s, H⟩, p⟩`. -/
def zB : PTm 2 := sg (monus (fstT (fstT (var 1))) (var 0)) * sndT (fstT (var 1)) +
  monus one (sg (monus (fstT (fstT (var 1))) (var 0))) * Syn.subst ![var 0, sndT (var 1)] X

theorem zB_eq (i P : PTm n) : inst2 (zB X) i P =
    sg (monus (fstT (fstT P)) i) * sndT (fstT P) + monus one (sg (monus (fstT (fstT P)) i)) * inst2 X i (sndT P) := by
  simp [inst2, zB, subst_data]

theorem z_lt {i s H p : PTm n} (h : Γ ⊢[PRAAx] lt i s) :
    Γ ⊢[PRAAx] inst2 (zB X) i (pairT (pairT s H) p) ≐ H := by
  rw [zB_eq]
  have g := (congrSg (congrMonus (fst_pair (pairT s H) p).fstE (.eqRefl _))).eqTrans (sg_lt h)
  ipra_rw! [g, (fst_pair (Γ := Γ) (pairT s H) p).sndE, monus_self one]

theorem z_ge {i s H p : PTm n} (h : Γ ⊢[PRAAx] le s i) :
    Γ ⊢[PRAAx] inst2 (zB X) i (pairT (pairT s H) p) ≐ inst2 X i p := by
  rw [zB_eq]
  have g := (congrSg (congrMonus (fst_pair (pairT s H) p).fstE (.eqRefl _))).eqTrans (sg_le h)
  ipra_rw! [g, monus_zero one, congrInst2 X (.eqRefl _) (snd_pair (pairT s H) p)]

/-- The replacement changes at most `s` coordinates. -/
theorem rep_count {N s H p : PTm n} (hs : Γ ⊢[PRAAx] le s N) :
    Γ ⊢[PRAAx] le (Dc X (zB X) N (pairT (pairT s H) p) p) s := by
  refine le_congr (.eqRefl _) (count_lt hs) ?_
  ipra_sum_le [_hi] using [inst2_ltB]
  ipra_rw [dB_at X (zB X) _ _ _]
  ipra_cases lt_or_le (var 0) (Syn.shift s) as hlt
  · ipra_rw [sg_lt hlt]; exact monus_one_le _ (eqb_le_one _ _)
  · exact le_zero_of ((congrMonus (.eqRefl _) (eqb_of_eq (z_ge X hlt))).eqTrans (monus_self _))

/-- `thm:breakdown`, attained (odd pattern): if more than half the coordinates are replaced by `H`
(`N < 2s`), every balance median of the contaminated data is at least `H`. -/
theorem driven_above {N s H p t : PTm n} (hs : Γ ⊢[PRAAx] le s N) (h2 : Γ ⊢[PRAAx] lt N (two * s))
    (hmed : Γ ⊢[PRAAx] isMed (zB X) N t (pairT (pairT s H) p)) : Γ ⊢[PRAAx] le H t := by
  refine .orE (lt_or_le t H) ?_ Prf.hyp0
  ipra_branch ht with [hs, h2, hmed]
  have cnt : (lt t H :: Γ) ⊢[PRAAx] le s (Ac (zB X) N t (pairT (pairT s H) p)) := by
    refine le_congr (count_lt hs) (.eqRefl _) ?_
    ipra_sum_le [_hi] with [ht] using [inst2_ltB]
    ipra_rw [above_pt (zB X) _ _ _]
    ipra_cases lt_or_le (var 0) (Syn.shift s) as hlt with [ht]
    · ipra_rw [sg_lt hlt, z_lt X (H := Syn.shift H) (p := Syn.shift p) hlt, sg_lt ht]; exact le_refl _
    · exact le_zero_of (sg_le hlt)
  exact not_succ_le_self N _ (by ipra_le! with [cnt, hmed.andE₂, h2])

/-- `thm:breakdown`, attained: if at least half the coordinates are replaced by `H` (`N ≤ 2s`) and
`H` bounds the data, then `H` itself is a balance median of the contaminated data. -/
theorem driven_med {N s H p : PTm n} (hs : Γ ⊢[PRAAx] le s N) (h2 : Γ ⊢[PRAAx] le N (two * s))
    (hH : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ le (inst2 X (var 0) (Syn.shift p)) (Syn.shift H))) :
    Γ ⊢[PRAAx] isMed (zB X) N H (pairT (pairT s H) p) := by
  have sB : Γ ⊢[PRAAx] le (Bc (zB X) N H (pairT (pairT s H) p)) (ap2 (sumF geB) N s) := by
    ipra_sum_le [_hi] using [inst2_geB]
    ipra_rw [below_pt (zB X) _ _ _]
    ipra_cases lt_or_le (var 0) (Syn.shift s) as hge
    · exact le_zero_of (sg_le (le_congr (.eqRefl _) (z_lt X hge).eqSymm (le_refl _)))
    · ipra_rw [sg_lt ((succ_monus_succ _ _).eqTrans hge)]; exact sg_le_one _
  have hA : Γ ⊢[PRAAx] Ac (zB X) N H (pairT (pairT s H) p) ≐ zero := by
    ipra_sum_zero [hi]
    refine (above_pt (zB X) _ _ _).eqTrans (sg_le ?_)
    ipra_cases lt_or_le (var 0) (Syn.shift s) as hge with [hi]
    · ipra_rw [z_lt X hge]; exact le_refl _
    · ipra_rw [z_ge X hge]; exact hH.allOpen.wk.wk.impE hi
  refine .andI ?_ (le_zero_of ((congrMul (.eqRefl _) hA).eqTrans (mul_zero _)))
  ipra_le! with [sB, h2, count_ge hs]

end Driven

end LeanProofs.IPRA.Probability.MedianBreakdown
