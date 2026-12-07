import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Mobius.MertensRecursion
import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.RewriteTactics

/-!
# The floor recurrence determines the Mertens function

Packet: `analytic-number-theory/mertens-ipra`, `identities.tex`, `thm:floor-recurrence`:

  "For `N ≥ 1`, `∑_{a=1}^{N} M(q_N(a)) = 1` … The recursion, together with `M(0) = 0`, uniquely determines `M`."
  Proof: "If two candidate tables obey the same equations through `N`, induction on the Boolean predicate that
  all entries through `t` agree gives equality through `N`."

A candidate table is a pair of bodies `g = g⁺ − g⁻` with natural values (as `M = M⁺ − M⁻` in `MobiusFloor`). The
recurrence at `s` is the equation `∑_{a ≤ s} [a ≥ 1] g⁺(⌊s/a⌋) = [s ≥ 1] + ∑_{a ≤ s} [a ≥ 1] g⁻(⌊s/a⌋)`, and "the
recurrence holds for all `s ≤ X`" is the quantifier-free equation `∑_{s ≤ X} err(s) = 0` (`errB`).

* `rowB`, `Sg`: the rows `[a ≥ 1] g(⌊s/a⌋)` and their sums;
* `split_two`: `∑_{a ≤ t} f(a) = f(0) + f(1) + ∑_{k < t − 1} f(2 + k)` for `t ≥ 1`; `sum_cross`: two sums against two
  sums, termwise;
* `tail_pt`: for `a = 2 + k ≤ t` the quotient `u = ⌊t/a⌋` has `1 ≤ u < t`, where the tables agree;
* `point`: if the tables agree below `t`, they agree at `t` (`1 ≤ t ≤ X`);
* `W_zero`: the count of disagreements below any `t` vanishes, by induction on `t` in the given context;
* **`mertens_unique`**: if `g` satisfies the recurrence for all `s ≤ X`, then `g⁺(t) + M⁻(t) = g⁻(t) + M⁺(t)`
  for `1 ≤ t ≤ X`, that is `g(t) = M(t)`;
* `mertens_err`: the Mertens function itself satisfies the hypothesis (`MobiusFloor.mertens_floor`).

The entry at `0` does not occur in any recurrence (`⌊s/a⌋ ≥ 1` for `1 ≤ a ≤ s`), so the condition `M(0) = 0` only
fixes that entry and is not needed for `t ≥ 1`.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.MertensUnique

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.ConvSummatory (Bs bS)
open LeanProofs.IPRA.AnalyticNumberTheory.MobiusFloor (MP MN GB GPB GNB inst2_GB inst2_GPB inst2_GNB mertens_floor)
open LeanProofs.IPRA.AnalyticNumberTheory.MertensRecursion (peel_head gP_zero gN_zero gP_one gN_one mertens_recursion)
open LeanProofs.IPRA.AnalyticNumberTheory.FactorialLambda (sB inst2_sB)
open LeanProofs.IPRA.PairedSum (mixB mix_at sum_mix)
open LeanProofs.IPRA.Combinatorics.Stirling (gle gle_of_le gle_above)
open LeanProofs.IPRA.Signum (sg sg_zero sg_succ)

variable {n : ℕ} {Γ : List (Fm PTm n)}

local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk _ t)

/-! ## Rows of a table -/

/-- `[a ≥ 1] g(⌊s/a⌋, y)`, over `0 = a`, `1 = ⟨s, y⟩`. -/
def rowB (g : PTm 2) : PTm 2 := sg (var 0) * Syn.subst ![quo (fstT (var 1)) (var 0), sndT (var 1)] g

theorem inst2_rowB (g : PTm 2) (a z : PTm n) :
    inst2 (rowB g) a z = sg a * inst2 g (quo (fstT z) a) (sndT z) := by
  simp only [inst2, rowB, PTm.subst_mul, Syn.subst_subst]
  congr 1
  · simp
  · congr 1; funext j; fin_cases j <;> simp

theorem row_at (g : PTm 2) (a s y : PTm n) :
    Γ ⊢[PRAAx] inst2 (rowB g) a (pairT s y) ≐ sg a * inst2 g (quo s a) y := by
  rw [inst2_rowB]
  ipra_congr! with [fst_pair s y, snd_pair s y]

/-- `∑_{a ≤ s} [a ≥ 1] g(⌊s/a⌋, y)`. -/
abbrev Sg (g : PTm 2) (s y : PTm n) : PTm n := ap2 (sumF (rowB g)) (succ s) (pairT s y)

/-- `M⁺` and `M⁻` as tables, over `0 = t`. -/
private abbrev mB (b : PTm 2) : PTm 2 := ap2 (sumF (bS b)) (var 0) zero

abbrev mPB : PTm 2 := ap2 (sumF (bS aPB)) (var 0) zero
abbrev mNB : PTm 2 := ap2 (sumF (bS aNB)) (var 0) zero

theorem inst2_mP (t y : PTm n) : inst2 mPB t y = MP t := by simp [inst2]
theorem inst2_mN (t y : PTm n) : inst2 mNB t y = MN t := by simp [inst2]

/-! ## Splitting and comparing sums -/

theorem two_add' (P : PTm n) : Γ ⊢[PRAAx] succ (succ P) ≐ two + P := by ipra_ring

theorem split_alg {S S2 S1 S0 T f0 f1 : PTm n} (s : Γ ⊢[PRAAx] S ≐ S2 + T) (h2 : Γ ⊢[PRAAx] S2 ≐ S1 + f1)
    (h1 : Γ ⊢[PRAAx] S1 ≐ S0 + f0) (h0 : Γ ⊢[PRAAx] S0 ≐ zero) : Γ ⊢[PRAAx] S ≐ f0 + f1 + T := by
  ipra_lc natEq s + natEq h2 + natEq h1 + natEq h0

/-- `∑_{a ≤ t} f(a) = f(0) + f(1) + ∑_{k < t − 1} f(2 + k)` for `t ≥ 1`. -/
alias split_two := peel_head

/-- The term of the tail: `f(2 + k, x)`. -/
theorem off_two (f : PTm 2) (k x : PTm n) :
    Γ ⊢[PRAAx] inst2 (offB f) k (pairT two x) ≐ inst2 f (two + k) x :=
  inst2_offB_pair f k two x

/-- Termwise `f₁ + f₂ = f₃ + f₄` gives `∑ f₁ + ∑ f₂ = ∑ f₃ + ∑ f₄`. -/
theorem sum_cross (f1 f2 f3 f4 : PTm 2) {N x1 x2 x3 x4 : PTm n}
    (hp : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      (inst2 f1 (var 0) (Syn.shift x1) + inst2 f2 (var 0) (Syn.shift x2) ≐
        inst2 f3 (var 0) (Syn.shift x3) + inst2 f4 (var 0) (Syn.shift x4)))) :
    Γ ⊢[PRAAx] ap2 (sumF f1) N x1 + ap2 (sumF f2) N x2 ≐ ap2 (sumF f3) N x3 + ap2 (sumF f4) N x4 := by
  refine (sum_mix f1 f2 N x1 x2).eqSymm.eqTrans (Prf.eqTrans ?_ (sum_mix f3 f4 N x3 x4))
  ipra_sum_congr [hlt] with [hp]
  refine (mix_at _ _ _ _ _).eqTrans (Prf.eqTrans ?_ (mix_at _ _ _ _ _).eqSymm)
  ipra_elim hp at (var 0) with [hlt] using [Syn.subst_subst, Syn.up_succ, Syn.subst_inst_shift]

/-! ## The hypothesis and the count of disagreements -/

/-- The error of the recurrence at `s`: `1 ∸ [∑_{a ≤ s} g⁺(⌊s/a⌋) = [s ≥ 1] + ∑_{a ≤ s} g⁻(⌊s/a⌋)]`, over `0 = s`,
`1 = y`. -/
def errB (gP gN : PTm 2) : PTm 2 :=
  monus one (eqb (ap2 (sumF (rowB gP)) (succ (var 0)) (pairT (var 0) (var 1)))
    (sg (var 0) + ap2 (sumF (rowB gN)) (succ (var 0)) (pairT (var 0) (var 1))))

theorem inst2_err (gP gN : PTm 2) (s y : PTm n) :
    inst2 (errB gP gN) s y = monus one (eqb (Sg gP s y) (sg s + Sg gN s y)) := by
  simp [inst2, errB]

/-- The disagreement at `s`: `[s ≥ 1][s ≤ X] (1 ∸ [g⁺(s) + M⁻(s) = g⁻(s) + M⁺(s)])`, over `0 = s`, `1 = ⟨X, y⟩`. -/
def vB (gP gN : PTm 2) : PTm 2 :=
  sg (var 0) * (gle (var 0) (fstT (var 1)) * monus one (eqb (sB gP + mNB) (sB gN + mPB)))

theorem inst2_v (gP gN : PTm 2) (s Y : PTm n) :
    inst2 (vB gP gN) s Y = sg s * (gle s (fstT Y) *
      monus one (eqb (inst2 gP s (sndT Y) + MN s) (inst2 gN s (sndT Y) + MP s))) := by
  have e : inst2 (vB gP gN) s Y = sg s * (gle s (fstT Y) *
      monus one (eqb (inst2 (sB gP) s Y + MN s) (inst2 (sB gN) s Y + MP s))) := by
    simp [inst2, vB]
  rw [e, inst2_sB, inst2_sB]

theorem v_at (gP gN : PTm 2) (s X y : PTm n) :
    Γ ⊢[PRAAx] inst2 (vB gP gN) s (pairT X y) ≐
      sg s * (gle s X * monus one (eqb (inst2 gP s y + MN s) (inst2 gN s y + MP s))) := by
  rw [inst2_v]
  ipra_congr! with [fst_pair X y, snd_pair X y]

/-! ## The quotients `⌊t/a⌋` for `2 ≤ a ≤ t` -/

theorem a_le {t P k : PTm n} (ht : Γ ⊢[PRAAx] t ≐ succ P) (hk : Γ ⊢[PRAAx] lt k P) :
    Γ ⊢[PRAAx] le (two + k) t := by
  have x := natEq ht
  ipra_le sl hk with x

theorem lt_of_two {t a u : PTm n} (h1 : Γ ⊢[PRAAx] le (a * u) t) (ha : Γ ⊢[PRAAx] le two a)
    (hu : Γ ⊢[PRAAx] le one u) : Γ ⊢[PRAAx] lt u t := by
  ipra_le sl h1 + sl ha * 𝔞 u + sl hu

theorem two_add_pos (k : PTm n) : Γ ⊢[PRAAx] two + k ≐ succ (pred (two + k)) :=
  AnalyticNumberTheory.Primes.eq_succ_pred (y := succ k) (by ipra_ring)

alias mul_one_r := Common.mul_one_right

theorem bits0 {s b V : PTm n} (hs : Γ ⊢[PRAAx] s ≐ one) (hb : Γ ⊢[PRAAx] b ≐ one)
    (h : Γ ⊢[PRAAx] s * (b * V) ≐ zero) : Γ ⊢[PRAAx] V ≐ zero := by
  ipra_lc natEq h - 𝔞 (b * V) * natEq hs - 𝔞 V * natEq hb

theorem scale_eq {s A B C D : PTm n} (h : Γ ⊢[PRAAx] A + B ≐ C + D) :
    Γ ⊢[PRAAx] s * A + s * B ≐ s * C + s * D := by
  ipra_lc 𝔞 s * natEq h

/-- `[u ≥ 1] = 1` for `u ≥ 1`. -/
alias sg_of_one_le := Common.sg_of_one_le

/-- The tables agree at `u = ⌊t/(2 + k)⌋` when they agree below `t` (`k < t − 1`, `t ≤ X`). -/
theorem agree_quo (gP gN : PTm 2) {X y t k : PTm n}
    (hW : Γ ⊢[PRAAx] ap2 (sumF (vB gP gN)) t (pairT X y) ≐ zero) (ht : Γ ⊢[PRAAx] t ≐ succ (pred t))
    (htX : Γ ⊢[PRAAx] le t X) (hk : Γ ⊢[PRAAx] lt k (pred t)) :
    Γ ⊢[PRAAx] inst2 gP (quo t (two + k)) y + MN (quo t (two + k)) ≐
      inst2 gN (quo t (two + k)) y + MP (quo t (two + k)) := by
  have apos := two_add_pos (Γ := Γ) k
  have hat : Γ ⊢[PRAAx] le (two + k) t := a_le ht hk
  have u1 : Γ ⊢[PRAAx] le one (quo t (two + k)) :=
    le_quo_of_mul_le apos (le_congr (mul_one_r _).eqSymm (.eqRefl _) hat)
  have ult := lt_of_two (Division.mul_quo_le apos) (le_add_right two k) u1
  have uX : Γ ⊢[PRAAx] le (quo t (two + k)) X := le_trans (le_trans (le_succ_self _) ult) htX
  have z := (v_at gP gN (quo t (two + k)) X y).eqSymm.eqTrans (sum_zero_elim (vB gP gN) hW ult)
  exact eq_of_viol (bits0 (sg_of_one_le u1) (gle_of_le uX) z)

/-- The term `2 + k` of the four tails. -/
theorem tail_pt (gP gN : PTm 2) {X y t k : PTm n}
    (hW : Γ ⊢[PRAAx] ap2 (sumF (vB gP gN)) t (pairT X y) ≐ zero) (ht : Γ ⊢[PRAAx] t ≐ succ (pred t))
    (htX : Γ ⊢[PRAAx] le t X) (hk : Γ ⊢[PRAAx] lt k (pred t)) :
    Γ ⊢[PRAAx] inst2 (offB (rowB gP)) k (pairT two (pairT t y)) + inst2 (offB GNB) k (pairT two t) ≐
      inst2 (offB (rowB gN)) k (pairT two (pairT t y)) + inst2 (offB GPB) k (pairT two t) := by
  have eP := (off_two (Γ := Γ) (rowB gP) k (pairT t y)).eqTrans (row_at gP _ _ _)
  have eN := (off_two (Γ := Γ) (rowB gN) k (pairT t y)).eqTrans (row_at gN _ _ _)
  have eMP : Γ ⊢[PRAAx] inst2 (offB GPB) k (pairT two t) ≐ sg (two + k) * MP (quo t (two + k)) := by
    simpa [inst2_GPB] using off_two (Γ := Γ) GPB k t
  have eMN : Γ ⊢[PRAAx] inst2 (offB GNB) k (pairT two t) ≐ sg (two + k) * MN (quo t (two + k)) := by
    simpa [inst2_GNB] using off_two (Γ := Γ) GNB k t
  ipra_rw! [eP, eN, eMP, eMN, scale_eq (agree_quo gP gN hW ht htX hk)]

/-! ## The step -/

private theorem cancel_recurrence_tails {gp gn mp mn TgP TgN TMP TMN s : PTm n}
    (g : Γ ⊢[PRAAx] gp + TgP ≐ s + (gn + TgN)) (m : Γ ⊢[PRAAx] mp + TMP ≐ s + (mn + TMN))
    (tails : Γ ⊢[PRAAx] TgP + TMN ≐ TgN + TMP) : Γ ⊢[PRAAx] gp + mn ≐ gn + mp := by
  ipra_lc natEq g - natEq m - natEq tails

theorem fin_alg {SgP SgN SMP SMN TgP TgN TMP TMN gp gn mp mn s : PTm n}
    (e1 : Γ ⊢[PRAAx] SgP ≐ zero + gp + TgP) (e2 : Γ ⊢[PRAAx] SgN ≐ zero + gn + TgN)
    (e3 : Γ ⊢[PRAAx] SMP ≐ zero + mp + TMP) (e4 : Γ ⊢[PRAAx] SMN ≐ zero + mn + TMN)
    (eR : Γ ⊢[PRAAx] SgP ≐ s + SgN) (eM : Γ ⊢[PRAAx] SMP ≐ s + SMN)
    (eT : Γ ⊢[PRAAx] TgP + TMN ≐ TgN + TMP) : Γ ⊢[PRAAx] gp + mn ≐ gn + mp := by
  ipra_lc natEq eR - natEq eM - natEq eT - natEq e1 + natEq e2 + natEq e3 - natEq e4

theorem row_zero (g : PTm 2) (s y : PTm n) : Γ ⊢[PRAAx] inst2 (rowB g) zero (pairT s y) ≐ zero :=
  (row_at g zero s y).eqTrans (zero_mul_l sg_zero _)

theorem row_one (g : PTm 2) (s y : PTm n) : Γ ⊢[PRAAx] inst2 (rowB g) one (pairT s y) ≐ inst2 g s y := by
  ipra_rw! [row_at g one s y, sg_succ zero, AnalyticNumberTheory.RSA.quo_one s]

theorem G_zero (t : PTm n) : Γ ⊢[PRAAx] inst2 GPB zero t ≐ zero ⋏ (inst2 GNB zero t ≐ zero) :=
  .andI (gP_zero t) (gN_zero t)

theorem G_one (t : PTm n) : Γ ⊢[PRAAx] inst2 GPB one t ≐ MP t ⋏ (inst2 GNB one t ≐ MN t) :=
  .andI (gP_one t) (gN_one t)

private theorem split_two_at (f : PTm 2) {t x f₁ : PTm n} (ht : Γ ⊢[PRAAx] t ≐ succ (pred t))
    (h₀ : Γ ⊢[PRAAx] inst2 f zero x ≐ zero) (h₁ : Γ ⊢[PRAAx] inst2 f one x ≐ f₁) :
    Γ ⊢[PRAAx] ap2 (sumF f) (succ t) x ≐
      f₁ + ap2 (sumF (offB f)) (pred t) (pairT two x) := by
  ipra_rw! [split_two f ht, h₀, h₁]

/-- If the tables agree below `t`, they agree at `t`, for `1 ≤ t ≤ X`. -/
theorem point (gP gN : PTm 2) {X y t : PTm n}
    (hE : Γ ⊢[PRAAx] ap2 (sumF (errB gP gN)) (succ X) y ≐ zero)
    (hW : Γ ⊢[PRAAx] ap2 (sumF (vB gP gN)) t (pairT X y) ≐ zero) (ht : Γ ⊢[PRAAx] t ≐ succ (pred t))
    (htX : Γ ⊢[PRAAx] le t X) : Γ ⊢[PRAAx] inst2 gP t y + MN t ≐ inst2 gN t y + MP t := by
  have ltX : Γ ⊢[PRAAx] lt t (succ X) := Order.succ_le_succ htX
  have zE := sum_zero_elim (errB gP gN) hE ltX
  rw [inst2_err] at zE
  have eR : Γ ⊢[PRAAx] Sg gP t y ≐ sg t + Sg gN t y := eq_of_viol zE
  have e1 := split_two_at (rowB gP) ht (row_zero gP t y) (row_one gP t y)
  have e2 := split_two_at (rowB gN) ht (row_zero gN t y) (row_one gN t y)
  have recurrence := e1.eqSymm.eqTrans (eR.eqTrans (congrAdd ((congrSg ht).eqTrans (sg_succ _)) e2))
  have eT : Γ ⊢[PRAAx] ap2 (sumF (offB (rowB gP))) (pred t) (pairT two (pairT t y)) +
        ap2 (sumF (offB GNB)) (pred t) (pairT two t) ≐
      ap2 (sumF (offB (rowB gN))) (pred t) (pairT two (pairT t y)) +
        ap2 (sumF (offB GPB)) (pred t) (pairT two t) := by
    refine sum_cross (offB (rowB gP)) (offB GNB) (offB (rowB gN)) (offB GPB) ?_
    ipra_enter [hk] with [hW, ht, htX]
    exact tail_pt gP gN hW ht htX hk
  exact cancel_recurrence_tails recurrence (mertens_recursion ht) eT

/-- The disagreement at `t` vanishes when all disagreements below `t` do. -/
theorem v_step (gP gN : PTm 2) {X y t : PTm n}
    (hE : Γ ⊢[PRAAx] ap2 (sumF (errB gP gN)) (succ X) y ≐ zero)
    (hW : Γ ⊢[PRAAx] ap2 (sumF (vB gP gN)) t (pairT X y) ≐ zero) :
    Γ ⊢[PRAAx] inst2 (vB gP gN) t (pairT X y) ≐ zero := by
  refine (v_at gP gN t X y).eqTrans ?_
  ipra_cases (zero_or_succ t) as [ht0, hts] with [hE, hW]
  · exact zero_mul_l ((congrSg ht0).eqTrans sg_zero) _
  · ipra_cases (lt_or_le X t) as [hlt, hle] with [hE, hW, hts]
    · exact mul_eq_zero_of_right (zero_mul_l (gle_above hlt) _)
    · exact mul_eq_zero_of_right (mul_eq_zero_of_right (viol_of_eq (point gP gN hE hW hts hle)))

/-! ## The induction -/

/-- No disagreement below `t`, for every `t`. -/
theorem W_zero (gP gN : PTm 2) {X y : PTm n}
    (hE : Γ ⊢[PRAAx] ap2 (sumF (errB gP gN)) (succ X) y ≐ zero) (t : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF (vB gP gN)) t (pairT X y) ≐ zero := by
  ipra_induct t
  · exact sum_zero _ _
  · ipra_step [ih] with [hE]
    exact (sum_succ' _ _ _).eqTrans ((congrAdd ih (v_step gP gN hE ih)).eqTrans (add_zero _))

/-- **`thm:floor-recurrence`, uniqueness**: a table `g = g⁺ − g⁻` that satisfies the floor recurrence for all
`s ≤ X` agrees with the Mertens function on `1 ≤ t ≤ X`: `g⁺(t) + M⁻(t) = g⁻(t) + M⁺(t)`. -/
theorem mertens_unique (gP gN : PTm 2) {X y t : PTm n}
    (hE : Γ ⊢[PRAAx] ap2 (sumF (errB gP gN)) (succ X) y ≐ zero) (ht : Γ ⊢[PRAAx] t ≐ succ (pred t))
    (htX : Γ ⊢[PRAAx] le t X) : Γ ⊢[PRAAx] inst2 gP t y + MN t ≐ inst2 gN t y + MP t :=
  point gP gN hE (W_zero gP gN hE t) ht htX

/-! ## The Mertens function satisfies the hypothesis -/

private theorem Sg_m (b : PTm 2) (s y : PTm n) :
    Γ ⊢[PRAAx] Sg (mB b) s y ≐ ap2 (sumF (GB b)) (succ s) s := by
  ipra_sum_congr
  rw [inst2_GB]
  simpa [inst2, mB] using row_at (mB b) (var 0) _ _

theorem Sg_mP (s y : PTm n) : Γ ⊢[PRAAx] Sg mPB s y ≐ ap2 (sumF GPB) (succ s) s :=
  Sg_m aPB s y

theorem Sg_mN (s y : PTm n) : Γ ⊢[PRAAx] Sg mNB s y ≐ ap2 (sumF GNB) (succ s) s :=
  Sg_m aNB s y

/-- The Mertens function satisfies the floor recurrence at every `s ≤ X`. -/
theorem mertens_err (X y : PTm n) : Γ ⊢[PRAAx] ap2 (sumF (errB mPB mNB)) (succ X) y ≐ zero := by
  ipra_sum_zero
  rw [inst2_err]
  exact viol_of_eq ((Sg_mP _ _).eqTrans ((mertens_floor _).eqTrans (congrAdd (.eqRefl _) (Sg_mN _ _).eqSymm)))

end LeanProofs.IPRA.AnalyticNumberTheory.MertensUnique
