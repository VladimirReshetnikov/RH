import IPRADerivations.Probability.SampleMedian
import IPRADerivations.Probability.JointLotus
import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.RewriteTactics
import IPRADerivations.Core.OrderCertificates

/-!
# The trinomial count law and the exact odd-sample median mass

Packet: `probability/median_ipra_constructive_proofs`, Theorem `thm:sample-pmf`.

For two disjoint indicators `Y = [X < v]`, `Z = [X > v]` (`Y + Z ≤ 1`) on a finite law `w` over `M ≥ 1`
outcomes, put `A = ∑ w Y`, `B = ∑ w (1 − Y − Z)`, `C = ∑ w Z` and let `P_r`, `S^Y_r`, `S^Z_r` be the
product weight and the two sample counts on `M^r` outcome codes (`ProductPower`).

* `G2`: the closed form `G₂(r, i, k) = [i + k ≤ r] C(r, i) C(r − i, k) Aⁱ Cᵏ B^{r−i−k}`, i.e. the
  multinomial weight `r! / (i! k! (r − i − k)!) Aⁱ Cᵏ B^{r−i−k}`; on the edges it is the binomial form
  of `SampleMedian` (`G2_edge_i`, `G2_edge_k`), and it satisfies the trinomial Pascal recurrence
  `G₂(r+1, i+1, k+1) = B G₂(r, i+1, k+1) + A G₂(r, i, k+1) + C G₂(r, i+1, k)` with its three edge
  forms (`G2_succ_00`, `G2_succ_s0`, `G2_succ_0s`, `G2_succ_ss`);
* `F2_succ`: peeling the last observation splits `[S^Y + y = i][S^Z + z = k]` three ways
  (`eqb_split2`), so `F₂_{r+1}(i, k) = F₂_r(i, k) B + F₂_r(i−1, k) A + F₂_r(i, k−1) C`;
* `count_law2`: the trinomial count law `∑_{t<M^r} P_r(t) [S^Y_r(t) = i] [S^Z_r(t) = k] = G₂(r, i, k)`,
  by quantifier-free induction on the nested violation count
  `∑_{i<B} ∑_{k<B} [F₂_r(i, k) ≠ G₂(r, i, k)]` with `B = i + k + 1` (four cases on `i, k` zero/successor);
* `sample_pmf` (`thm:sample-pmf`): the joint LOTUS (`JointLotus.multi_lotus`) for the two counts and
  the median event `[S^Y ≤ ⌊N/2⌋] [S^Z ≤ ⌊N/2⌋]` gives
  `∑_{t<M^N} P_N(t) [S^Y ≤ ⌊N/2⌋] [S^Z ≤ ⌊N/2⌋] = ∑_{i≤N} ∑_{k≤N} [i ≤ ⌊N/2⌋] [k ≤ ⌊N/2⌋] G₂(N, i, k)`,
  the numerator of `Pr(M_N = v)` over the denominator `W^N` for `N = 2n + 1`.
-/

set_option linter.unusedSimpArgs false

namespace LeanProofs.IPRA.Probability.SampleMedianPmf

open_ipra
open LeanProofs.IPRA.Combinatorics.Binomial (binom)
open LeanProofs.IPRA.Combinatorics.BinomialIdentities (binom_zero' binom_self' pascal_at)
open LeanProofs.IPRA.Probability.SampleMedian (ind_le ind_gt G G_congr G_zero G_succ_zero G_succ_succ)
open LeanProofs.IPRA.Probability.ProductPower (TB SB Pr Sr TB_at SB_at pr_peel sr_peel peel_sum lin3 shift_mul'' shift_zero'
  shift_inst2' one_bound tb_zero)
open LeanProofs.IPRA.Probability.Expectation (inst2_mul')
open LeanProofs.IPRA.AnalyticNumberTheory.Euler (congrEqb)
open LeanProofs.IPRA.AnalyticNumberTheory.WeightedMangoldt (eqb_succ_succ)

variable {n : ℕ} {Γ : List (Fm PTm n)}

local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk _ t)

/-- `G₂(r, i, k) = [i + k ≤ r] C(r, i) C(r − i, k) aⁱ cᵏ b^{r−i−k}`. -/
abbrev G2 (a b c r i k : PTm n) : PTm n :=
  SampleMedian.ind (i + k) r * ((binom r i * binom (monus r i) k) * (pw a i * (pw c k * pw b (monus r (i + k)))))

theorem G2_edge_i (a b c r i : PTm n) : Γ ⊢[PRAAx] G2 a b c r i zero ≐ G a b r i := by
  dsimp only [G2, G, SampleMedian.ind]
  ipra_rw! [add_zero i, binom_zero' (monus r i), pw_zero c]

theorem G2_edge_k (a b c r k : PTm n) : Γ ⊢[PRAAx] G2 a b c r zero k ≐ G c b r k := by
  dsimp only [G2, G, SampleMedian.ind]
  ipra_rw! [zero_add k, binom_zero' r, monus_zero r, pw_zero a]

/-- `x = y + d` gives `x ∸ y = d`. -/
alias monus_of_eq := Common.monus_of_eq

private theorem binom_congr_n {a a' k : PTm n} (h : Γ ⊢[PRAAx] a ≐ a') :
    Γ ⊢[PRAAx] binom a k ≐ binom a' k :=
  congrAp2 quoF (congrAp2 factF h (.eqRefl _))
    (congrMul (.eqRefl _) (congrAp2 factF (congrMonus h (.eqRefl _)) (.eqRefl _)))

theorem G2_succ_00 (a b c r : PTm n) : Γ ⊢[PRAAx] G2 a b c (succ r) zero zero ≐ b * G2 a b c r zero zero := by
  ipra_rw! [G2_edge_i a b c (succ r) zero, G2_edge_i a b c r zero, G_succ_zero a b r]

theorem G2_succ_s0 (a b c r i : PTm n) :
    Γ ⊢[PRAAx] G2 a b c (succ r) (succ i) zero ≐ b * G2 a b c r (succ i) zero + a * G2 a b c r i zero := by
  ipra_rw! [G2_edge_i a b c (succ r) (succ i), G2_edge_i a b c r (succ i), G2_edge_i a b c r i, G_succ_succ a b r i]

theorem G2_succ_0s (a b c r k : PTm n) :
    Γ ⊢[PRAAx] G2 a b c (succ r) zero (succ k) ≐ b * G2 a b c r zero (succ k) + c * G2 a b c r zero k := by
  ipra_rw! [G2_edge_k a b c (succ r) (succ k), G2_edge_k a b c r (succ k), G2_edge_k a b c r k, G_succ_succ c b r k]

/-- The interior recurrence `G₂(r+1, i+1, k+1) = b G₂(r, i+1, k+1) + a G₂(r, i, k+1) + c G₂(r, i+1, k)`. -/
theorem G2_succ_ss (a b c r i k : PTm n) :
    Γ ⊢[PRAAx] G2 a b c (succ r) (succ i) (succ k) ≐
      b * G2 a b c r (succ i) (succ k) + (a * G2 a b c r i (succ k) + c * G2 a b c r (succ i) k) := by
  have pa : Γ ⊢[PRAAx] pw a (succ i) ≐ pw a i * a := pw_succ _ _
  have pc : Γ ⊢[PRAAx] pw c (succ k) ≐ pw c k * c := pw_succ _ _
  have mr : Γ ⊢[PRAAx] monus (succ r) (succ i) ≐ monus r i := succ_monus_succ _ _
  refine .orE (lt_or_le (succ (i + k)) r) ?_ ?_
  · -- `i + k + 2 ≤ r`: Pascal twice, all guards `1`.
    ipra_branch h with [pa, pc, mr]
    have x := natEq (eq_add_of_le h)
    let e := monus r (succ (succ (i + k)))
    have m1 : _ ⊢[PRAAx] monus (succ r) (succ i + succ k) ≐ succ e := monus_of_eq (by ipra_lc x)
    have m2 : _ ⊢[PRAAx] monus r (succ i + succ k) ≐ e := monus_of_eq (by ipra_lc x)
    have m3 : _ ⊢[PRAAx] monus r (i + succ k) ≐ succ e := monus_of_eq (by ipra_lc x)
    have m4 : _ ⊢[PRAAx] monus r (succ i + k) ≐ succ e := monus_of_eq (by ipra_lc x)
    have mu : _ ⊢[PRAAx] monus r (succ i) ≐ succ k + e := monus_of_eq (by ipra_lc x)
    have mi : _ ⊢[PRAAx] monus r i ≐ succ (succ k + e) := monus_of_eq (by ipra_lc x)
    have g1 := ind_le (le_of_eq_add (d := succ e) (by ipra_lc x) : _ ⊢[PRAAx] le (succ i + succ k) (succ r))
    have g2 := ind_le (le_of_eq_add (d := e) (by ipra_lc x) : _ ⊢[PRAAx] le (succ i + succ k) r)
    have g3 := ind_le (le_of_eq_add (d := succ e) (by ipra_lc x) : _ ⊢[PRAAx] le (i + succ k) r)
    have g4 := ind_le (le_of_eq_add (d := succ e) (by ipra_lc x) : _ ⊢[PRAAx] le (succ i + k) r)
    have hir : _ ⊢[PRAAx] lt i r := le_of_eq_add (d := succ k + e) (by ipra_lc x)
    have hku : lt (succ (i + k)) r :: Γ ⊢[PRAAx] lt k (succ k + e) := le_of_eq_add (d := e) (.eqRefl _)
    have B1 := pascal_at hir
    have B2 := pascal_at hku
    have bt : _ ⊢[PRAAx] binom (monus (succ r) (succ i)) (succ k) ≐ binom (succ k + e) k + binom (succ k + e) (succ k) :=
      (binom_congr_n (mr.eqTrans mi)).eqTrans B2
    have b2t : _ ⊢[PRAAx] binom (monus r i) (succ k) ≐ binom (succ k + e) k + binom (succ k + e) (succ k) :=
      (binom_congr_n mi).eqTrans B2
    have b1t : _ ⊢[PRAAx] binom (monus r (succ i)) (succ k) ≐ binom (succ k + e) (succ k) := binom_congr_n mu
    have b3t : _ ⊢[PRAAx] binom (monus r (succ i)) k ≐ binom (succ k + e) k := binom_congr_n mu
    dsimp only [G2]
    ipra_rw! [g1, g2, g3, g4, B1, bt, b1t, b2t, b3t, pa, pc, m1, m2, m3, m4, pw_succ b e]
  · ipra_branch hle with [pa, pc, mr]
    refine .orE (lt_or_eq_of_le hle) ?_ ?_
    · -- `r ≤ i + k`: every term vanishes.
      ipra_branch hlt
      have h : _ ⊢[PRAAx] le r (i + k) := (succ_monus_succ _ _).eqSymm.eqTrans hlt
      have x := natEq (eq_add_of_le h)
      have lt1 : _ ⊢[PRAAx] lt (succ r) (succ i + succ k) := le_of_eq_add (d := monus (i + k) r) (by ipra_lc x)
      have lt2 : _ ⊢[PRAAx] lt r (succ i + succ k) := le_of_eq_add (d := succ (monus (i + k) r)) (by ipra_lc x)
      have lt3 : _ ⊢[PRAAx] lt r (i + succ k) := le_of_eq_add (d := monus (i + k) r) (by ipra_lc x)
      have lt4 : _ ⊢[PRAAx] lt r (succ i + k) := le_of_eq_add (d := monus (i + k) r) (by ipra_lc x)
      dsimp only [G2]
      ipra_rw! [ind_gt lt1, ind_gt lt2, ind_gt lt3, ind_gt lt4]
    · -- `r = i + k + 1`: Pascal once, the first term vanishes.
      ipra_branch h with [pa, pc, mr]
      have x := natEq h
      have m1 : _ ⊢[PRAAx] monus (succ r) (succ i + succ k) ≐ zero := monus_of_eq (by ipra_lc x)
      have m3 : _ ⊢[PRAAx] monus r (i + succ k) ≐ zero := monus_of_eq (by ipra_lc x)
      have m4 : _ ⊢[PRAAx] monus r (succ i + k) ≐ zero := monus_of_eq (by ipra_lc x)
      have mi : _ ⊢[PRAAx] monus r i ≐ succ k := monus_of_eq (by ipra_lc x)
      have mu : _ ⊢[PRAAx] monus r (succ i) ≐ k := monus_of_eq (by ipra_lc x)
      have g1 := ind_le (le_of_eq_add (d := zero) (by ipra_lc x) : _ ⊢[PRAAx] le (succ i + succ k) (succ r))
      have z2 := ind_gt (le_of_eq_add (d := zero) (by ipra_lc -x) : _ ⊢[PRAAx] lt r (succ i + succ k))
      have g3 := ind_le (le_of_eq_add (d := zero) (by ipra_lc x) : _ ⊢[PRAAx] le (i + succ k) r)
      have g4 := ind_le (le_of_eq_add (d := zero) (by ipra_lc x) : _ ⊢[PRAAx] le (succ i + k) r)
      have hir : _ ⊢[PRAAx] lt i r := le_of_eq_add (d := k) (by ipra_lc x)
      have B1 := pascal_at hir
      have eC := (congrMul B1 (.eqRefl _)).eqTrans ((add_mul _ _ _).eqTrans
        (congrAdd (congrMul (.eqRefl _) ((binom_congr_n (mr.eqTrans mi)).eqTrans (binom_self' (succ k))))
                  (congrMul (.eqRefl _) ((binom_congr_n (mr.eqTrans mi)).eqTrans (binom_self' (succ k))))))
      have c2 := (binom_congr_n mi).eqTrans (binom_self' (succ k))
      have c3 := (binom_congr_n mu).eqTrans (binom_self' k)
      dsimp only [G2]
      ipra_rw! [g1, z2, g3, g4, eC, c2, c3, pa, pc, m1, m3, m4, pw_zero b]

theorem G2_congr {a a' b b' c c' r r' i i' k k' : PTm n} (ha : Γ ⊢[PRAAx] a ≐ a') (hb : Γ ⊢[PRAAx] b ≐ b')
    (hc : Γ ⊢[PRAAx] c ≐ c') (hr : Γ ⊢[PRAAx] r ≐ r') (hi : Γ ⊢[PRAAx] i ≐ i') (hk : Γ ⊢[PRAAx] k ≐ k') :
    Γ ⊢[PRAAx] G2 a b c r i k ≐ G2 a' b' c' r' i' k' := by
  ipra_congr! with [ha, hb, hc, hr, hi, hk]

theorem G2_zero (a b c i k : PTm n) : Γ ⊢[PRAAx] G2 a b c zero i k ≐ eqb zero i * eqb zero k := by
  refine .orE (zero_or_succ i) ?_ ?_
  · ipra_branch hi
    have g := (G2_congr (.eqRefl a) (.eqRefl b) (.eqRefl c) (.eqRefl zero) hi (.eqRefl k)).eqTrans
      ((G2_edge_k a b c zero k).eqTrans (G_zero c b k))
    exact g.eqTrans ((one_mul _).eqSymm.eqTrans (congrMul (eqb_of_eq hi.eqSymm).eqSymm (.eqRefl _)))
  · ipra_branch hi
    have hlt : _ ⊢[PRAAx] lt zero (i + k) := le_of_eq_add (d := pred i + k) (by ipra_lc natEq hi)
    have hi0 : _ ⊢[PRAAx] lt zero i := le_of_eq_add (d := pred i) (by ipra_lc natEq hi)
    have g : _ ⊢[PRAAx] G2 a b c zero i k ≐ zero := (congrMul (ind_gt hlt) (.eqRefl _)).eqTrans (zero_mul _)
    exact g.eqTrans ((zero_mul _).eqSymm.eqTrans (congrMul (eqb_zero_of_lt hi0).eqSymm (.eqRefl _)))

/-! ## The trinomial count law on the product space -/

/-- Two disjoint indicators split `[s₁ + y = i][s₂ + z = k]` for `y + z ≤ 1`. -/
theorem eqb_split2 {s₁ s₂ y z i k : PTm n} (h : Γ ⊢[PRAAx] le (y + z) one) :
    Γ ⊢[PRAAx] eqb (s₁ + y) i * eqb (s₂ + z) k ≐ monus one (y + z) * (eqb s₁ i * eqb s₂ k) +
      (y * (eqb (succ s₁) i * eqb s₂ k) + z * (eqb s₁ i * eqb (succ s₂) k)) := by
  refine .orE (zero_or_succ y) ?_ ?_
  · ipra_branch hy with [h]
    ipra_rw [hy, zero_add z] at h
    have e1 := congrEqb ((congrAdd (.eqRefl s₁) hy).eqTrans (add_zero s₁)) (.eqRefl i)
    have e2 := SampleMedian.eqb_split (s := s₂) (k := k) h
    have m := congrMonus (.eqRefl one) ((congrAdd hy (.eqRefl z)).eqTrans (zero_add z))
    ipra_lc 𝔞 (eqb (s₂ + z) k) * natEq e1 + 𝔞 (eqb s₁ i) * natEq e2 - 𝔞 (eqb s₁ i) * 𝔞 (eqb s₂ k) * natEq m -
      𝔞 (eqb (succ s₁) i) * 𝔞 (eqb s₂ k) * natEq hy
  · ipra_branch hy with [h]
    have l0 : _ ⊢[PRAAx] le (pred y + z) zero :=
      (succ_monus_succ _ _).eqSymm.eqTrans ((congrMonus (by ipra_lc -natEq hy) (.eqRefl _)).eqTrans h)
    have s0 := le_antisymm l0 (zero_le _)
    have p0 := add_eq_zero_left s0
    have z0 := add_eq_zero_right s0
    have y1 := hy.eqTrans (congrSucc p0)
    have e1 := congrEqb ((congrAdd (.eqRefl s₁) y1).eqTrans (succ_eq_add_one _).eqSymm) (.eqRefl i)
    have e2 := congrEqb ((congrAdd (.eqRefl s₂) z0).eqTrans (add_zero _)) (.eqRefl k)
    have m := (congrMonus (.eqRefl one) ((congrAdd y1 z0).eqTrans (add_zero _))).eqTrans (monus_self _)
    ipra_lc 𝔞 (eqb (s₂ + z) k) * natEq e1 + 𝔞 (eqb (succ s₁) i) * natEq e2 - 𝔞 (eqb s₁ i) * 𝔞 (eqb s₂ k) * natEq m -
      𝔞 (eqb (succ s₁) i) * 𝔞 (eqb s₂ k) * natEq y1 - 𝔞 (eqb s₁ i) * 𝔞 (eqb (succ s₂) k) * natEq z0

section Count2

variable (w Y Z : PTm 2)

/-- `P_r(t) [S^Y_r(t) + e₁ = i] [S^Z_r(t) + e₂ = k]`, over `0 = t`, `1 = ⟨⟨i, k⟩, ⟨r, ⟨M, x⟩⟩⟩`. -/
abbrev f2B : PTm 2 := Syn.subst ![var 0, sndT (var 1)] (TB w) *
  (eqb (Syn.subst ![var 0, sndT (var 1)] (SB Y)) (fstT (fstT (var 1))) *
    eqb (Syn.subst ![var 0, sndT (var 1)] (SB Z)) (sndT (fstT (var 1))))
abbrev f2B1 : PTm 2 := Syn.subst ![var 0, sndT (var 1)] (TB w) *
  (eqb (succ (Syn.subst ![var 0, sndT (var 1)] (SB Y))) (fstT (fstT (var 1))) *
    eqb (Syn.subst ![var 0, sndT (var 1)] (SB Z)) (sndT (fstT (var 1))))
abbrev f2B2 : PTm 2 := Syn.subst ![var 0, sndT (var 1)] (TB w) *
  (eqb (Syn.subst ![var 0, sndT (var 1)] (SB Y)) (fstT (fstT (var 1))) *
    eqb (succ (Syn.subst ![var 0, sndT (var 1)] (SB Z))) (sndT (fstT (var 1))))

abbrev F2 (i k r M x : PTm n) : PTm n := ap2 (sumF (f2B w Y Z)) (pw M r) (pairT (pairT i k) (pairT r (pairT M x)))
abbrev F21 (i k r M x : PTm n) : PTm n := ap2 (sumF (f2B1 w Y Z)) (pw M r) (pairT (pairT i k) (pairT r (pairT M x)))
abbrev F22 (i k r M x : PTm n) : PTm n := ap2 (sumF (f2B2 w Y Z)) (pw M r) (pairT (pairT i k) (pairT r (pairT M x)))

theorem sub_at (f : PTm 2) (t z : PTm n) : inst2 (Syn.subst ![var 0, sndT (var 1)] f) t z = inst2 f t (sndT z) := by
  simp only [inst2, Syn.subst_subst]; congr 1; funext j; fin_cases j <;> simp

/-- The common evaluation of the three bodies. -/
theorem f2_parts (t i k r M x : PTm n) :
    Γ ⊢[PRAAx] (inst2 (TB w) t (sndT (pairT (pairT i k) (pairT r (pairT M x)))) ≐ Pr w r t M x) ⋏
      ((inst2 (SB Y) t (sndT (pairT (pairT i k) (pairT r (pairT M x)))) ≐ Sr Y r t M x) ⋏
      ((inst2 (SB Z) t (sndT (pairT (pairT i k) (pairT r (pairT M x)))) ≐ Sr Z r t M x) ⋏
      ((fstT (fstT (pairT (pairT i k) (pairT r (pairT M x)))) ≐ i) ⋏
       (sndT (fstT (pairT (pairT i k) (pairT r (pairT M x)))) ≐ k)))) := by
  have s : Γ ⊢[PRAAx] sndT (pairT (pairT i k) (pairT r (pairT M x))) ≐ pairT r (pairT M x) := snd_pair _ _
  have f : Γ ⊢[PRAAx] fstT (pairT (pairT i k) (pairT r (pairT M x))) ≐ pairT i k := fst_pair _ _
  exact .andI ((congrInst2 _ (.eqRefl _) s).eqTrans (TB_at w _ _ _ _)) (.andI ((congrInst2 _ (.eqRefl _) s).eqTrans (SB_at Y _ _ _ _))
    (.andI ((congrInst2 _ (.eqRefl _) s).eqTrans (SB_at Z _ _ _ _)) (.andI f.fstE
      f.sndE)))

private theorem inst2_eqb (p q : PTm 2) (t z : PTm n) :
    inst2 (eqb p q) t z = eqb (inst2 p t z) (inst2 q t z) := by simp [inst2]
private theorem inst2_succ (p : PTm 2) (t z : PTm n) :
    inst2 (succ p) t z = succ (inst2 p t z) := by simp [inst2]
private theorem inst2_fst11 (t z : PTm n) :
    inst2 (fstT (fstT (var 1))) t z = fstT (fstT z) := by simp [inst2]
private theorem inst2_snd11 (t z : PTm n) :
    inst2 (sndT (fstT (var 1))) t z = sndT (fstT z) := by simp [inst2]

theorem f2B_at (t i k r M x : PTm n) :
    Γ ⊢[PRAAx] inst2 (f2B w Y Z) t (pairT (pairT i k) (pairT r (pairT M x))) ≐
      Pr w r t M x * (eqb (Sr Y r t M x) i * eqb (Sr Z r t M x) k) := by
  simp only [f2B, inst2_mul', inst2_eqb, sub_at, inst2_fst11, inst2_snd11]
  have p := f2_parts (Γ := Γ) w Y Z t i k r M x
  ipra_congr! with [p.andE₁, p.andE₂.andE₁, p.andE₂.andE₂.andE₁,
    p.andE₂.andE₂.andE₂.andE₁, p.andE₂.andE₂.andE₂.andE₂]

theorem f2B1_at (t i k r M x : PTm n) :
    Γ ⊢[PRAAx] inst2 (f2B1 w Y Z) t (pairT (pairT i k) (pairT r (pairT M x))) ≐
      Pr w r t M x * (eqb (succ (Sr Y r t M x)) i * eqb (Sr Z r t M x) k) := by
  simp only [f2B1, inst2_mul', inst2_eqb, inst2_succ, sub_at, inst2_fst11, inst2_snd11]
  have p := f2_parts (Γ := Γ) w Y Z t i k r M x
  ipra_congr! with [p.andE₁, p.andE₂.andE₁, p.andE₂.andE₂.andE₁,
    p.andE₂.andE₂.andE₂.andE₁, p.andE₂.andE₂.andE₂.andE₂]

theorem f2B2_at (t i k r M x : PTm n) :
    Γ ⊢[PRAAx] inst2 (f2B2 w Y Z) t (pairT (pairT i k) (pairT r (pairT M x))) ≐
      Pr w r t M x * (eqb (Sr Y r t M x) i * eqb (succ (Sr Z r t M x)) k) := by
  simp only [f2B2, inst2_mul', inst2_eqb, inst2_succ, sub_at, inst2_fst11, inst2_snd11]
  have p := f2_parts (Γ := Γ) w Y Z t i k r M x
  ipra_congr! with [p.andE₁, p.andE₂.andE₁, p.andE₂.andE₂.andE₁,
    p.andE₂.andE₂.andE₂.andE₁, p.andE₂.andE₂.andE₂.andE₂]

end Count2

section Count2b

variable (w Y Z : PTm 2)

/-- One block of `F₂_{r+1}(i, k)`. -/
theorem block_F2 {a i k r M x : PTm n} (hM : Γ ⊢[PRAAx] M ≐ succ (pred M)) (ha : Γ ⊢[PRAAx] lt a M)
    (hYZ : Γ ⊢[PRAAx] le (inst2 Y a x + inst2 Z a x) one) :
    Γ ⊢[PRAAx] inst2 (BlockSum.blkB (f2B w Y Z)) a (pairT (pw M r) (pairT (pairT i k) (pairT (succ r) (pairT M x)))) ≐
      (inst2 w a x * monus one (inst2 Y a x + inst2 Z a x)) * F2 w Y Z i k r M x +
        ((inst2 w a x * inst2 Y a x) * F21 w Y Z i k r M x + (inst2 w a x * inst2 Z a x) * F22 w Y Z i k r M x) := by
  refine (BlockSum.blk_at _ _ _ _).eqTrans (lin3 (f2B w Y Z) (f2B1 w Y Z) (f2B2 w Y Z) (offB (f2B w Y Z)) ?_)
  ipra_enter [hu] with [hM, ha, hYZ] using [shift_inst2']
  rw [inst2_offB]
  refine (congrInst2 _ (congrAdd (fst_pair _ _) (.eqRefl _)) (snd_pair _ _)).eqTrans ((f2B_at w Y Z _ _ _ _ _ _).eqTrans ?_)
  refine (congrMul (pr_peel w hM ha hu) ((congrMul (congrEqb (sr_peel Y hM ha hu) (.eqRefl _))
    (congrEqb (sr_peel Z hM ha hu) (.eqRefl _))).eqTrans (eqb_split2 hYZ))).eqTrans ?_
  refine .eqTrans ?_ (congrAdd (congrMul (.eqRefl _) (f2B_at w Y Z _ _ _ _ _ _)) (congrAdd (congrMul (.eqRefl _) (f2B1_at w Y Z _ _ _ _ _ _))
    (congrMul (.eqRefl _) (f2B2_at w Y Z _ _ _ _ _ _)))).eqSymm
  ipra_ring

/-- `F₂_{r+1}(i, k) = F₂_r(i, k) b + F₂¹_r(i, k) a + F₂²_r(i, k) c`. -/
theorem F2_succ {i k r M x : PTm n} (hM : Γ ⊢[PRAAx] M ≐ succ (pred M))
    (hYZ : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift M) ⟶
      le (inst2 Y (var 0) (Syn.shift x) + inst2 Z (var 0) (Syn.shift x)) one)) :
    Γ ⊢[PRAAx] F2 w Y Z i k (succ r) M x ≐ F2 w Y Z i k r M x * ap2 (sumF (w * monus one (Y + Z))) M x +
      (F21 w Y Z i k r M x * ap2 (sumF (w * Y)) M x + F22 w Y Z i k r M x * ap2 (sumF (w * Z)) M x) := by
  refine (peel_sum (f2B w Y Z) r M _).eqTrans (lin3 (w * monus one (Y + Z)) (w * Y) (w * Z) _ ?_)
  ipra_enter [ha] with [hM]
  have hm : ∀ t : PTm (n + 1), inst2 (monus one (Y + Z)) (var 0) t =
      monus one (inst2 Y (var 0) t + inst2 Z (var 0) t) := fun t => by simp [inst2]
  rw [inst2_mul', inst2_mul', inst2_mul', hm]
  refine (block_F2 w Y Z hM ha (.impE (by simpa [Syn.shift] using hYZ.allOpen.wk) ha)).eqTrans ?_
  ipra_ring

theorem F21_zero (k r M x : PTm n) : Γ ⊢[PRAAx] F21 w Y Z zero k r M x ≐ zero := by
  refine sum_zero_of_bounded _ _ _ ?_
  ipra_enter [_ht]
  refine (f2B1_at w Y Z _ _ _ _ _ _).eqTrans ?_
  exact (congrMul (.eqRefl _) ((congrMul (eqb_zero_of_gt (Order.lt_succ_of_le (zero_le _))) (.eqRefl _)).eqTrans (zero_mul _))).eqTrans (mul_zero _)

theorem F22_zero (i r M x : PTm n) : Γ ⊢[PRAAx] F22 w Y Z i zero r M x ≐ zero := by
  refine sum_zero_of_bounded _ _ _ ?_
  ipra_enter [_ht]
  refine (f2B2_at w Y Z _ _ _ _ _ _).eqTrans ?_
  exact (congrMul (.eqRefl _) ((congrMul (.eqRefl _) (eqb_zero_of_gt (Order.lt_succ_of_le (zero_le _)))).eqTrans (mul_zero _))).eqTrans (mul_zero _)

theorem F21_succ (i k r M x : PTm n) : Γ ⊢[PRAAx] F21 w Y Z (succ i) k r M x ≐ F2 w Y Z i k r M x := by
  refine sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [_ht]
  refine (f2B1_at w Y Z _ _ _ _ _ _).eqTrans (.eqTrans ?_ (f2B_at w Y Z _ _ _ _ _ _).eqSymm)
  exact congrMul (.eqRefl _) (congrMul (eqb_succ_succ _ _) (.eqRefl _))

theorem F22_succ (i k r M x : PTm n) : Γ ⊢[PRAAx] F22 w Y Z i (succ k) r M x ≐ F2 w Y Z i k r M x := by
  refine sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [_ht]
  refine (f2B2_at w Y Z _ _ _ _ _ _).eqTrans (.eqTrans ?_ (f2B_at w Y Z _ _ _ _ _ _).eqSymm)
  exact congrMul (.eqRefl _) (congrMul (.eqRefl _) (eqb_succ_succ _ _))

theorem F2_zero (i k M x : PTm n) : Γ ⊢[PRAAx] F2 w Y Z i k zero M x ≐ eqb zero i * eqb zero k := by
  refine (one_bound _ _ _).eqTrans ((f2B_at w Y Z _ _ _ _ _ _).eqTrans ?_)
  have p : Γ ⊢[PRAAx] Pr w zero zero M x ≐ one := (TB_at w _ _ _ _).eqSymm.eqTrans (tb_zero w M x)
  have sy : Γ ⊢[PRAAx] Sr Y zero zero M x ≐ zero := sum_zero _ _
  have sz : Γ ⊢[PRAAx] Sr Z zero zero M x ≐ zero := sum_zero _ _
  exact (congrMul p (congrMul (congrEqb sy (.eqRefl _)) (congrEqb sz (.eqRefl _)))).eqTrans (one_mul _)

end Count2b

/-! ## The trinomial count law by a nested violation count -/

/-- The parameter `⟨⟨B, ⟨a, ⟨b, c⟩⟩⟩, ⟨r, ⟨M, x⟩⟩⟩` of the nested count. -/
abbrev Qt (B a b c r M x : PTm n) : PTm n := pairT (pairT B (pairT a (pairT b c))) (pairT r (pairT M x))

theorem lt_pred' {k B : PTm n} (z : Γ ⊢[PRAAx] k ≐ succ (pred k)) (hk : Γ ⊢[PRAAx] lt k B) : Γ ⊢[PRAAx] lt (pred k) B :=
  lt_of_lt_of_le (le_congr (.eqRefl _) z.eqSymm (le_refl _)) (le_of_lt hk)

theorem step_combine {F F1 F11 F12 X1 X2 X3 a b c Gs : PTm n} (fs : Γ ⊢[PRAAx] F ≐ F1 * b + (F11 * a + F12 * c))
    (e1 : Γ ⊢[PRAAx] F1 ≐ X1) (e2 : Γ ⊢[PRAAx] F11 ≐ X2) (e3 : Γ ⊢[PRAAx] F12 ≐ X3)
    (g : Γ ⊢[PRAAx] Gs ≐ b * X1 + (a * X2 + c * X3)) : Γ ⊢[PRAAx] F ≐ Gs := by
  ipra_rw! [fs, e1, e2, e3, g]

section Count2c

variable (w Y Z : PTm 2)

/-- The inner violation body `1 ∸ [F₂_r(i, k) = G₂(r, i, k)]`, over `0 = k`, `1 = ⟨i, Q⟩`. -/
abbrev vI : PTm 2 :=
  monus one (eqb (ap2 (sumF (f2B w Y Z)) (pw (fstT (sndT (sndT (sndT (var 1))))) (fstT (sndT (sndT (var 1)))))
      (pairT (pairT (fstT (var 1)) (var 0)) (sndT (sndT (var 1)))))
    (G2 (fstT (sndT (fstT (sndT (var 1))))) (fstT (sndT (sndT (fstT (sndT (var 1))))))
      (sndT (sndT (sndT (fstT (sndT (var 1)))))) (fstT (sndT (sndT (var 1)))) (fstT (var 1)) (var 0)))

/-- The outer body `∑_{k<B} [F₂_r(i, k) ≠ G₂(r, i, k)]`, over `0 = i`, `1 = Q`. -/
abbrev vO : PTm 2 := ap2 (sumF (vI w Y Z)) (fstT (fstT (var 1))) (pairT (var 0) (var 1))

/-- `V₂ = ∑_{i<B} ∑_{k<B} [F₂_r(i, k) ≠ G₂(r, i, k)]`. -/
abbrev V2 (B a b c r M x : PTm n) : PTm n := ap2 (sumF (vO w Y Z)) B (Qt B a b c r M x)

theorem vI_eq (k P : PTm n) : inst2 (vI w Y Z) k P =
    monus one (eqb (ap2 (sumF (f2B w Y Z)) (pw (fstT (sndT (sndT (sndT P)))) (fstT (sndT (sndT P))))
      (pairT (pairT (fstT P) k) (sndT (sndT P))))
    (G2 (fstT (sndT (fstT (sndT P)))) (fstT (sndT (sndT (fstT (sndT P)))))
      (sndT (sndT (sndT (fstT (sndT P))))) (fstT (sndT (sndT P))) (fstT P) k)) := by
  simp [inst2]

theorem vI_at (i k B a b c r M x : PTm n) :
    Γ ⊢[PRAAx] inst2 (vI w Y Z) k (pairT i (Qt B a b c r M x)) ≐
      monus one (eqb (F2 w Y Z i k r M x) (G2 a b c r i k)) := by
  rw [vI_eq]
  have hQ : Γ ⊢[PRAAx] sndT (pairT i (Qt B a b c r M x)) ≐ Qt B a b c r M x := snd_pair _ _
  have hT := hQ.sndE
  have hK := hQ.fstE.sndE
  have hbc := hK.sndE
  dsimp only [F2]
  ipra_congr! with [fst_pair i (Qt B a b c r M x), hT, hT.fstE, hT.sndE.fstE, hK.fstE, hbc.fstE, hbc.sndE]

theorem vO_at (i B a b c r M x : PTm n) :
    Γ ⊢[PRAAx] inst2 (vO w Y Z) i (Qt B a b c r M x) ≐ ap2 (sumF (vI w Y Z)) B (pairT i (Qt B a b c r M x)) := by
  have e : inst2 (vO w Y Z) i (Qt B a b c r M x) =
      ap2 (sumF (vI w Y Z)) (fstT (fstT (Qt B a b c r M x))) (pairT i (Qt B a b c r M x)) := by simp [inst2]
  rw [e]
  exact congrAp2 _ (fst_pair _ _).fstE (.eqRefl _)

theorem V2_elim {B a b c i k r M x : PTm n} (hV : Γ ⊢[PRAAx] V2 w Y Z B a b c r M x ≐ zero)
    (hi : Γ ⊢[PRAAx] lt i B) (hk : Γ ⊢[PRAAx] lt k B) : Γ ⊢[PRAAx] F2 w Y Z i k r M x ≐ G2 a b c r i k :=
  AnalyticNumberTheory.EulerProduct.eq_of_viol ((vI_at w Y Z i k B a b c r M x).eqSymm.eqTrans
    (sum_zero_elim _ ((vO_at w Y Z i B a b c r M x).eqSymm.eqTrans (sum_zero_elim _ hV hi)) hk))

theorem F2_congr {i i' k k' r M x : PTm n} (hi : Γ ⊢[PRAAx] i ≐ i') (hk : Γ ⊢[PRAAx] k ≐ k') :
    Γ ⊢[PRAAx] F2 w Y Z i k r M x ≐ F2 w Y Z i' k' r M x := by
  ipra_congr! with [hi, hk]

theorem F21_congr {i i' k k' r M x : PTm n} (hi : Γ ⊢[PRAAx] i ≐ i') (hk : Γ ⊢[PRAAx] k ≐ k') :
    Γ ⊢[PRAAx] F21 w Y Z i k r M x ≐ F21 w Y Z i' k' r M x := by
  ipra_congr! with [hi, hk]

theorem F22_congr {i i' k k' r M x : PTm n} (hi : Γ ⊢[PRAAx] i ≐ i') (hk : Γ ⊢[PRAAx] k ≐ k') :
    Γ ⊢[PRAAx] F22 w Y Z i k r M x ≐ F22 w Y Z i' k' r M x := by
  ipra_congr! with [hi, hk]

section Cases

variable {w Y Z} {B a b c i k r M x : PTm n}
  (fs : Γ ⊢[PRAAx] F2 w Y Z i k (succ r) M x ≐
    F2 w Y Z i k r M x * b + (F21 w Y Z i k r M x * a + F22 w Y Z i k r M x * c))
  (hV : Γ ⊢[PRAAx] V2 w Y Z B a b c r M x ≐ zero) (hi : Γ ⊢[PRAAx] lt i B) (hk : Γ ⊢[PRAAx] lt k B)
include fs hV hi hk

theorem case00 (zi : Γ ⊢[PRAAx] i ≐ zero) (zk : Γ ⊢[PRAAx] k ≐ zero) :
    Γ ⊢[PRAAx] F2 w Y Z i k (succ r) M x ≐ G2 a b c (succ r) i k := by
  ipra_rw! [fs, V2_elim w Y Z hV hi hk, zi, zk, F21_zero w Y Z zero r M x,
    F22_zero w Y Z zero r M x, G2_succ_00 a b c r]

theorem case0s (zi : Γ ⊢[PRAAx] i ≐ zero) (zk : Γ ⊢[PRAAx] k ≐ succ (pred k)) :
    Γ ⊢[PRAAx] F2 w Y Z i k (succ r) M x ≐ G2 a b c (succ r) i k := by
  ipra_rw! [fs, V2_elim w Y Z hV hi hk, zk, F22_succ w Y Z i (pred k) r M x,
    V2_elim w Y Z hV hi (lt_pred' zk hk), zi, F21_zero w Y Z (succ (pred k)) r M x,
    G2_succ_0s a b c r (pred k)]

theorem cases0 (zi : Γ ⊢[PRAAx] i ≐ succ (pred i)) (zk : Γ ⊢[PRAAx] k ≐ zero) :
    Γ ⊢[PRAAx] F2 w Y Z i k (succ r) M x ≐ G2 a b c (succ r) i k := by
  ipra_rw! [fs, V2_elim w Y Z hV hi hk, zi, F21_succ w Y Z (pred i) k r M x,
    V2_elim w Y Z hV (lt_pred' zi hi) hk, zk, F22_zero w Y Z (succ (pred i)) r M x,
    G2_succ_s0 a b c r (pred i)]

theorem casess (zi : Γ ⊢[PRAAx] i ≐ succ (pred i)) (zk : Γ ⊢[PRAAx] k ≐ succ (pred k)) :
    Γ ⊢[PRAAx] F2 w Y Z i k (succ r) M x ≐ G2 a b c (succ r) i k := by
  have h2 := V2_elim w Y Z hV (lt_pred' zi hi) hk
  have h3 := V2_elim w Y Z hV hi (lt_pred' zk hk)
  ipra_rw [zk] at h2
  ipra_rw [zi] at h3
  ipra_rw! [fs, V2_elim w Y Z hV hi hk, zi, zk, F21_succ w Y Z (pred i) (succ (pred k)) r M x,
    F22_succ w Y Z (succ (pred i)) (pred k) r M x, h2, h3,
    G2_succ_ss a b c r (pred i) (pred k)]

theorem F2_step : Γ ⊢[PRAAx] F2 w Y Z i k (succ r) M x ≐ G2 a b c (succ r) i k := by
  refine .orE (zero_or_succ i) ?_ ?_
  · ipra_branch zi with [fs, hV, hi, hk]
    refine .orE (zero_or_succ k) ?_ ?_
    · ipra_branch zk with [fs, hV, hi, hk, zi]
      exact case00 fs hV hi hk zi zk
    · ipra_branch zk with [fs, hV, hi, hk, zi]
      exact case0s fs hV hi hk zi zk
  · ipra_branch zi with [fs, hV, hi, hk]
    refine .orE (zero_or_succ k) ?_ ?_
    · ipra_branch zk with [fs, hV, hi, hk, zi]
      exact cases0 fs hV hi hk zi zk
    · ipra_branch zk with [fs, hV, hi, hk, zi]
      exact casess fs hV hi hk zi zk

end Cases

theorem V2_shift (B a b c r M x : PTm n) : Syn.shift (V2 w Y Z B a b c r M x) =
    V2 w Y Z (Syn.shift B) (Syn.shift a) (Syn.shift b) (Syn.shift c) (Syn.shift r) (Syn.shift M) (Syn.shift x) := by
  simp [Syn.shift]

theorem V2_body_zero (i B a b c M x : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF (vI w Y Z)) B (pairT i (Qt B a b c zero M x)) ≐ zero := by
  refine sum_zero_of_bounded _ _ _ ?_
  ipra_enter [_hk] using [Qt]
  refine (vI_at w Y Z _ _ _ _ _ _ _ _ _).eqTrans (AnalyticNumberTheory.EulerProduct.viol_of_eq ?_)
  exact (F2_zero w Y Z _ _ _ _).eqTrans (G2_zero _ _ _ _ _).eqSymm

theorem V2_zero (B a b c M x : PTm n) : Γ ⊢[PRAAx] V2 w Y Z B a b c zero M x ≐ zero := by
  refine sum_zero_of_bounded _ _ _ ?_
  ipra_enter [_hi] using [Qt]
  exact (vO_at w Y Z _ _ _ _ _ _ _ _).eqTrans (V2_body_zero w Y Z _ _ _ _ _ _ _)

theorem V2_body_succ {i B r M x : PTm n} (hM : Γ ⊢[PRAAx] M ≐ succ (pred M))
    (hYZ : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift M) ⟶
      le (inst2 Y (var 0) (Syn.shift x) + inst2 Z (var 0) (Syn.shift x)) one))
    (hV : Γ ⊢[PRAAx] V2 w Y Z B (ap2 (sumF (w * Y)) M x) (ap2 (sumF (w * monus one (Y + Z))) M x) (ap2 (sumF (w * Z)) M x)
      r M x ≐ zero) (hi : Γ ⊢[PRAAx] lt i B) :
    Γ ⊢[PRAAx] ap2 (sumF (vI w Y Z)) B (pairT i (Qt B (ap2 (sumF (w * Y)) M x) (ap2 (sumF (w * monus one (Y + Z))) M x)
      (ap2 (sumF (w * Z)) M x) (succ r) M x)) ≐ zero := by
  refine sum_zero_of_bounded _ _ _ ?_
  ipra_enter [hk] with [hM, hYZ, hV, hi] using [Qt, Syn.subst_subst]
  refine (vI_at w Y Z _ _ _ _ _ _ _ _ _).eqTrans (AnalyticNumberTheory.EulerProduct.viol_of_eq ?_)
  exact F2_step (F2_succ w Y Z hM (by simpa [Syn.shift, Syn.subst_subst] using hYZ)) hV hi hk

theorem V2_succ {B r M x : PTm n} (hM : Γ ⊢[PRAAx] M ≐ succ (pred M))
    (hYZ : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift M) ⟶
      le (inst2 Y (var 0) (Syn.shift x) + inst2 Z (var 0) (Syn.shift x)) one))
    (hV : Γ ⊢[PRAAx] V2 w Y Z B (ap2 (sumF (w * Y)) M x) (ap2 (sumF (w * monus one (Y + Z))) M x) (ap2 (sumF (w * Z)) M x)
      r M x ≐ zero) :
    Γ ⊢[PRAAx] V2 w Y Z B (ap2 (sumF (w * Y)) M x) (ap2 (sumF (w * monus one (Y + Z))) M x) (ap2 (sumF (w * Z)) M x)
      (succ r) M x ≐ zero := by
  refine sum_zero_of_bounded _ _ _ ?_
  ipra_enter [hi] with [hM, hYZ, hV] using [Qt, Syn.subst_subst]
  exact (vO_at w Y Z _ _ _ _ _ _ _ _).eqTrans
    (V2_body_succ w Y Z hM (by simpa [Syn.shift, Syn.subst_subst] using hYZ) hV hi)

/-- The trinomial count law: `F₂_r(i, k) = ∑_{t<M^r} P_r(t) [S^Y_r(t) = i] [S^Z_r(t) = k] = G₂(r, i, k)` with
`a = ∑ w Y`, `b = ∑ w (1 − Y − Z)`, `c = ∑ w Z`, for disjoint indicators `Y + Z ≤ 1`. -/
theorem count_law2 {i k r M x : PTm n} (hM : Γ ⊢[PRAAx] M ≐ succ (pred M))
    (hYZ : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift M) ⟶
      le (inst2 Y (var 0) (Syn.shift x) + inst2 Z (var 0) (Syn.shift x)) one)) :
    Γ ⊢[PRAAx] F2 w Y Z i k r M x ≐
      G2 (ap2 (sumF (w * Y)) M x) (ap2 (sumF (w * monus one (Y + Z))) M x) (ap2 (sumF (w * Z)) M x) r i k := by
  refine V2_elim w Y Z (B := succ (i + k)) ?_ (le_of_eq_add (d := k) (by ipra_ring)) (le_of_eq_add (d := i) (by ipra_ring))
  ipra_qfind_at r with (V2 w Y Z (Syn.shift (succ (i + k))) (ap2 (sumF (w * Y)) (Syn.shift M) (Syn.shift x))
    (ap2 (sumF (w * monus one (Y + Z))) (Syn.shift M) (Syn.shift x)) (ap2 (sumF (w * Z)) (Syn.shift M) (Syn.shift x))
    (var 0) (Syn.shift M) (Syn.shift x) ≐ zero) [V2, Qt, subst_ap2, subst_pairT]
  · exact V2_zero w Y Z _ _ _ _ _ _
  · ipra_step [ih] with [hM, hYZ] using [Syn.subst_subst]
    exact V2_succ w Y Z hM (by simpa [Syn.shift, Syn.subst_subst] using hYZ) ih

end Count2c

/-! ## The exact odd-sample median mass -/

/-- The median event `[a ≤ ⌊N/2⌋] [b ≤ ⌊N/2⌋]`, over `0 = a`, `1 = b`, `2 = ⟨N, ⟨M, x⟩⟩`. -/
abbrev gP : PTm 3 := SampleMedian.ind (var 0) (half (fstT (var 2))) * SampleMedian.ind (var 1) (half (fstT (var 2)))

/-- The summand `[i ≤ ⌊N/2⌋] [k ≤ ⌊N/2⌋] G₂(N, i, k)`, over `0 = i`, `1 = k`, `2 = ⟨⟨a, ⟨b, c⟩⟩, N⟩`. -/
abbrev hT : PTm 3 := (SampleMedian.ind (var 0) (half (sndT (var 2))) * SampleMedian.ind (var 1) (half (sndT (var 2)))) *
  G2 (fstT (fstT (var 2))) (fstT (sndT (fstT (var 2)))) (sndT (sndT (fstT (var 2)))) (sndT (var 2)) (var 0) (var 1)

theorem ind_congr {k k' r r' : PTm n} (hk : Γ ⊢[PRAAx] k ≐ k') (hr : Γ ⊢[PRAAx] r ≐ r') :
    Γ ⊢[PRAAx] SampleMedian.ind k r ≐ SampleMedian.ind k' r' := by
  ipra_congr! with [hk, hr]

theorem gP_at (i k N y : PTm n) :
    Γ ⊢[PRAAx] inst3 gP i k (pairT N y) ≐ SampleMedian.ind i (half N) * SampleMedian.ind k (half N) := by
  have e : inst3 gP i k (pairT N y) =
      SampleMedian.ind i (half (fstT (pairT N y))) * SampleMedian.ind k (half (fstT (pairT N y))) := by
    simp [inst3]
  rw [e]
  ipra_congr! with [fst_pair N y]

theorem hT_at (i k a b c N : PTm n) :
    Γ ⊢[PRAAx] inst3 hT i k (pairT (pairT a (pairT b c)) N) ≐
      (SampleMedian.ind i (half N) * SampleMedian.ind k (half N)) * G2 a b c N i k := by
  have e : inst3 hT i k (pairT (pairT a (pairT b c)) N) =
      (SampleMedian.ind i (half (sndT (pairT (pairT a (pairT b c)) N))) *
        SampleMedian.ind k (half (sndT (pairT (pairT a (pairT b c)) N)))) *
      G2 (fstT (fstT (pairT (pairT a (pairT b c)) N)))
        (fstT (sndT (fstT (pairT (pairT a (pairT b c)) N))))
        (sndT (sndT (fstT (pairT (pairT a (pairT b c)) N))))
        (sndT (pairT (pairT a (pairT b c)) N)) i k := by
    simp [inst3]
  rw [e]
  have f : Γ ⊢[PRAAx] fstT (pairT (pairT a (pairT b c)) N) ≐ pairT a (pairT b c) := fst_pair _ _
  have hbc := f.sndE
  ipra_congr! with [snd_pair (pairT a (pairT b c)) N, f.fstE, hbc.fstE, hbc.sndE]

section Pmf

variable (w Y Z : PTm 2)

/-- One cell of the joint LOTUS: `g(i, k) P(S^Y = i, S^Z = k) = [i ≤ n][k ≤ n] G₂(N, i, k)`. -/
theorem pmf_point {i k N M x : PTm n} (hM : Γ ⊢[PRAAx] M ≐ succ (pred M))
    (hYZ : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift M) ⟶
      le (inst2 Y (var 0) (Syn.shift x) + inst2 Z (var 0) (Syn.shift x)) one)) :
    Γ ⊢[PRAAx] inst2 (rowB (JointLotus.TB (TB w) (SB Y) (SB Z) gP)) k (pairT i (pairT (pw M N) (pairT N (pairT M x)))) ≐
      inst2 (rowB hT) k (pairT i (pairT (pairT (ap2 (sumF (w * Y)) M x)
        (pairT (ap2 (sumF (w * monus one (Y + Z))) M x) (ap2 (sumF (w * Z)) M x))) N)) := by
  rw [inst2_rowB, inst2_rowB, JointLotus.inst3_TB]
  have sy : Γ ⊢[PRAAx] sndT (pairT i (pairT (pw M N) (pairT N (pairT M x)))) ≐ pairT (pw M N) (pairT N (pairT M x)) :=
    snd_pair _ _
  refine (congrMul ((congrInst3 gP (fst_pair _ _) (.eqRefl _) sy.sndE).eqTrans (gP_at _ _ _ _))
    ((congrAp2 _ sy.fstE (congrPairT (congrPairT (fst_pair _ _) (.eqRefl _)) sy.sndE)).eqTrans
      (count_law2 w Y Z hM hYZ))).eqTrans ?_
  exact ((congrInst3 hT (fst_pair _ _) (.eqRefl _) (snd_pair _ _)).eqTrans (hT_at _ _ _ _ _ _)).eqSymm

theorem pmf_inner {i N M x : PTm n} (hM : Γ ⊢[PRAAx] M ≐ succ (pred M))
    (hYZ : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift M) ⟶
      le (inst2 Y (var 0) (Syn.shift x) + inst2 Z (var 0) (Syn.shift x)) one)) :
    Γ ⊢[PRAAx] ap2 (sumF (rowB (JointLotus.TB (TB w) (SB Y) (SB Z) gP))) (succ N)
        (pairT i (pairT (pw M N) (pairT N (pairT M x)))) ≐
      ap2 (sumF (rowB hT)) (succ N) (pairT i (pairT (pairT (ap2 (sumF (w * Y)) M x)
        (pairT (ap2 (sumF (w * monus one (Y + Z))) M x) (ap2 (sumF (w * Z)) M x))) N)) := by
  refine sum_congr_bounded _ _ _ _ _ (by
    ipra_enter [_hk] with [hM, hYZ] using [Syn.subst_subst]
    exact pmf_point w Y Z hM (by simpa [Syn.shift, Syn.subst_subst] using hYZ))

/-- `thm:sample-pmf`: for disjoint indicators `Y = [X < v]`, `Z = [X > v]` (`Y + Z ≤ 1`) on a finite law
`w` over `M ≥ 1` outcomes, the `N`-fold product law of the median event "at most `⌊N/2⌋` observations
below and at most `⌊N/2⌋` above" is
`∑_{t<M^N} P_N(t) [S^Y_N(t) ≤ ⌊N/2⌋] [S^Z_N(t) ≤ ⌊N/2⌋] =
  ∑_{i≤N} ∑_{k≤N} [i ≤ ⌊N/2⌋] [k ≤ ⌊N/2⌋] [i + k ≤ N] C(N, i) C(N − i, k) Aⁱ Cᵏ B^{N−i−k}`
with `A = ∑ w Y`, `B = ∑ w (1 − Y − Z)`, `C = ∑ w Z`; `C(N, i) C(N − i, k) = N! / (i! k! (N − i − k)!)`. -/
theorem sample_pmf {N M x : PTm n} (hM : Γ ⊢[PRAAx] M ≐ succ (pred M))
    (hYZ : Γ ⊢[PRAAx] Fm.all (le (inst2 Y (var 0) (Syn.shift x) + inst2 Z (var 0) (Syn.shift x)) one)) :
    Γ ⊢[PRAAx] Expectation.Ew (TB w) (JointLotus.gX (SB Y) (SB Z) gP) (pw M N) (pairT N (pairT M x)) ≐
      ap2 (sumF (oB hT)) (succ N) (pairT (succ N) (pairT (pairT (ap2 (sumF (w * Y)) M x)
        (pairT (ap2 (sumF (w * monus one (Y + Z))) M x) (ap2 (sumF (w * Z)) M x))) N)) := by
  have le1 : ∀ {Δ : List (Fm PTm (n + 1))} {u v : PTm (n + 1)}, (Δ ⊢[PRAAx] le (u + v) one) → (Δ ⊢[PRAAx] le u one) :=
    fun {_ _ v} h => by ipra_le sl h + 𝔞 v
  have le2 : ∀ {Δ : List (Fm PTm (n + 1))} {u v : PTm (n + 1)}, (Δ ⊢[PRAAx] le (u + v) one) → (Δ ⊢[PRAAx] le v one) :=
    fun {_ u _} h => by ipra_le sl h + 𝔞 u
  have hY : Γ ⊢[PRAAx] Fm.all (le (inst2 Y (var 0) (Syn.shift x)) one) := .allI (le1 hYZ.allOpen)
  have hZ : Γ ⊢[PRAAx] Fm.all (le (inst2 Z (var 0) (Syn.shift x)) one) := .allI (le2 hYZ.allOpen)
  have hYZb : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift M) ⟶
      le (inst2 Y (var 0) (Syn.shift x) + inst2 Z (var 0) (Syn.shift x)) one) := .allI (.impI hYZ.allOpen.wk)
  have hbound : ∀ X : PTm 2, (Γ ⊢[PRAAx] Fm.all (le (inst2 X (var 0) (Syn.shift x)) one)) →
      (Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (pw M N)) ⟶
        lt (inst2 (SB X) (var 0) (Syn.shift (pairT N (pairT M x)))) (Syn.shift (succ N)))) := by
    intro X hX
    ipra_enter [_ht] with [hX] using [Syn.subst_subst]
    exact lt_congr (SB_at X _ _ _ _).eqSymm (.eqRefl _)
      ((succ_monus_succ _ _).eqTrans (SampleMedian.Sr_le X (by simpa [Syn.shift, Syn.subst_subst] using hX)))
  have hK : Γ ⊢[PRAAx] succ N ≐ succ (pred (succ N)) := congrSucc (pred_succ _).eqSymm
  refine (JointLotus.multi_lotus (TB w) (SB Y) (SB Z) gP hK (hbound Y hY) (hbound Z hZ)).eqTrans ?_
  refine sum_congr_bounded _ _ _ _ _ (by
    ipra_enter [_hi] with [hM, hYZb] using [Syn.subst_subst]
    exact (oB_at _ _ _ _).eqTrans ((pmf_inner w Y Z hM (by simpa [Syn.shift, Syn.subst_subst] using hYZb)).eqTrans (oB_at _ _ _ _).eqSymm))

end Pmf

end LeanProofs.IPRA.Probability.SampleMedianPmf
