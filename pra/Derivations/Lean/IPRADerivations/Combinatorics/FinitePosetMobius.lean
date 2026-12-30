import IPRADerivations.Combinatorics.SubspaceMobius
import IPRADerivations.Foundations.SignedSumLemmas
import IPRADerivations.Foundations.BoundedInduction
import IPRADerivations.Core.SumTactics
import IPRADerivations.Core.ProdLemmas

/-! # General finite poset Möbius inversion, socle vanishing, and product-poset cancellation in iPRA

Pure `Combinatorics/` module (zero direct `Analysis/`, `AnalyticNumberTheory/`, or `GRH/` imports;
zero transitive `GRH/` imports; zero `sorryAx`; standard Lean axioms only) formalizing the
general finite-poset Möbius theory from
`pra/docs/reports/grh_ipra_proof/single_place_packets.md` (lines 223–233):

1. **Section 1 — Lower-interval sums and uniqueness of the poset Möbius function** (5 theorems):
   - `posetSumBody_at`
   - `posetSum_eq_prefix`
   - `posetSum_split_top`
   - `posetMobius_at_zero`
   - `posetMobius_unique`
2. **Section 2 — General finite poset Möbius inversion** (2 theorems):
   - `poset_mobius_inversion_forward`
   - `poset_mobius_inversion_backward`
3. **Section 3 — Socle / crosscut vanishing theorem** (2 theorems):
   - `posetMobius_socle_vanishing`
   - `posetWeightedSum_restrict_socle`
4. **Section 4 — Product poset multiplicativity, additive-weight cancellation & primary socle evaluation** (5 theorems):
   - `product_doubleSum_factor`
   - `product_poset_mobius_sum`
   - `product_poset_additive_cancellation`
   - `product_poset_single_component_eval`
   - `subspace_socle_primary_eval`
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.Combinatorics.FinitePosetMobius

open_ipra
open LeanProofs.IPRA.Foundations.PowerStaircase (staircase subst_staircase)
open LeanProofs.IPRA.Combinatorics.GaussianBinomial (qBinom subst_qBinom)
open LeanProofs.IPRA.Combinatorics.FrameMoments (sign subst_sign)
open LeanProofs.IPRA.Combinatorics.SubspaceMobius
  (primaryWeight primaryWeightSubspaceBody primaryWeightSubspaceSum primaryWeight_subspace_sum)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Private substitution and integer-bridge helpers -/

private theorem zt_toZ_ofNat_zero {m : ℕ} {Δ : List (Fm PTm m)} :
    ZT.toZ Δ (ZT.ofNat zero) = 0 := by
  simp only [ZT.ofNat, ZT.toZ, LeanProofs.IPRA.Q.mk_zero, map_zero, sub_self]

private theorem zt_toZ_ofNat_one {m : ℕ} {Δ : List (Fm PTm m)} :
    ZT.toZ Δ (ZT.ofNat one) = 1 := by
  simp only [ZT.ofNat, ZT.toZ, one, LeanProofs.IPRA.Q.mk_succ, LeanProofs.IPRA.Q.mk_zero,
    map_add, map_zero, map_one, sub_zero]
  ring

private theorem zt_toZ_ofNat_mul {m : ℕ} {Δ : List (Fm PTm m)} (a b : PTm m) :
    ZT.toZ Δ (ZT.ofNat (a * b)) = ZT.toZ Δ (ZT.ofNat a) * ZT.toZ Δ (ZT.ofNat b) := by
  simp only [ZT.ofNat, ZT.toZ, LeanProofs.IPRA.Q.mk_mul, LeanProofs.IPRA.Q.mk_zero,
    map_mul, map_zero, sub_zero]

private theorem zt_toZ_ofNat_congr {m : ℕ} {Δ : List (Fm PTm m)} {a b : PTm m}
    (h : Δ ⊢[PRAAx] a ≐ b) :
    ZT.toZ Δ (ZT.ofNat a) = ZT.toZ Δ (ZT.ofNat b) := by
  simp only [ZT.ofNat, ZT.toZ, natEq h]

private theorem inst_up_shift {m : ℕ} (t : PTm m) (u : PTm (m + 1)) :
    Syn.subst (Syn.inst u) (Syn.subst (Syn.up (fun i => var i.succ)) (Syn.subst (fun i => var i.succ) t)) = Syn.shift t := by
  rw [Syn.subst_subst, Syn.subst_subst]
  simp only [Syn.shift]
  congr 1

private theorem inst_up_up_shift {m : ℕ} (t : PTm m) (u : PTm (m + 1)) :
    Syn.subst (Syn.up (Syn.inst u))
      (Syn.subst (Syn.up (Syn.up (fun i => var i.succ)))
        (Syn.subst (fun i => var i.succ) (Syn.subst (fun i => var i.succ) t))) =
    Syn.shift (Syn.shift t) := by
  simp only [Syn.shift, Syn.subst_subst]
  congr 1

private theorem zb_mk_val {m : ℕ} (v : ZT 2) (i x : PTm m) :
    (⟨v.pos, v.neg⟩ : ZB).val i x = v.subst ![i, x] := rfl

private theorem zb3_mk_val {m : ℕ} (v : ZT 3) (i j x : PTm m) :
    (⟨v.pos, v.neg⟩ : ZB3).val i j x = v.subst ![i, j, x] := rfl

private theorem vec3_two {α : Type*} (a b c : α) : (![a, b, c] : Fin 3 → α) 2 = c := rfl

private theorem inst2_var01 {m : ℕ} (b : PTm 2) (u y : PTm m) :
    Syn.subst ![u, y] (inst2 b (var 0) (var 1)) = inst2 b u y := by
  simp only [inst2, Syn.subst_subst]; congr 1; funext i; fin_cases i <;> rfl

private theorem subst_one_local {k r : ℕ} (σ : Fin k → PTm r) :
    Syn.subst σ (one : PTm k) = one := by
  simp only [one, PTm.subst_succ, PTm.subst_zero]

private theorem zt_eq_of_sum_zero {v : PTm 2} {M u x : PTm n}
    (hS : Γ ⊢[PRAAx] ap2 (sumF v) M x ≐ zero) (hu : Γ ⊢[PRAAx] lt u M) :
    Γ ⊢[PRAAx] inst2 v u x ≐ zero :=
  sum_zero_elim v hS hu

private theorem eq_of_monus_one_eqb_zero {a b : PTm n}
    (h : Γ ⊢[PRAAx] monus one (eqb a b) ≐ zero) :
    Γ ⊢[PRAAx] a ≐ b := by
  refine .orE (eq_or_ne a b) Prf.hyp0 ?_
  have hne : neg (a ≐ b) :: Γ ⊢[PRAAx] neg (a ≐ b) := Prf.hyp0
  have h1 : neg (a ≐ b) :: Γ ⊢[PRAAx] (one : PTm n) ≐ zero :=
    (monus_zero one).eqSymm.eqTrans ((congrMonus (.eqRefl one) (eqb_of_ne hne)).eqSymm.eqTrans h.wk)
  exact .botE _ (succ_ne_zero (a := zero) h1)

private theorem monus_one_eqb_zero_of_eq {a b : PTm n}
    (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] monus one (eqb a b) ≐ zero :=
  (congrMonus (.eqRefl one) (eqb_of_eq h)).eqTrans (monus_self one)

private theorem congrEqb {a₁ a₂ b₁ b₂ : PTm n}
    (ha : Γ ⊢[PRAAx] a₁ ≐ a₂) (hb : Γ ⊢[PRAAx] b₁ ≐ b₂) :
    Γ ⊢[PRAAx] eqb a₁ b₁ ≐ eqb a₂ b₂ := by
  ipra_congr (eqb (var 0) (var 1) : PTm 2) with [ha, hb] using [subst_eqb]

private theorem congrInst3_local (f : PTm 3) {a₁ a₂ b₁ b₂ c₁ c₂ : PTm n}
    (ha : Γ ⊢[PRAAx] a₁ ≐ a₂) (hb : Γ ⊢[PRAAx] b₁ ≐ b₂) (hc : Γ ⊢[PRAAx] c₁ ≐ c₂) :
    Γ ⊢[PRAAx] inst3 f a₁ b₁ c₁ ≐ inst3 f a₂ b₂ c₂ := by
  ipra_congr (inst3 f (var 0) (var 1) (var 2)) with [ha, hb, hc] using [subst_inst3]

private theorem congrPairT {a₁ a₂ b₁ b₂ : PTm n}
    (ha : Γ ⊢[PRAAx] a₁ ≐ a₂) (hb : Γ ⊢[PRAAx] b₁ ≐ b₂) :
    Γ ⊢[PRAAx] pairT a₁ b₁ ≐ pairT a₂ b₂ := by
  ipra_congr (pairT (var 0) (var 1) : PTm 2) with [ha, hb] using [subst_pairT]

private theorem zt_val_congr {f : ZB} {i₁ i₂ x₁ x₂ : PTm n}
    (hi : Γ ⊢[PRAAx] i₁ ≐ i₂) (hx : Γ ⊢[PRAAx] x₁ ≐ x₂) :
    Γ ⊢[PRAAx] ZT.eq (f.val i₁ x₁) (f.val i₂ x₂) :=
  ZT.derive (ZB.toZ_val_congr f hi hx)

private theorem zb3_subst_val {k r : ℕ} (σ : Fin k → PTm r) (f : ZB3) (i j x : PTm k) :
    (f.val i j x).subst σ = f.val (Syn.subst σ i) (Syn.subst σ j) (Syn.subst σ x) := by
  simp only [ZB3.val, ZT.subst, subst_inst3]

private theorem zb3_val_congr {f : ZB3} {i₁ i₂ j₁ j₂ x₁ x₂ : PTm n}
    (hi : Γ ⊢[PRAAx] i₁ ≐ i₂) (hj : Γ ⊢[PRAAx] j₁ ≐ j₂) (hx : Γ ⊢[PRAAx] x₁ ≐ x₂) :
    Γ ⊢[PRAAx] ZT.eq (f.val i₁ j₁ x₁) (f.val i₂ j₂ x₂) := by
  have hp := congrInst3_local f.pos hi hj hx
  have hn := congrInst3_local f.neg hi hj hx
  exact ZT.derive (by simp only [ZB3.val, ZT.toZ, natEq hp, natEq hn])

/-! ## Core definitions for finite posets on `[0, N)` -/

/-- Summand body `(u, ⟨w, x⟩) ↦ leR(u, w, x) · f(u, x)`. -/
def posetSumBody (leR : PTm 3) (f : ZB) : ZB :=
  let v := ZT.ofNat (inst3 leR (var 0) (fstT (var 1)) (sndT (var 1))) * f.val (var 0) (sndT (var 1))
  ⟨v.pos, v.neg⟩

/-- Lower-interval signed sum `∑_{u < M} leR(u, w, x) · f(u, x)`. -/
def posetSum (leR : PTm 3) (f : ZB) (M w x : PTm n) : ZT n :=
  (posetSumBody leR f).sum M (pairT w x)

@[simp] theorem subst_posetSum {k : ℕ} (σ : Fin n → PTm k) (leR : PTm 3) (f : ZB) (M w x : PTm n) :
    (posetSum leR f M w x).subst σ =
      posetSum leR f (Syn.subst σ M) (Syn.subst σ w) (Syn.subst σ x) := by
  simp only [posetSum, ZB.subst_sum, subst_pairT]

/-- Topological ordering of `[0, N)`: `w < u < N` implies `leR(u, w, x) = 0`. -/
def topOrder (leR : PTm 3) (N x : PTm n) : Fm PTm n :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    Fm.all (lt (var 0) (Syn.shift (Syn.shift N)) ⟶
      lt (var 0) (var 1) ⟶
      inst3 leR (var 1) (var 0) (Syn.shift (Syn.shift x)) ≐ zero))

/-- Reflexivity of `leR` on `[0, N)`: `leR(w, w, x) = 1` for all `w < N`. -/
def posetRefl (leR : PTm 3) (N x : PTm n) : Fm PTm n :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    inst3 leR (var 0) (var 0) (Syn.shift x) ≐ one)

/-- Defining equation of the Möbius function `μ` from `0` on `[0, N)`:
`∑_{u < N} leR(u, w, x) · μ(u, x) = [w = 0]` for all `w < N`. -/
def isPosetMobius (leR : PTm 3) (μ : ZB) (N x : PTm n) : Fm PTm n :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    ZT.eq (posetSum leR μ (Syn.shift N) (var 0) (Syn.shift x)) (ZT.ofNat (eqb (var 0) zero)))

private theorem subst_topOrder {k : ℕ} (σ : Fin n → PTm k) (leR : PTm 3) (N x : PTm n) :
    (topOrder leR N x).subst σ = topOrder leR (Syn.subst σ N) (Syn.subst σ x) := by
  have hup0 : Syn.up (Syn.up σ) 0 = var 0 := rfl
  have hup1 : Syn.up (Syn.up σ) 1 = var 1 := by simp [Syn.up, Syn.shift]
  simp only [topOrder, Fm.subst_all, Fm.subst_imp, Fm.subst_eq, subst_lt, subst_inst3,
    PTm.subst_zero, Syn.subst_var, Syn.up_zero, hup0, hup1, Syn.subst_up_shift]

private theorem subst_posetRefl {k : ℕ} (σ : Fin n → PTm k) (leR : PTm 3) (N x : PTm n) :
    (posetRefl leR N x).subst σ = posetRefl leR (Syn.subst σ N) (Syn.subst σ x) := by
  simp only [posetRefl, Fm.subst_all, Fm.subst_imp, Fm.subst_eq, subst_lt, subst_inst3,
    subst_one_local, Syn.subst_var, Syn.up_zero, Syn.subst_up_shift]

private theorem subst_isPosetMobius {k : ℕ} (σ : Fin n → PTm k) (leR : PTm 3) (μ : ZB) (N x : PTm n) :
    (isPosetMobius leR μ N x).subst σ = isPosetMobius leR μ (Syn.subst σ N) (Syn.subst σ x) := by
  simp only [isPosetMobius, Fm.subst_all, Fm.subst_imp, ZT.subst_eq, subst_lt, subst_posetSum,
    ZT.subst_ofNat, subst_eqb, PTm.subst_zero, Syn.subst_var, Syn.up_zero, Syn.subst_up_shift]

private theorem topOrder_at {leR : PTm 3} {N x u w : PTm n}
    (h : Γ ⊢[PRAAx] topOrder leR N x)
    (hu : Γ ⊢[PRAAx] lt u N) (hw : Γ ⊢[PRAAx] lt w N) (hwu : Γ ⊢[PRAAx] lt w u) :
    Γ ⊢[PRAAx] inst3 leR u w x ≐ zero := by
  have h1 : Γ ⊢[PRAAx] lt u N ⟶ Fm.all (lt (var 0) (Syn.shift N) ⟶
      lt (var 0) (Syn.shift u) ⟶ inst3 leR (Syn.shift u) (var 0) (Syn.shift x) ≐ zero) := by
    have h0 := h.allE u
    have hup1 : Syn.up (Syn.inst u) 1 = Syn.shift u := by simp [Syn.up, Syn.inst, Syn.shift]
    simpa only [topOrder, Fm.subst_imp, Fm.subst_all, Fm.subst_eq, subst_lt, subst_inst3,
      Syn.subst_var, Syn.inst_zero, Syn.up_zero, Syn.subst_inst_shift, Syn.shift_subst,
      Syn.subst_up_shift, PTm.subst_zero, hup1] using h0
  have h2 := h1.impE hu
  have h3 : Γ ⊢[PRAAx] lt w N ⟶ lt w u ⟶ inst3 leR u w x ≐ zero := by
    simpa only [Fm.subst_imp, Fm.subst_eq, subst_lt, subst_inst3,
      Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift, PTm.subst_zero] using h2.allE w
  exact (h3.impE hw).impE hwu

private theorem posetRefl_at {leR : PTm 3} {N x w : PTm n}
    (h : Γ ⊢[PRAAx] posetRefl leR N x) (hw : Γ ⊢[PRAAx] lt w N) :
    Γ ⊢[PRAAx] inst3 leR w w x ≐ one := by
  have h1 : Γ ⊢[PRAAx] lt w N ⟶ inst3 leR w w x ≐ one := by
    simpa only [posetRefl, Fm.subst_imp, Fm.subst_eq, subst_lt, subst_inst3,
      Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift, subst_one_local] using h.allE w
  exact h1.impE hw

private theorem isPosetMobius_at {leR : PTm 3} {μ : ZB} {N x w : PTm n}
    (h : Γ ⊢[PRAAx] isPosetMobius leR μ N x) (hw : Γ ⊢[PRAAx] lt w N) :
    Γ ⊢[PRAAx] ZT.eq (posetSum leR μ N w x) (ZT.ofNat (eqb w zero)) := by
  have h1 : Γ ⊢[PRAAx] lt w N ⟶ ZT.eq (posetSum leR μ N w x) (ZT.ofNat (eqb w zero)) := by
    simpa only [isPosetMobius, Fm.subst_imp, subst_lt, ZT.subst_eq, subst_posetSum,
      ZT.subst_ofNat, subst_eqb, PTm.subst_zero, Syn.subst_var, Syn.inst_zero,
      Syn.subst_inst_shift] using h.allE w
  exact h1.impE hw

/-! ## Section 1: Lower-interval sums and uniqueness of the poset Möbius function -/

/-- Pointwise unfolding of `posetSumBody`. -/
theorem posetSumBody_at (leR : PTm 3) (f : ZB) (u w x : PTm n) :
    Γ ⊢[PRAAx] ZT.eq
      ((posetSumBody leR f).val u (pairT w x))
      (ZT.ofNat (inst3 leR u w x) * f.val u x) := by
  let p := pairT w x
  have hw : Γ ⊢[PRAAx] fstT p ≐ w := fst_pair w x
  have hx : Γ ⊢[PRAAx] sndT p ≐ x := snd_pair w x
  apply ZT.derive
  rw [ZB.val]; dsimp only [posetSumBody]
  change ZT.toZ Γ (ZT.subst ![u, p]
    (ZT.ofNat (inst3 leR (var 0) (fstT (var 1)) (sndT (var 1))) * f.val (var 0) (sndT (var 1)))) = _
  simp only [ZT.subst_mul, ZT.subst_ofNat, subst_inst3, ZB.subst_val, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, ZT.toZ_mul]
  rw [zt_toZ_ofNat_congr (congrInst3_local leR (.eqRefl u) hw hx),
    ZT.toZ_eq (zt_val_congr (.eqRefl u) hx)]

/-- For a topologically ordered relation on `[0, N)`, the lower-interval sum over `[0, M)`
(`w < M ≤ N`) truncates to `[0, w + 1)`. -/
theorem posetSum_eq_prefix (leR : PTm 3) (f : ZB) {M N w x : PTm n}
    (htop : Γ ⊢[PRAAx] topOrder leR N x)
    (hwM : Γ ⊢[PRAAx] lt w M) (hMN : Γ ⊢[PRAAx] le M N) :
    Γ ⊢[PRAAx] ZT.eq (posetSum leR f M w x) (posetSum leR f (succ w) w x) := by
  apply ZT.derive
  have hsplit : Γ ⊢[PRAAx] M ≐ succ w + monus M (succ w) := eq_add_of_le hwM
  rw [posetSum, posetSum, ZB.toZ_sum_bound_congr (posetSumBody leR f) hsplit (pairT w x),
    ZB.toZ_sum_split (posetSumBody leR f) (succ w) (monus M (succ w)) (pairT w x)]
  have htail : ZT.toZ Γ
      ((ZB.offZB (posetSumBody leR f)).sum (monus M (succ w)) (pairT (succ w) (pairT w x))) = 0 := by
    refine ZB.toZ_sum_zero_of_all (ZB.offZB (posetSumBody leR f)) (monus M (succ w))
      (pairT (succ w) (pairT w x)) ?_
    ipra_enter [hk] with [htop, hwM, hMN, hsplit]
      using [ZB.subst_val, ZT.subst_eq, subst_pairT, ZT.subst_ofNat, PTm.subst_zero, subst_topOrder]
    let Δ := lt (var 0) (monus (Syn.subst (fun i => var i.succ) M) (succ (Syn.subst (fun i => var i.succ) w))) ::
      List.map Fm.shift Γ
    let u : PTm (n + 1) := succ (Syn.shift w) + var 0
    have hu_lt_M : Δ ⊢[PRAAx] lt u (Syn.shift M) := by
      have hadd := eq_add_of_le hk
      refine le_of_eq_add (d := monus (monus (Syn.shift M) (succ (Syn.shift w))) (succ (var 0))) ?_
      exact hsplit.eqTrans ((congrAdd (.eqRefl (succ (Syn.shift w))) hadd).eqTrans
        ((add_assoc (succ (Syn.shift w)) (succ (var 0)) _).eqSymm.eqTrans
          (congrAdd (add_succ (succ (Syn.shift w)) (var 0)) (.eqRefl _))))
    have hu_lt_N : Δ ⊢[PRAAx] lt u (Syn.shift N) := le_trans hu_lt_M hMN
    have hw_lt_N : Δ ⊢[PRAAx] lt (Syn.shift w) (Syn.shift N) := le_trans hwM hMN
    have hw_lt_u : Δ ⊢[PRAAx] lt (Syn.shift w) u := le_add_right (succ (Syn.shift w)) (var 0)
    have hzero : Δ ⊢[PRAAx] inst3 leR u (Syn.shift w) (Syn.shift x) ≐ zero :=
      topOrder_at htop hu_lt_N hw_lt_N hw_lt_u
    apply ZT.derive
    have hoff := ZB.offZB_val (Γ := Δ) (posetSumBody leR f) (var 0) (succ (Syn.shift w)) (pairT (Syn.shift w) (Syn.shift x))
    change ZT.toZ Δ ((ZB.offZB (posetSumBody leR f)).val (var 0) (pairT (succ (Syn.shift w)) (pairT (Syn.shift w) (Syn.shift x)))) =
      ZT.toZ Δ (ZT.ofNat zero)
    rw [ZT.toZ_eq hoff,
      ZT.toZ_eq (posetSumBody_at leR f u (Syn.shift w) (Syn.shift x)),
      ZT.toZ_mul, zt_toZ_ofNat_congr hzero, zt_toZ_ofNat_zero]
    ring
  rw [htail, _root_.add_zero]

/-- For a topologically ordered reflexive poset on `[0, N)`, the lower-interval sum at `w < N`
splits into the strict lower interval `[0, w)` plus `f(w, x)`. -/
theorem posetSum_split_top (leR : PTm 3) (f : ZB) {N w x : PTm n}
    (htop : Γ ⊢[PRAAx] topOrder leR N x)
    (hrefl : Γ ⊢[PRAAx] posetRefl leR N x)
    (hw : Γ ⊢[PRAAx] lt w N) :
    Γ ⊢[PRAAx] ZT.eq (posetSum leR f N w x) (posetSum leR f w w x + f.val w x) := by
  apply ZT.derive
  rw [ZT.toZ_eq (posetSum_eq_prefix leR f htop hw (le_refl N)),
    posetSum, ZB.toZ_sum_succ (posetSumBody leR f) w (pairT w x),
    ZT.toZ_eq (posetSumBody_at leR f w w x), ZT.toZ_mul,
    zt_toZ_ofNat_congr (posetRefl_at hrefl hw), zt_toZ_ofNat_one]
  simp only [ZT.toZ_add, posetSum]
  ring

/-- At the bottom element `0 < N`, any poset Möbius function satisfies `μ(0, x) = 1`. -/
theorem posetMobius_at_zero (leR : PTm 3) (μ : ZB) {N x : PTm n}
    (htop : Γ ⊢[PRAAx] topOrder leR N x)
    (hrefl : Γ ⊢[PRAAx] posetRefl leR N x)
    (hμ : Γ ⊢[PRAAx] isPosetMobius leR μ N x)
    (h0 : Γ ⊢[PRAAx] lt zero N) :
    Γ ⊢[PRAAx] ZT.eq (μ.val zero x) (ZT.ofNat one) := by
  apply ZT.derive
  have h1 := ZT.toZ_eq (isPosetMobius_at hμ h0)
  have h2 := ZT.toZ_eq (posetSum_split_top leR μ htop hrefl h0)
  rw [ZT.toZ_add] at h2
  have hz0 : ZT.toZ Γ (posetSum leR μ zero zero x) = 0 := ZB.toZ_sum_zero (posetSumBody leR μ) (pairT zero x)
  rw [hz0, _root_.zero_add] at h2
  rw [zt_toZ_ofNat_congr (eqb_of_eq (.eqRefl zero)), zt_toZ_ofNat_one] at h1
  rw [← h2, h1, zt_toZ_ofNat_one]

/-- **Uniqueness of the poset Möbius function** on any topologically ordered reflexive finite
poset `[0, N)`: two solutions to `∑_{u < N} leR(u, w) μ(u) = [w = 0]` agree on all `w < N`. -/
theorem posetMobius_unique (leR : PTm 3) (μ₁ μ₂ : ZB) {N w x : PTm n}
    (htop : Γ ⊢[PRAAx] topOrder leR N x)
    (hrefl : Γ ⊢[PRAAx] posetRefl leR N x)
    (hμ₁ : Γ ⊢[PRAAx] isPosetMobius leR μ₁ N x)
    (hμ₂ : Γ ⊢[PRAAx] isPosetMobius leR μ₂ N x)
    (hw : Γ ⊢[PRAAx] lt w N) :
    Γ ⊢[PRAAx] ZT.eq (μ₁.val w x) (μ₂.val w x) := by
  let v : PTm 2 := monus one (eqb
    (inst2 μ₁.pos (var 0) (var 1) + inst2 μ₂.neg (var 0) (var 1))
    (inst2 μ₂.pos (var 0) (var 1) + inst2 μ₁.neg (var 0) (var 1)))
  have hv_at : ∀ {m : ℕ} (u y : PTm m),
      inst2 v u y = monus one (eqb ((μ₁.val u y).pos + (μ₂.val u y).neg) ((μ₂.val u y).pos + (μ₁.val u y).neg)) := by
    intro m u y
    change Syn.subst ![u, y] v = _
    dsimp only [v]
    simp only [PTm.subst_monus, subst_one_local, subst_eqb, PTm.subst_add, inst2_var01, ZB.val]
  have hall : ∀ (M : PTm n), Γ ⊢[PRAAx] le M N ⟶ ap2 (sumF v) M x ≐ zero := by
    intro M
    ipra_induct M using [Fm.subst_imp, subst_le, Fm.subst_eq, subst_ap2, PTm.subst_zero]
    · exact .impI (sum_zero v x)
    · ipra_step [ih] with [htop, hrefl, hμ₁, hμ₂]
        using [Fm.subst_imp, subst_le, Fm.subst_eq, subst_ap2, PTm.subst_zero,
               subst_topOrder, subst_posetRefl, subst_isPosetMobius]
      refine .impI ?_
      let N' : PTm (n + 1) := Syn.subst (fun i => var i.succ) N
      let x' : PTm (n + 1) := Syn.subst (fun i => var i.succ) x
      let Δ := le (succ (var 0)) N' ::
        (le (var 0) N' ⟶ ap2 (sumF v) (var 0) x' ≐ zero) :: List.map Fm.shift Γ
      have hlt : Δ ⊢[PRAAx] lt (var 0) N' := Prf.hyp0
      have hle : Δ ⊢[PRAAx] le (var 0) N' := le_trans (le_succ_self (var 0)) hlt
      have hS : Δ ⊢[PRAAx] ap2 (sumF v) (var 0) x' ≐ zero := ih.wk.impE hle
      have hsub_eq : ZT.toZ Δ (posetSum leR μ₁ (var 0) (var 0) x') =
          ZT.toZ Δ (posetSum leR μ₂ (var 0) (var 0) x') := by
        refine ZB.toZ_sum_congr (posetSumBody leR μ₁) (posetSumBody leR μ₂)
          (pairT (var 0) x') (pairT (var 0) x') (var 0) ?_
        ipra_enter [hu] with [hS] using [ZB.subst_val, ZT.subst_eq, subst_pairT]
        have hv0 : _ ⊢[PRAAx] inst2 v (var 0) (Syn.shift x') ≐ zero :=
          zt_eq_of_sum_zero hS hu
        rw [hv_at] at hv0
        have heq_μ : _ ⊢[PRAAx] ZT.eq (μ₁.val (var 0) (Syn.shift x')) (μ₂.val (var 0) (Syn.shift x')) :=
          eq_of_monus_one_eqb_zero hv0
        apply ZT.derive
        change ZT.toZ _ ((posetSumBody leR μ₁).val (var 0) (pairT (var 1) (Syn.shift x'))) =
          ZT.toZ _ ((posetSumBody leR μ₂).val (var 0) (pairT (var 1) (Syn.shift x')))
        rw [ZT.toZ_eq (posetSumBody_at leR μ₁ (var 0) (var 1) (Syn.shift x')),
          ZT.toZ_eq (posetSumBody_at leR μ₂ (var 0) (var 1) (Syn.shift x')),
          ZT.toZ_mul, ZT.toZ_mul, ZT.toZ_eq heq_μ]
      have hμ_eq : Δ ⊢[PRAAx] ZT.eq (μ₁.val (var 0) x') (μ₂.val (var 0) x') := by
        apply ZT.derive
        have h1 := ZT.toZ_eq (isPosetMobius_at (by simpa only [subst_isPosetMobius] using hμ₁.wk) hlt)
        have h2 := ZT.toZ_eq (isPosetMobius_at (by simpa only [subst_isPosetMobius] using hμ₂.wk) hlt)
        have hs1 := ZT.toZ_eq (posetSum_split_top leR μ₁
          (by simpa only [subst_topOrder] using htop.wk) (by simpa only [subst_posetRefl] using hrefl.wk) hlt)
        have hs2 := ZT.toZ_eq (posetSum_split_top leR μ₂
          (by simpa only [subst_topOrder] using htop.wk) (by simpa only [subst_posetRefl] using hrefl.wk) hlt)
        rw [ZT.toZ_add] at hs1 hs2
        linear_combination h1 - h2 - hs1 + hs2 - hsub_eq
      have hvt : Δ ⊢[PRAAx] inst2 v (var 0) x' ≐ zero := by
        rw [hv_at]
        exact monus_one_eqb_zero_of_eq hμ_eq
      exact (sum_succ' v (var 0) x').eqTrans ((congrAdd hS hvt).eqTrans (add_zero zero))
  have hN : Γ ⊢[PRAAx] ap2 (sumF v) N x ≐ zero := (hall N).impE (le_refl N)
  have hvw : Γ ⊢[PRAAx] inst2 v w x ≐ zero := zt_eq_of_sum_zero hN hw
  rw [hv_at] at hvw
  exact eq_of_monus_one_eqb_zero hvw

/-! ## Section 2: General finite poset Möbius inversion -/

/-- Summand body `(v, ⟨w, x⟩) ↦ leR(v, w, x) · μ(v, w, x) · g(v, x)`. -/
def posetMobiusInvBody (leR : PTm 3) (μ : ZB3) (g : ZB) : ZB :=
  let v := ZT.ofNat (inst3 leR (var 0) (fstT (var 1)) (sndT (var 1))) *
    μ.val (var 0) (fstT (var 1)) (sndT (var 1)) *
    g.val (var 0) (sndT (var 1))
  ⟨v.pos, v.neg⟩

/-- Left orthogonality summand body `(v, ⟨u, ⟨w, x⟩⟩) ↦ leR(u, v, x) · leR(v, w, x) · μ(v, w, x)`. -/
def posetOrthLeftBody (leR : PTm 3) (μ : ZB3) : ZB :=
  let v := ZT.ofNat (inst3 leR (fstT (var 1)) (var 0) (sndT (sndT (var 1))) *
      inst3 leR (var 0) (fstT (sndT (var 1))) (sndT (sndT (var 1)))) *
    μ.val (var 0) (fstT (sndT (var 1))) (sndT (sndT (var 1)))
  ⟨v.pos, v.neg⟩

/-- Right orthogonality summand body `(v, ⟨u, ⟨w, x⟩⟩) ↦ leR(u, v, x) · leR(v, w, x) · μ(u, v, x)`. -/
def posetOrthRightBody (leR : PTm 3) (μ : ZB3) : ZB :=
  let v := ZT.ofNat (inst3 leR (fstT (var 1)) (var 0) (sndT (sndT (var 1))) *
      inst3 leR (var 0) (fstT (sndT (var 1))) (sndT (sndT (var 1)))) *
    μ.val (fstT (var 1)) (var 0) (sndT (sndT (var 1)))
  ⟨v.pos, v.neg⟩

/-- Left orthogonality: `∑_{v < N} leR(u, v, x) · leR(v, w, x) · μ(v, w, x) = [u = w]`. -/
def isPosetOrthLeft (leR : PTm 3) (μ : ZB3) (N x : PTm n) : Fm PTm n :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    Fm.all (lt (var 0) (Syn.shift (Syn.shift N)) ⟶
      ZT.eq ((posetOrthLeftBody leR μ).sum (Syn.shift (Syn.shift N))
        (pairT (var 1) (pairT (var 0) (Syn.shift (Syn.shift x)))))
        (ZT.ofNat (eqb (var 1) (var 0)))))

/-- Right orthogonality: `∑_{v < N} leR(u, v, x) · leR(v, w, x) · μ(u, v, x) = [u = w]`. -/
def isPosetOrthRight (leR : PTm 3) (μ : ZB3) (N x : PTm n) : Fm PTm n :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    Fm.all (lt (var 0) (Syn.shift (Syn.shift N)) ⟶
      ZT.eq ((posetOrthRightBody leR μ).sum (Syn.shift (Syn.shift N))
        (pairT (var 1) (pairT (var 0) (Syn.shift (Syn.shift x)))))
        (ZT.ofNat (eqb (var 1) (var 0)))))

private theorem subst_isPosetOrthLeft {k : ℕ} (σ : Fin n → PTm k) (leR : PTm 3) (μ : ZB3) (N x : PTm n) :
    (isPosetOrthLeft leR μ N x).subst σ = isPosetOrthLeft leR μ (Syn.subst σ N) (Syn.subst σ x) := by
  have hup0 : Syn.up (Syn.up σ) 0 = var 0 := rfl
  have hup1 : Syn.up (Syn.up σ) 1 = var 1 := by simp [Syn.up, Syn.shift]
  simp only [isPosetOrthLeft, Fm.subst_all, Fm.subst_imp, ZT.subst_eq, subst_lt, ZB.subst_sum,
    subst_pairT, ZT.subst_ofNat, subst_eqb, Syn.subst_var, Syn.up_zero, hup0, hup1, Syn.subst_up_shift]

private theorem subst_isPosetOrthRight {k : ℕ} (σ : Fin n → PTm k) (leR : PTm 3) (μ : ZB3) (N x : PTm n) :
    (isPosetOrthRight leR μ N x).subst σ = isPosetOrthRight leR μ (Syn.subst σ N) (Syn.subst σ x) := by
  have hup0 : Syn.up (Syn.up σ) 0 = var 0 := rfl
  have hup1 : Syn.up (Syn.up σ) 1 = var 1 := by simp [Syn.up, Syn.shift]
  simp only [isPosetOrthRight, Fm.subst_all, Fm.subst_imp, ZT.subst_eq, subst_lt, ZB.subst_sum,
    subst_pairT, ZT.subst_ofNat, subst_eqb, Syn.subst_var, Syn.up_zero, hup0, hup1, Syn.subst_up_shift]

private theorem isPosetOrthLeft_at {leR : PTm 3} {μ : ZB3} {N x u w : PTm n}
    (h : Γ ⊢[PRAAx] isPosetOrthLeft leR μ N x)
    (hu : Γ ⊢[PRAAx] lt u N) (hw : Γ ⊢[PRAAx] lt w N) :
    Γ ⊢[PRAAx] ZT.eq ((posetOrthLeftBody leR μ).sum N (pairT u (pairT w x))) (ZT.ofNat (eqb u w)) := by
  have hup1 : Syn.up (Syn.inst u) 1 = Syn.shift u := by simp [Syn.up, Syn.inst, Syn.shift]
  have h1 : Γ ⊢[PRAAx] lt u N ⟶ Fm.all (lt (var 0) (Syn.shift N) ⟶
      ZT.eq ((posetOrthLeftBody leR μ).sum (Syn.shift N) (pairT (Syn.shift u) (pairT (var 0) (Syn.shift x))))
        (ZT.ofNat (eqb (Syn.shift u) (var 0)))) := by
    simpa only [isPosetOrthLeft, Fm.subst_imp, Fm.subst_all, ZT.subst_eq, subst_lt, ZB.subst_sum,
      subst_pairT, ZT.subst_ofNat, subst_eqb, Syn.subst_var, Syn.inst_zero, Syn.up_zero,
      Syn.subst_inst_shift, Syn.shift_subst, Syn.subst_up_shift, hup1] using h.allE u
  have h2 := h1.impE hu
  have h3 : Γ ⊢[PRAAx] lt w N ⟶
      ZT.eq ((posetOrthLeftBody leR μ).sum N (pairT u (pairT w x))) (ZT.ofNat (eqb u w)) := by
    simpa only [Fm.subst_imp, ZT.subst_eq, subst_lt, ZB.subst_sum, subst_pairT, ZT.subst_ofNat,
      subst_eqb, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using h2.allE w
  exact h3.impE hw

private theorem isPosetOrthRight_at {leR : PTm 3} {μ : ZB3} {N x u w : PTm n}
    (h : Γ ⊢[PRAAx] isPosetOrthRight leR μ N x)
    (hu : Γ ⊢[PRAAx] lt u N) (hw : Γ ⊢[PRAAx] lt w N) :
    Γ ⊢[PRAAx] ZT.eq ((posetOrthRightBody leR μ).sum N (pairT u (pairT w x))) (ZT.ofNat (eqb u w)) := by
  have hup1 : Syn.up (Syn.inst u) 1 = Syn.shift u := by simp [Syn.up, Syn.inst, Syn.shift]
  have h1 : Γ ⊢[PRAAx] lt u N ⟶ Fm.all (lt (var 0) (Syn.shift N) ⟶
      ZT.eq ((posetOrthRightBody leR μ).sum (Syn.shift N) (pairT (Syn.shift u) (pairT (var 0) (Syn.shift x))))
        (ZT.ofNat (eqb (Syn.shift u) (var 0)))) := by
    simpa only [isPosetOrthRight, Fm.subst_imp, Fm.subst_all, ZT.subst_eq, subst_lt, ZB.subst_sum,
      subst_pairT, ZT.subst_ofNat, subst_eqb, Syn.subst_var, Syn.inst_zero, Syn.up_zero,
      Syn.subst_inst_shift, Syn.shift_subst, Syn.subst_up_shift, hup1] using h.allE u
  have h2 := h1.impE hu
  have h3 : Γ ⊢[PRAAx] lt w N ⟶
      ZT.eq ((posetOrthRightBody leR μ).sum N (pairT u (pairT w x))) (ZT.ofNat (eqb u w)) := by
    simpa only [Fm.subst_imp, ZT.subst_eq, subst_lt, ZB.subst_sum, subst_pairT, ZT.subst_ofNat,
      subst_eqb, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using h2.allE w
  exact h3.impE hw

private theorem posetMobiusInvBody_at (leR : PTm 3) (μ : ZB3) (g : ZB) (v w x : PTm n) :
    Γ ⊢[PRAAx] ZT.eq
      ((posetMobiusInvBody leR μ g).val v (pairT w x))
      (ZT.ofNat (inst3 leR v w x) * μ.val v w x * g.val v x) := by
  have hw : Γ ⊢[PRAAx] fstT (pairT w x) ≐ w := fst_pair w x
  have hx : Γ ⊢[PRAAx] sndT (pairT w x) ≐ x := snd_pair w x
  apply ZT.derive
  rw [posetMobiusInvBody, zb_mk_val]
  simp only [ZT.subst_mul, ZT.subst_ofNat, subst_inst3, zb3_subst_val, ZB.subst_val,
    subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, ZT.toZ_mul]
  rw [zt_toZ_ofNat_congr (congrInst3_local leR (.eqRefl v) hw hx),
    ZT.toZ_eq (zb3_val_congr (.eqRefl v) hw hx),
    ZT.toZ_eq (zt_val_congr (.eqRefl v) hx)]

private theorem posetOrthLeftBody_at (leR : PTm 3) (μ : ZB3) (v u w x : PTm n) :
    Γ ⊢[PRAAx] ZT.eq
      ((posetOrthLeftBody leR μ).val v (pairT u (pairT w x)))
      (ZT.ofNat (inst3 leR u v x * inst3 leR v w x) * μ.val v w x) := by
  let p := pairT u (pairT w x)
  have hu : Γ ⊢[PRAAx] fstT p ≐ u := fst_pair u (pairT w x)
  have hwx : Γ ⊢[PRAAx] sndT p ≐ pairT w x := snd_pair u (pairT w x)
  have hw : Γ ⊢[PRAAx] fstT (sndT p) ≐ w := (congrFst hwx).eqTrans (fst_pair w x)
  have hx : Γ ⊢[PRAAx] sndT (sndT p) ≐ x := (congrSnd hwx).eqTrans (snd_pair w x)
  apply ZT.derive
  rw [posetOrthLeftBody, zb_mk_val]
  simp only [ZT.subst_mul, ZT.subst_ofNat, PTm.subst_mul, subst_inst3, zb3_subst_val,
    subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, ZT.toZ_mul]
  rw [zt_toZ_ofNat_congr (congrMul (congrInst3_local leR hu (.eqRefl v) hx)
      (congrInst3_local leR (.eqRefl v) hw hx)),
    ZT.toZ_eq (zb3_val_congr (.eqRefl v) hw hx)]

private theorem posetOrthRightBody_at (leR : PTm 3) (μ : ZB3) (v u w x : PTm n) :
    Γ ⊢[PRAAx] ZT.eq
      ((posetOrthRightBody leR μ).val v (pairT u (pairT w x)))
      (ZT.ofNat (inst3 leR u v x * inst3 leR v w x) * μ.val u v x) := by
  let p := pairT u (pairT w x)
  have hu : Γ ⊢[PRAAx] fstT p ≐ u := fst_pair u (pairT w x)
  have hwx : Γ ⊢[PRAAx] sndT p ≐ pairT w x := snd_pair u (pairT w x)
  have hw : Γ ⊢[PRAAx] fstT (sndT p) ≐ w := (congrFst hwx).eqTrans (fst_pair w x)
  have hx : Γ ⊢[PRAAx] sndT (sndT p) ≐ x := (congrSnd hwx).eqTrans (snd_pair w x)
  apply ZT.derive
  rw [posetOrthRightBody, zb_mk_val]
  simp only [ZT.subst_mul, ZT.subst_ofNat, PTm.subst_mul, subst_inst3, zb3_subst_val,
    subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, ZT.toZ_mul]
  rw [zt_toZ_ofNat_congr (congrMul (congrInst3_local leR hu (.eqRefl v) hx)
      (congrInst3_local leR (.eqRefl v) hw hx)),
    ZT.toZ_eq (zb3_val_congr hu (.eqRefl v) hx)]

/-- **General finite poset Möbius inversion (forward)**:
if `g(v, x) = ∑_{u < N} leR(u, v) f(u, x)` and `∑_{v < N} leR(u, v) leR(v, w) μ(v, w) = [u = w]`,
then `∑_{v < N} leR(v, w) μ(v, w) g(v, x) = f(w, x)`. -/
theorem poset_mobius_inversion_forward (leR : PTm 3) (μ : ZB3) (f g : ZB) {N w x : PTm n}
    (hw : Γ ⊢[PRAAx] lt w N)
    (hg : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      ZT.eq (g.val (var 0) (Syn.shift x)) (posetSum leR f (Syn.shift N) (var 0) (Syn.shift x))))
    (horth : Γ ⊢[PRAAx] isPosetOrthLeft leR μ N x) :
    Γ ⊢[PRAAx] ZT.eq ((posetMobiusInvBody leR μ g).sum N (pairT w x)) (f.val w x) := by
  let z := pairT w x
  let dbl : ZB3 :=
    let v := ZT.ofNat (inst3 leR (var 1) (var 0) (sndT (var 2)) *
        inst3 leR (var 0) (fstT (var 2)) (sndT (var 2))) *
      μ.val (var 0) (fstT (var 2)) (sndT (var 2)) *
      f.val (var 1) (sndT (var 2))
    ⟨v.pos, v.neg⟩
  let rhsB : ZB :=
    let v := f.val (var 0) (sndT (var 1)) * ZT.ofNat (eqb (var 0) (fstT (var 1)))
    ⟨v.pos, v.neg⟩
  have dbl_at : ∀ {m : ℕ} {Δ : List (Fm PTm m)} (v u w' x' : PTm m),
      Δ ⊢[PRAAx] ZT.eq (dbl.val v u (pairT w' x'))
        (ZT.ofNat (inst3 leR u v x' * inst3 leR v w' x') * μ.val v w' x' * f.val u x') := by
    intro m Δ v u w' x'
    have hw' : Δ ⊢[PRAAx] fstT (pairT w' x') ≐ w' := fst_pair w' x'
    have hx' : Δ ⊢[PRAAx] sndT (pairT w' x') ≐ x' := snd_pair w' x'
    apply ZT.derive
    rw [zb3_mk_val]
    simp only [ZT.subst_mul, ZT.subst_ofNat, PTm.subst_mul, subst_inst3, zb3_subst_val,
      ZB.subst_val, subst_fstT, subst_sndT, Syn.subst_var,
      Matrix.cons_val_zero, Matrix.cons_val_one, vec3_two, ZT.toZ_mul]
    rw [zt_toZ_ofNat_congr (congrMul (congrInst3_local leR (.eqRefl u) (.eqRefl v) hx')
        (congrInst3_local leR (.eqRefl v) hw' hx')),
      ZT.toZ_eq (zb3_val_congr (.eqRefl v) hw' hx'),
      ZT.toZ_eq (zt_val_congr (.eqRefl u) hx')]
  have rhsB_at : ∀ {m : ℕ} {Δ : List (Fm PTm m)} (u w' x' : PTm m),
      Δ ⊢[PRAAx] ZT.eq (rhsB.val u (pairT w' x'))
        (f.val u x' * ZT.ofNat (eqb u w')) := by
    intro m Δ u w' x'
    have hw' : Δ ⊢[PRAAx] fstT (pairT w' x') ≐ w' := fst_pair w' x'
    have hx' : Δ ⊢[PRAAx] sndT (pairT w' x') ≐ x' := snd_pair w' x'
    apply ZT.derive
    rw [zb_mk_val]
    simp only [ZT.subst_mul, ZB.subst_val, ZT.subst_ofNat, subst_eqb, subst_fstT, subst_sndT,
      Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, ZT.toZ_mul]
    rw [ZT.toZ_eq (zt_val_congr (.eqRefl u) hx'),
      zt_toZ_ofNat_congr (congrEqb (.eqRefl u) hw')]
  apply ZT.derive
  have h1 : ZT.toZ Γ ((posetMobiusInvBody leR μ g).sum N z) = ZT.toZ Γ (dbl.rows.sum N (pairT N z)) := by
    refine ZB.toZ_sum_congr (posetMobiusInvBody leR μ g) dbl.rows z (pairT N z) N ?_
    ipra_enter [hv] with [hg] using [ZB.subst_val, ZT.subst_eq, subst_pairT]
    let Δ := lt (var 0) (Syn.subst (fun i => var i.succ) N) :: List.map Fm.shift Γ
    have hgv : Δ ⊢[PRAAx] ZT.eq (g.val (var 0) (Syn.shift x))
        (posetSum leR f (Syn.shift N) (var 0) (Syn.shift x)) := by
      have h0 : Δ ⊢[PRAAx] lt (var 0) (Syn.shift N) ⟶
          ZT.eq (g.val (var 0) (Syn.shift x)) (posetSum leR f (Syn.shift N) (var 0) (Syn.shift x)) := by
        simpa only [Fm.subst_imp, subst_lt, ZT.subst_eq, ZB.subst_val, subst_posetSum,
          Syn.subst_var, Syn.inst_zero, inst_up_shift] using hg.allE (var 0)
      exact h0.impE hv
    apply ZT.derive
    simp only [z, subst_pairT]
    change ZT.toZ Δ ((posetMobiusInvBody leR μ g).val (var 0) (pairT (Syn.shift w) (Syn.shift x))) =
      ZT.toZ Δ (dbl.rows.val (var 0) (pairT (Syn.shift N) (pairT (Syn.shift w) (Syn.shift x))))
    rw [ZT.toZ_eq (posetMobiusInvBody_at leR μ g (var 0) (Syn.shift w) (Syn.shift x)),
      ZT.toZ_mul, ZT.toZ_eq hgv,
      ZT.toZ_eq (ZB3.rows_val dbl (var 0) (Syn.shift N) (pairT (Syn.shift w) (Syn.shift x))), posetSum]
    refine (ZB.toZ_sum_scale dbl.rowBody (posetSumBody leR f)
      (ZT.ofNat (inst3 leR (var 0) (Syn.shift w) (Syn.shift x)) *
        μ.val (var 0) (Syn.shift w) (Syn.shift x))
      (Syn.shift N) (pairT (var 0) (pairT (Syn.shift w) (Syn.shift x))) (pairT (var 0) (Syn.shift x)) ?_).symm
    ipra_enter [hu] using [ZB.subst_val, ZT.subst_eq, subst_pairT, ZT.subst_mul, zb3_subst_val, ZT.subst_ofNat, subst_inst3]
    let Δ2 := lt (var 0) (Syn.subst (fun i => var i.succ) (Syn.shift N)) :: List.map Fm.shift Δ
    apply ZT.derive
    change ZT.toZ Δ2 (dbl.rowBody.val (var 0) (pairT (var 1) (pairT (Syn.shift (Syn.shift w)) (Syn.shift (Syn.shift x))))) =
      ZT.toZ Δ2 ((ZT.ofNat (inst3 leR (var 1) (Syn.shift (Syn.shift w)) (Syn.shift (Syn.shift x))) *
          μ.val (var 1) (Syn.shift (Syn.shift w)) (Syn.shift (Syn.shift x))) *
        (posetSumBody leR f).val (var 0) (pairT (var 1) (Syn.shift (Syn.shift x))))
    rw [ZT.toZ_eq (ZB3.rowBody_val dbl (var 1) (var 0) (pairT (Syn.shift (Syn.shift w)) (Syn.shift (Syn.shift x)))),
      ZT.toZ_eq (dbl_at (var 1) (var 0) (Syn.shift (Syn.shift w)) (Syn.shift (Syn.shift x)))]
    simp only [ZT.toZ_mul]
    rw [ZT.toZ_eq (posetSumBody_at leR f (var 0) (var 1) (Syn.shift (Syn.shift x)))]
    simp only [ZT.toZ_mul, zt_toZ_ofNat_mul]
    ring
  rw [h1, ZB3.toZ_fubini dbl N N z]
  have h2 : ZT.toZ Γ (dbl.cols.sum N (pairT N z)) = ZT.toZ Γ (rhsB.sum N z) := by
    refine ZB.toZ_sum_congr dbl.cols rhsB (pairT N z) z N ?_
    ipra_enter [hu] with [horth, hw] using [ZB.subst_val, ZT.subst_eq, subst_pairT, subst_isPosetOrthLeft]
    let Δ := lt (var 0) (Syn.subst (fun i => var i.succ) N) :: List.map Fm.shift Γ
    have hinner : Δ ⊢[PRAAx] ZT.eq
        ((posetOrthLeftBody leR μ).sum (Syn.shift N) (pairT (var 0) (pairT (Syn.shift w) (Syn.shift x))))
        (ZT.ofNat (eqb (var 0) (Syn.shift w))) :=
      isPosetOrthLeft_at horth hu hw
    apply ZT.derive
    simp only [z, subst_pairT]
    change ZT.toZ Δ (dbl.cols.val (var 0) (pairT (Syn.shift N) (pairT (Syn.shift w) (Syn.shift x)))) =
      ZT.toZ Δ (rhsB.val (var 0) (pairT (Syn.shift w) (Syn.shift x)))
    rw [ZT.toZ_eq (ZB3.cols_val dbl (var 0) (Syn.shift N) (pairT (Syn.shift w) (Syn.shift x)))]
    have hscale : ZT.toZ Δ (dbl.colBody.sum (Syn.shift N) (pairT (var 0) (pairT (Syn.shift w) (Syn.shift x)))) =
        ZT.toZ Δ (f.val (var 0) (Syn.shift x)) *
          ZT.toZ Δ ((posetOrthLeftBody leR μ).sum (Syn.shift N) (pairT (var 0) (pairT (Syn.shift w) (Syn.shift x)))) := by
      refine ZB.toZ_sum_scale dbl.colBody (posetOrthLeftBody leR μ) (f.val (var 0) (Syn.shift x))
        (Syn.shift N) (pairT (var 0) (pairT (Syn.shift w) (Syn.shift x)))
        (pairT (var 0) (pairT (Syn.shift w) (Syn.shift x))) ?_
      ipra_enter [hv] using [ZB.subst_val, ZT.subst_eq, subst_pairT, ZT.subst_mul]
      let Δ2 := lt (var 0) (Syn.subst (fun i => var i.succ) (Syn.shift N)) :: List.map Fm.shift Δ
      apply ZT.derive
      change ZT.toZ Δ2 (dbl.colBody.val (var 0) (pairT (var 1) (pairT (Syn.shift (Syn.shift w)) (Syn.shift (Syn.shift x))))) =
        ZT.toZ Δ2 (f.val (var 1) (Syn.shift (Syn.shift x)) *
          (posetOrthLeftBody leR μ).val (var 0) (pairT (var 1) (pairT (Syn.shift (Syn.shift w)) (Syn.shift (Syn.shift x)))))
      rw [ZT.toZ_eq (ZB3.colBody_val dbl (var 0) (var 1) (pairT (Syn.shift (Syn.shift w)) (Syn.shift (Syn.shift x)))),
        ZT.toZ_eq (dbl_at (var 0) (var 1) (Syn.shift (Syn.shift w)) (Syn.shift (Syn.shift x)))]
      simp only [ZT.toZ_mul]
      rw [ZT.toZ_eq (posetOrthLeftBody_at leR μ (var 0) (var 1) (Syn.shift (Syn.shift w)) (Syn.shift (Syn.shift x)))]
      simp only [ZT.toZ_mul]
      ring
    rw [hscale, ZT.toZ_eq hinner, ZT.toZ_eq (rhsB_at (var 0) (Syn.shift w) (Syn.shift x)), ZT.toZ_mul]
  rw [h2]
  have hpt : ZT.toZ Γ (rhsB.sum N z) = ZT.toZ Γ (rhsB.val w z) := by
    refine ZB.toZ_sum_point rhsB hw ?_
    ipra_enter [hu, hne] using [ZB.subst_val, ZT.subst_eq, subst_pairT, ZT.subst_ofNat, PTm.subst_zero]
    let Δ := neg (var 0 ≐ Syn.subst (fun i => var i.succ) w) ::
      lt (var 0) (Syn.subst (fun i => var i.succ) N) :: List.map Fm.shift Γ
    have hne' : Δ ⊢[PRAAx] neg (var 0 ≐ Syn.shift w) := hne
    apply ZT.derive
    simp only [z, subst_pairT]
    change ZT.toZ Δ (rhsB.val (var 0) (pairT (Syn.shift w) (Syn.shift x))) =
      ZT.toZ Δ (ZT.ofNat zero)
    rw [ZT.toZ_eq (rhsB_at (var 0) (Syn.shift w) (Syn.shift x)), ZT.toZ_mul,
      zt_toZ_ofNat_congr (eqb_of_ne hne'), zt_toZ_ofNat_zero]
    ring
  rw [hpt, ZT.toZ_eq (rhsB_at w w x), ZT.toZ_mul,
    zt_toZ_ofNat_congr (eqb_of_eq (.eqRefl w)), zt_toZ_ofNat_one]
  ring

/-- **General finite poset Möbius inversion (backward)** — dual of
`poset_mobius_inversion_forward`. -/
theorem poset_mobius_inversion_backward (leR : PTm 3) (μ : ZB3) (f g : ZB) {N w x : PTm n}
    (hw : Γ ⊢[PRAAx] lt w N)
    (hf : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      ZT.eq (f.val (var 0) (Syn.shift x))
        ((posetMobiusInvBody leR μ g).sum (Syn.shift N) (pairT (var 0) (Syn.shift x)))))
    (horth : Γ ⊢[PRAAx] isPosetOrthRight leR μ N x) :
    Γ ⊢[PRAAx] ZT.eq (posetSum leR f N w x) (g.val w x) := by
  let z := pairT w x
  let mobB := posetMobiusInvBody leR μ g
  let dbl : ZB3 :=
    let v := ZT.ofNat (inst3 leR (var 1) (var 0) (sndT (var 2)) *
        inst3 leR (var 0) (fstT (var 2)) (sndT (var 2))) *
      μ.val (var 1) (var 0) (sndT (var 2)) * g.val (var 1) (sndT (var 2))
    ⟨v.pos, v.neg⟩
  let rhsB : ZB :=
    let v := g.val (var 0) (sndT (var 1)) * ZT.ofNat (eqb (var 0) (fstT (var 1)))
    ⟨v.pos, v.neg⟩
  have dbl_at : ∀ {m : ℕ} {Δ : List (Fm PTm m)} (v u w' x' : PTm m),
      Δ ⊢[PRAAx] ZT.eq (dbl.val v u (pairT w' x'))
        (ZT.ofNat (inst3 leR u v x' * inst3 leR v w' x') * μ.val u v x' * g.val u x') := by
    intro m Δ v u w' x'
    have hw' : Δ ⊢[PRAAx] fstT (pairT w' x') ≐ w' := fst_pair w' x'
    have hx' : Δ ⊢[PRAAx] sndT (pairT w' x') ≐ x' := snd_pair w' x'
    apply ZT.derive
    rw [zb3_mk_val]
    simp only [ZT.subst_mul, ZT.subst_ofNat, PTm.subst_mul, subst_inst3, zb3_subst_val,
      ZB.subst_val, subst_fstT, subst_sndT, Syn.subst_var,
      Matrix.cons_val_zero, Matrix.cons_val_one, vec3_two, ZT.toZ_mul]
    rw [zt_toZ_ofNat_congr (congrMul (congrInst3_local leR (.eqRefl u) (.eqRefl v) hx')
        (congrInst3_local leR (.eqRefl v) hw' hx')),
      ZT.toZ_eq (zb3_val_congr (.eqRefl u) (.eqRefl v) hx'),
      ZT.toZ_eq (zt_val_congr (.eqRefl u) hx')]
  have rhsB_at : ∀ {m : ℕ} {Δ : List (Fm PTm m)} (u w' x' : PTm m),
      Δ ⊢[PRAAx] ZT.eq (rhsB.val u (pairT w' x'))
        (g.val u x' * ZT.ofNat (eqb u w')) := by
    intro m Δ u w' x'
    have hw' : Δ ⊢[PRAAx] fstT (pairT w' x') ≐ w' := fst_pair w' x'
    have hx' : Δ ⊢[PRAAx] sndT (pairT w' x') ≐ x' := snd_pair w' x'
    apply ZT.derive
    rw [zb_mk_val]
    simp only [ZT.subst_mul, ZB.subst_val, ZT.subst_ofNat, subst_eqb, subst_fstT, subst_sndT,
      Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, ZT.toZ_mul]
    rw [ZT.toZ_eq (zt_val_congr (.eqRefl u) hx'),
      zt_toZ_ofNat_congr (congrEqb (.eqRefl u) hw')]
  apply ZT.derive
  have h1 : ZT.toZ Γ (posetSum leR f N w x) = ZT.toZ Γ (dbl.rows.sum N (pairT N z)) := by
    refine ZB.toZ_sum_congr (posetSumBody leR f) dbl.rows z (pairT N z) N ?_
    ipra_enter [hv] with [hf] using [ZB.subst_val, ZT.subst_eq, subst_pairT]
    let Δ := lt (var 0) (Syn.subst (fun i => var i.succ) N) :: List.map Fm.shift Γ
    have hfv : Δ ⊢[PRAAx] ZT.eq (f.val (var 0) (Syn.shift x))
        (mobB.sum (Syn.shift N) (pairT (var 0) (Syn.shift x))) := by
      have h0 : Δ ⊢[PRAAx] lt (var 0) (Syn.shift N) ⟶
          ZT.eq (f.val (var 0) (Syn.shift x)) (mobB.sum (Syn.shift N) (pairT (var 0) (Syn.shift x))) := by
        simpa only [mobB, Fm.subst_imp, subst_lt, ZT.subst_eq, ZB.subst_val, ZB.subst_sum, subst_pairT,
          Syn.subst_var, Syn.inst_zero, Syn.up_zero, inst_up_shift] using hf.allE (var 0)
      exact h0.impE hv
    apply ZT.derive
    simp only [z, subst_pairT]
    change ZT.toZ Δ ((posetSumBody leR f).val (var 0) (pairT (Syn.shift w) (Syn.shift x))) =
      ZT.toZ Δ (dbl.rows.val (var 0) (pairT (Syn.shift N) (pairT (Syn.shift w) (Syn.shift x))))
    rw [ZT.toZ_eq (posetSumBody_at leR f (var 0) (Syn.shift w) (Syn.shift x)),
      ZT.toZ_mul, ZT.toZ_eq hfv,
      ZT.toZ_eq (ZB3.rows_val dbl (var 0) (Syn.shift N) (pairT (Syn.shift w) (Syn.shift x)))]
    refine (ZB.toZ_sum_scale dbl.rowBody mobB
      (ZT.ofNat (inst3 leR (var 0) (Syn.shift w) (Syn.shift x)))
      (Syn.shift N) (pairT (var 0) (pairT (Syn.shift w) (Syn.shift x))) (pairT (var 0) (Syn.shift x)) ?_).symm
    ipra_enter [hu] using [ZB.subst_val, ZT.subst_eq, subst_pairT, ZT.subst_mul]
    let Δ2 := lt (var 0) (Syn.subst (fun i => var i.succ) (Syn.shift N)) :: List.map Fm.shift Δ
    apply ZT.derive
    dsimp only [mobB]
    change ZT.toZ Δ2 (dbl.rowBody.val (var 0) (pairT (var 1) (pairT (Syn.shift (Syn.shift w)) (Syn.shift (Syn.shift x))))) =
      ZT.toZ Δ2 (ZT.ofNat (inst3 leR (var 1) (Syn.shift (Syn.shift w)) (Syn.shift (Syn.shift x))) *
        (posetMobiusInvBody leR μ g).val (var 0) (pairT (var 1) (Syn.shift (Syn.shift x))))
    rw [ZT.toZ_eq (ZB3.rowBody_val dbl (var 1) (var 0) (pairT (Syn.shift (Syn.shift w)) (Syn.shift (Syn.shift x)))),
      ZT.toZ_eq (dbl_at (var 1) (var 0) (Syn.shift (Syn.shift w)) (Syn.shift (Syn.shift x)))]
    simp only [ZT.toZ_mul]
    rw [ZT.toZ_eq (posetMobiusInvBody_at leR μ g (var 0) (var 1) (Syn.shift (Syn.shift x)))]
    simp only [ZT.toZ_mul, zt_toZ_ofNat_mul]
    ring
  rw [h1, ZB3.toZ_fubini dbl N N z]
  have h2 : ZT.toZ Γ (dbl.cols.sum N (pairT N z)) = ZT.toZ Γ (rhsB.sum N z) := by
    refine ZB.toZ_sum_congr dbl.cols rhsB (pairT N z) z N ?_
    ipra_enter [hu] with [horth, hw] using [ZB.subst_val, ZT.subst_eq, subst_pairT, subst_isPosetOrthRight]
    let Δ := lt (var 0) (Syn.subst (fun i => var i.succ) N) :: List.map Fm.shift Γ
    have hinner : Δ ⊢[PRAAx] ZT.eq
        ((posetOrthRightBody leR μ).sum (Syn.shift N) (pairT (var 0) (pairT (Syn.shift w) (Syn.shift x))))
        (ZT.ofNat (eqb (var 0) (Syn.shift w))) :=
      isPosetOrthRight_at horth hu hw
    apply ZT.derive
    simp only [z, subst_pairT]
    change ZT.toZ Δ (dbl.cols.val (var 0) (pairT (Syn.shift N) (pairT (Syn.shift w) (Syn.shift x)))) =
      ZT.toZ Δ (rhsB.val (var 0) (pairT (Syn.shift w) (Syn.shift x)))
    rw [ZT.toZ_eq (ZB3.cols_val dbl (var 0) (Syn.shift N) (pairT (Syn.shift w) (Syn.shift x)))]
    have hscale : ZT.toZ Δ (dbl.colBody.sum (Syn.shift N) (pairT (var 0) (pairT (Syn.shift w) (Syn.shift x)))) =
        ZT.toZ Δ (g.val (var 0) (Syn.shift x)) *
          ZT.toZ Δ ((posetOrthRightBody leR μ).sum (Syn.shift N) (pairT (var 0) (pairT (Syn.shift w) (Syn.shift x)))) := by
      refine ZB.toZ_sum_scale dbl.colBody (posetOrthRightBody leR μ) (g.val (var 0) (Syn.shift x))
        (Syn.shift N) (pairT (var 0) (pairT (Syn.shift w) (Syn.shift x)))
        (pairT (var 0) (pairT (Syn.shift w) (Syn.shift x))) ?_
      ipra_enter [hv] using [ZB.subst_val, ZT.subst_eq, subst_pairT, ZT.subst_mul]
      let Δ2 := lt (var 0) (Syn.subst (fun i => var i.succ) (Syn.shift N)) :: List.map Fm.shift Δ
      apply ZT.derive
      change ZT.toZ Δ2 (dbl.colBody.val (var 0) (pairT (var 1) (pairT (Syn.shift (Syn.shift w)) (Syn.shift (Syn.shift x))))) =
        ZT.toZ Δ2 (g.val (var 1) (Syn.shift (Syn.shift x)) *
          (posetOrthRightBody leR μ).val (var 0) (pairT (var 1) (pairT (Syn.shift (Syn.shift w)) (Syn.shift (Syn.shift x)))))
      rw [ZT.toZ_eq (ZB3.colBody_val dbl (var 0) (var 1) (pairT (Syn.shift (Syn.shift w)) (Syn.shift (Syn.shift x)))),
        ZT.toZ_eq (dbl_at (var 0) (var 1) (Syn.shift (Syn.shift w)) (Syn.shift (Syn.shift x)))]
      simp only [ZT.toZ_mul]
      rw [ZT.toZ_eq (posetOrthRightBody_at leR μ (var 0) (var 1) (Syn.shift (Syn.shift w)) (Syn.shift (Syn.shift x)))]
      simp only [ZT.toZ_mul]
      ring
    rw [hscale, ZT.toZ_eq hinner, ZT.toZ_eq (rhsB_at (var 0) (Syn.shift w) (Syn.shift x)), ZT.toZ_mul]
  rw [h2]
  have hpt : ZT.toZ Γ (rhsB.sum N z) = ZT.toZ Γ (rhsB.val w z) := by
    refine ZB.toZ_sum_point rhsB hw ?_
    ipra_enter [hu, hne] using [ZB.subst_val, ZT.subst_eq, subst_pairT, ZT.subst_ofNat, PTm.subst_zero]
    let Δ := neg (var 0 ≐ Syn.subst (fun i => var i.succ) w) ::
      lt (var 0) (Syn.subst (fun i => var i.succ) N) :: List.map Fm.shift Γ
    have hne' : Δ ⊢[PRAAx] neg (var 0 ≐ Syn.shift w) := hne
    apply ZT.derive
    simp only [z, subst_pairT]
    change ZT.toZ Δ (rhsB.val (var 0) (pairT (Syn.shift w) (Syn.shift x))) =
      ZT.toZ Δ (ZT.ofNat zero)
    rw [ZT.toZ_eq (rhsB_at (var 0) (Syn.shift w) (Syn.shift x)), ZT.toZ_mul,
      zt_toZ_ofNat_congr (eqb_of_ne hne'), zt_toZ_ofNat_zero]
    ring
  rw [hpt, ZT.toZ_eq (rhsB_at w w x), ZT.toZ_mul,
    zt_toZ_ofNat_congr (eqb_of_eq (.eqRefl w)), zt_toZ_ofNat_one]
  ring

/-! ## Section 3: Socle / crosscut vanishing theorem (`single_place_packets.md`, lines 226–230) -/

private def socleBool (inS : PTm 2) (N x : PTm n) : Fm PTm n :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    (inst2 inS (var 0) (Syn.shift x) ≐ zero) ⋎ (inst2 inS (var 0) (Syn.shift x) ≐ one))

private def socleCapLt (inS capS : PTm 2) (N x : PTm n) : Fm PTm n :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    (inst2 inS (var 0) (Syn.shift x) ≐ zero) ⟶
    lt zero (inst2 capS (var 0) (Syn.shift x)) ⋏ lt (inst2 capS (var 0) (Syn.shift x)) (var 0))

private def socleCapEq (leR : PTm 3) (inS capS : PTm 2) (N x : PTm n) : Fm PTm n :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    (inst2 inS (var 0) (Syn.shift x) ≐ zero) ⟶
    Fm.all (lt (var 0) (var 1) ⟶
      (inst2 inS (var 0) (Syn.shift (Syn.shift x)) ≐ one) ⟶
      inst3 leR (var 0) (var 1) (Syn.shift (Syn.shift x)) ≐
        inst3 leR (var 0) (inst2 capS (var 1) (Syn.shift (Syn.shift x))) (Syn.shift (Syn.shift x))))

private theorem subst_socleBool {k : ℕ} (σ : Fin n → PTm k) (inS : PTm 2) (N x : PTm n) :
    (socleBool inS N x).subst σ = socleBool inS (Syn.subst σ N) (Syn.subst σ x) := by
  simp only [socleBool, Fm.subst_all, Fm.subst_imp, Fm.subst_or, Fm.subst_eq, subst_lt,
    subst_inst2, PTm.subst_zero, subst_one_local, Syn.subst_var, Syn.up_zero, Syn.subst_up_shift]

private theorem subst_socleCapLt {k : ℕ} (σ : Fin n → PTm k) (inS capS : PTm 2) (N x : PTm n) :
    (socleCapLt inS capS N x).subst σ = socleCapLt inS capS (Syn.subst σ N) (Syn.subst σ x) := by
  simp only [socleCapLt, Fm.subst_all, Fm.subst_imp, Fm.subst_and, Fm.subst_eq, subst_lt,
    subst_inst2, PTm.subst_zero, Syn.subst_var, Syn.up_zero, Syn.subst_up_shift]

private theorem subst_socleCapEq {k : ℕ} (σ : Fin n → PTm k) (leR : PTm 3) (inS capS : PTm 2) (N x : PTm n) :
    (socleCapEq leR inS capS N x).subst σ = socleCapEq leR inS capS (Syn.subst σ N) (Syn.subst σ x) := by
  have hup0 : Syn.up (Syn.up σ) 0 = var 0 := rfl
  have hup1 : Syn.up (Syn.up σ) 1 = var 1 := by simp [Syn.up, Syn.shift]
  simp only [socleCapEq, Fm.subst_all, Fm.subst_imp, Fm.subst_eq, subst_lt, subst_inst2, subst_inst3,
    PTm.subst_zero, subst_one_local, Syn.subst_var, Syn.up_zero, hup0, hup1, Syn.subst_up_shift]

private theorem socleBool_at {inS : PTm 2} {N x u : PTm n}
    (h : Γ ⊢[PRAAx] socleBool inS N x) (hu : Γ ⊢[PRAAx] lt u N) :
    Γ ⊢[PRAAx] (inst2 inS u x ≐ zero) ⋎ (inst2 inS u x ≐ one) := by
  have h1 : Γ ⊢[PRAAx] lt u N ⟶ (inst2 inS u x ≐ zero) ⋎ (inst2 inS u x ≐ one) := by
    simpa only [socleBool, Fm.subst_imp, Fm.subst_or, Fm.subst_eq, subst_lt, subst_inst2,
      PTm.subst_zero, subst_one_local, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using h.allE u
  exact h1.impE hu

private theorem socleCapLt_at {inS capS : PTm 2} {N x v : PTm n}
    (h : Γ ⊢[PRAAx] socleCapLt inS capS N x) (hv : Γ ⊢[PRAAx] lt v N)
    (hout : Γ ⊢[PRAAx] inst2 inS v x ≐ zero) :
    Γ ⊢[PRAAx] lt zero (inst2 capS v x) ⋏ lt (inst2 capS v x) v := by
  have h1 : Γ ⊢[PRAAx] lt v N ⟶ (inst2 inS v x ≐ zero) ⟶
      lt zero (inst2 capS v x) ⋏ lt (inst2 capS v x) v := by
    simpa only [socleCapLt, Fm.subst_imp, Fm.subst_and, Fm.subst_eq, subst_lt, subst_inst2,
      PTm.subst_zero, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using h.allE v
  exact (h1.impE hv).impE hout

private theorem socleCapEq_at {leR : PTm 3} {inS capS : PTm 2} {N x v u : PTm n}
    (h : Γ ⊢[PRAAx] socleCapEq leR inS capS N x) (hv : Γ ⊢[PRAAx] lt v N)
    (hout : Γ ⊢[PRAAx] inst2 inS v x ≐ zero) (hu : Γ ⊢[PRAAx] lt u v)
    (hin : Γ ⊢[PRAAx] inst2 inS u x ≐ one) :
    Γ ⊢[PRAAx] inst3 leR u v x ≐ inst3 leR u (inst2 capS v x) x := by
  have hup1 : Syn.up (Syn.inst v) 1 = Syn.shift v := by simp [Syn.up, Syn.inst, Syn.shift]
  have h1 : Γ ⊢[PRAAx] lt v N ⟶ (inst2 inS v x ≐ zero) ⟶
      Fm.all (lt (var 0) (Syn.shift v) ⟶ (inst2 inS (var 0) (Syn.shift x) ≐ one) ⟶
        inst3 leR (var 0) (Syn.shift v) (Syn.shift x) ≐
          inst3 leR (var 0) (inst2 capS (Syn.shift v) (Syn.shift x)) (Syn.shift x)) := by
    simpa only [socleCapEq, Fm.subst_imp, Fm.subst_all, Fm.subst_eq, subst_lt, subst_inst2, subst_inst3,
      PTm.subst_zero, subst_one_local, Syn.subst_var, Syn.inst_zero, Syn.up_zero,
      Syn.subst_inst_shift, Syn.shift_subst, Syn.subst_up_shift, hup1] using h.allE v
  have h2 := (h1.impE hv).impE hout
  have h3 : Γ ⊢[PRAAx] lt u v ⟶ (inst2 inS u x ≐ one) ⟶
      inst3 leR u v x ≐ inst3 leR u (inst2 capS v x) x := by
    simpa only [Fm.subst_imp, Fm.subst_eq, subst_lt, subst_inst2, subst_inst3,
      subst_one_local, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using h2.allE u
  exact (h3.impE hu).impE hin

/-- **Socle / crosscut vanishing theorem**:
if `inS` marks a downward-closed socle subset of `[0, N)` such that every `v < N` outside `inS`
has a proper nonzero intersection `s = capS(v, x)` (`0 < s < v`) satisfying
`leR(u, v) = leR(u, s)` for all socle elements `u < v`, then the poset Möbius function vanishes
identically outside `inS`: `inS(w, x) = 0 → μ(w, x) = 0`. -/
theorem posetMobius_socle_vanishing (leR : PTm 3) (μ : ZB) (inS capS : PTm 2) {N w x : PTm n}
    (htop : Γ ⊢[PRAAx] topOrder leR N x)
    (hrefl : Γ ⊢[PRAAx] posetRefl leR N x)
    (hμ : Γ ⊢[PRAAx] isPosetMobius leR μ N x)
    (hbool : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      (inst2 inS (var 0) (Syn.shift x) ≐ zero) ⋎ (inst2 inS (var 0) (Syn.shift x) ≐ one)))
    (hcap_lt : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      (inst2 inS (var 0) (Syn.shift x) ≐ zero) ⟶
      lt zero (inst2 capS (var 0) (Syn.shift x)) ⋏ lt (inst2 capS (var 0) (Syn.shift x)) (var 0)))
    (hcap_eq : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      (inst2 inS (var 0) (Syn.shift x) ≐ zero) ⟶
      Fm.all (lt (var 0) (var 1) ⟶
        (inst2 inS (var 0) (Syn.shift (Syn.shift x)) ≐ one) ⟶
        inst3 leR (var 0) (var 1) (Syn.shift (Syn.shift x)) ≐
          inst3 leR (var 0) (inst2 capS (var 1) (Syn.shift (Syn.shift x))) (Syn.shift (Syn.shift x)))))
    (hw : Γ ⊢[PRAAx] lt w N)
    (hw_out : Γ ⊢[PRAAx] inst2 inS w x ≐ zero) :
    Γ ⊢[PRAAx] ZT.eq (μ.val w x) (ZT.ofNat zero) := by
  change Γ ⊢[PRAAx] socleBool inS N x at hbool
  change Γ ⊢[PRAAx] socleCapLt inS capS N x at hcap_lt
  change Γ ⊢[PRAAx] socleCapEq leR inS capS N x at hcap_eq
  let v : PTm 2 := eqb (inst2 inS (var 0) (var 1)) zero *
    monus one (eqb (inst2 μ.pos (var 0) (var 1)) (inst2 μ.neg (var 0) (var 1)))
  have hv_at : ∀ {m : ℕ} (u y : PTm m),
      inst2 v u y = eqb (inst2 inS u y) zero * monus one (eqb (μ.val u y).pos (μ.val u y).neg) := by
    intro m u y
    change Syn.subst ![u, y] v = _
    dsimp only [v]
    simp only [PTm.subst_mul, subst_eqb, PTm.subst_monus, subst_one_local, PTm.subst_zero, inst2_var01, ZB.val]
  have hall : ∀ (M : PTm n), Γ ⊢[PRAAx] le M N ⟶ ap2 (sumF v) M x ≐ zero := by
    intro M
    ipra_induct M using [Fm.subst_imp, subst_le, Fm.subst_eq, subst_ap2, PTm.subst_zero]
    · exact .impI (sum_zero v x)
    · ipra_step [ih] with [htop, hrefl, hμ, hbool, hcap_lt, hcap_eq]
        using [Fm.subst_imp, subst_le, Fm.subst_eq, subst_ap2, PTm.subst_zero,
               subst_topOrder, subst_posetRefl, subst_isPosetMobius,
               subst_socleBool, subst_socleCapLt, subst_socleCapEq]
      refine .impI ?_
      let N' : PTm (n + 1) := Syn.subst (fun i => var i.succ) N
      let x' : PTm (n + 1) := Syn.subst (fun i => var i.succ) x
      let Δ := le (succ (var 0)) N' ::
        (le (var 0) N' ⟶ ap2 (sumF v) (var 0) x' ≐ zero) :: List.map Fm.shift Γ
      have hlt : Δ ⊢[PRAAx] lt (var 0) N' := Prf.hyp0
      have hle : Δ ⊢[PRAAx] le (var 0) N' := le_trans (le_succ_self (var 0)) hlt
      have hS : Δ ⊢[PRAAx] ap2 (sumF v) (var 0) x' ≐ zero := ih.wk.impE hle
      have hb_m : Δ ⊢[PRAAx] (inst2 inS (var 0) x' ≐ zero) ⋎ (inst2 inS (var 0) x' ≐ one) :=
        socleBool_at hbool.wk hlt
      have hvt : Δ ⊢[PRAAx] inst2 v (var 0) x' ≐ zero := by
        rw [hv_at]
        refine .orE hb_m ?_ ?_
        · -- Case `inS M x = 0`: compare lower interval at `M` with lower interval at `s = capS(M, x)`
          let Δ0 := (inst2 inS (var 0) x' ≐ zero) :: Δ
          have hout : Δ0 ⊢[PRAAx] inst2 inS (var 0) x' ≐ zero := Prf.hyp0
          let s : PTm (n + 1) := inst2 capS (var 0) x'
          have hcl : Δ0 ⊢[PRAAx] lt zero s ⋏ lt s (var 0) :=
            socleCapLt_at (by simpa only [subst_socleCapLt] using hcap_lt.wk.wk) hlt.wk hout
          have hs_lt_M : Δ0 ⊢[PRAAx] lt s (var 0) := hcl.andE₂
          have hs_pos : Δ0 ⊢[PRAAx] lt zero s := hcl.andE₁
          have hM_pos : Δ0 ⊢[PRAAx] lt zero (var 0) := le_trans hs_pos (le_of_lt hs_lt_M)
          have hs_lt_N : Δ0 ⊢[PRAAx] lt s N' := le_trans hs_lt_M hle.wk
          have hsum_eq : ZT.toZ Δ0 (posetSum leR μ (var 0) (var 0) x') =
              ZT.toZ Δ0 (posetSum leR μ (var 0) s x') := by
            refine ZB.toZ_sum_congr (posetSumBody leR μ) (posetSumBody leR μ)
              (pairT (var 0) x') (pairT s x') (var 0) ?_
            have hS0 : Δ0 ⊢[PRAAx] ap2 (sumF v) (var 0) x' ≐ zero := hS.wk
            have hbool0 : Δ0 ⊢[PRAAx] socleBool inS N' x' := by simpa only [subst_socleBool] using hbool.wk.wk
            have hce0 : Δ0 ⊢[PRAAx] socleCapEq leR inS capS N' x' := by simpa only [subst_socleCapEq] using hcap_eq.wk.wk
            have hlt0 : Δ0 ⊢[PRAAx] lt (var 0) N' := hlt.wk
            have hle0 : Δ0 ⊢[PRAAx] le (var 0) N' := hle.wk
            ipra_enter [hu] with [hS0, hbool0, hce0, hout, hlt0, hle0]
              using [ZB.subst_val, ZT.subst_eq, subst_pairT, subst_ap2, PTm.subst_zero,
                     subst_socleBool, subst_socleCapEq, subst_lt, subst_le, subst_inst2]
            let Δu := lt (var 0) (var 1) :: List.map Fm.shift Δ0
            have hu_lt_N : Δu ⊢[PRAAx] lt (var 0) (Syn.shift N') := le_trans hu hle0
            have hbu := socleBool_at hbool0 hu_lt_N
            refine .orE hbu ?_ ?_
            · let Δu0 := (inst2 inS (var 0) (Syn.shift x') ≐ zero) :: Δu
              have hv0 : Δu0 ⊢[PRAAx] inst2 v (var 0) (Syn.shift x') ≐ zero :=
                zt_eq_of_sum_zero hS0.wk hu.wk
              rw [hv_at] at hv0
              have hfac : Δu0 ⊢[PRAAx] eqb (inst2 inS (var 0) (Syn.shift x')) zero ≐ one :=
                eqb_of_eq Prf.hyp0
              have hmon0 : Δu0 ⊢[PRAAx] monus one (eqb (μ.val (var 0) (Syn.shift x')).pos (μ.val (var 0) (Syn.shift x')).neg) ≐ zero :=
                ((congrMul hfac (.eqRefl _)).eqTrans (one_mul _)).eqSymm.eqTrans hv0
              have hμ0 : Δu0 ⊢[PRAAx] ZT.eq (μ.val (var 0) (Syn.shift x')) (ZT.ofNat zero) := by
                have hp := eq_of_monus_one_eqb_zero hmon0
                apply ZT.derive
                rw [zt_toZ_ofNat_zero]
                simp only [ZT.toZ, natEq hp, sub_self]
              apply ZT.derive
              change ZT.toZ Δu0 ((posetSumBody leR μ).val (var 0) (pairT (var 1) (Syn.shift x'))) =
                ZT.toZ Δu0 ((posetSumBody leR μ).val (var 0) (pairT (Syn.shift s) (Syn.shift x')))
              rw [ZT.toZ_eq (posetSumBody_at leR μ (var 0) (var 1) (Syn.shift x')),
                ZT.toZ_eq (posetSumBody_at leR μ (var 0) (Syn.shift s) (Syn.shift x')),
                ZT.toZ_mul, ZT.toZ_mul, ZT.toZ_eq hμ0, zt_toZ_ofNat_zero]
              ring
            · let Δu1 := (inst2 inS (var 0) (Syn.shift x') ≐ one) :: Δu
              have hce : Δu1 ⊢[PRAAx] inst3 leR (var 0) (var 1) (Syn.shift x') ≐
                  inst3 leR (var 0) (Syn.shift s) (Syn.shift x') := by
                simpa only [Δu1, Δu, s, Syn.shift, subst_inst2, Syn.subst_var, Fin.succ_zero_eq_one] using
                  socleCapEq_at hce0.wk hlt0.wk hout.wk hu.wk Prf.hyp0
              apply ZT.derive
              change ZT.toZ Δu1 ((posetSumBody leR μ).val (var 0) (pairT (var 1) (Syn.shift x'))) =
                ZT.toZ Δu1 ((posetSumBody leR μ).val (var 0) (pairT (Syn.shift s) (Syn.shift x')))
              rw [ZT.toZ_eq (posetSumBody_at leR μ (var 0) (var 1) (Syn.shift x')),
                ZT.toZ_eq (posetSumBody_at leR μ (var 0) (Syn.shift s) (Syn.shift x')),
                ZT.toZ_mul, ZT.toZ_mul, zt_toZ_ofNat_congr hce]
          have hμ0 : Δ0 ⊢[PRAAx] ZT.eq (μ.val (var 0) x') (ZT.ofNat zero) := by
            apply ZT.derive
            have hμ00 : Δ0 ⊢[PRAAx] isPosetMobius leR μ N' x' := by simpa only [subst_isPosetMobius] using hμ.wk.wk
            have htop00 : Δ0 ⊢[PRAAx] topOrder leR N' x' := by simpa only [subst_topOrder] using htop.wk.wk
            have hrefl00 : Δ0 ⊢[PRAAx] posetRefl leR N' x' := by simpa only [subst_posetRefl] using hrefl.wk.wk
            have hmM := ZT.toZ_eq (isPosetMobius_at hμ00 hlt.wk)
            have hspM := ZT.toZ_eq (posetSum_split_top leR μ htop00 hrefl00 hlt.wk)
            have hp_s1 := ZT.toZ_eq (posetSum_eq_prefix leR μ htop00 hs_lt_M hle.wk)
            have hp_s2 := ZT.toZ_eq (posetSum_eq_prefix leR μ htop00 hs_lt_N (le_refl N'))
            have hm_s := ZT.toZ_eq (isPosetMobius_at hμ00 hs_lt_N)
            have hneM : Δ0 ⊢[PRAAx] neg (var 0 ≐ zero) :=
              .impI (lt_irrefl zero _ (lt_congr (.eqRefl zero) Prf.hyp0 hM_pos.wk))
            have hnes : Δ0 ⊢[PRAAx] neg (s ≐ zero) :=
              .impI (lt_irrefl zero _ (lt_congr (.eqRefl zero) Prf.hyp0 hs_pos.wk))
            rw [zt_toZ_ofNat_congr (eqb_of_ne hneM), zt_toZ_ofNat_zero] at hmM
            rw [zt_toZ_ofNat_congr (eqb_of_ne hnes), zt_toZ_ofNat_zero] at hm_s
            rw [ZT.toZ_add] at hspM
            rw [hp_s1, ← hp_s2, hm_s] at hsum_eq
            rw [zt_toZ_ofNat_zero]
            linear_combination hmM - hspM - hsum_eq
          have hp_eq : Δ0 ⊢[PRAAx] (μ.val (var 0) x').pos ≐ (μ.val (var 0) x').neg := by
            have h0 : Δ0 ⊢[PRAAx] (μ.val (var 0) x').pos + zero ≐ zero + (μ.val (var 0) x').neg := hμ0
            exact (add_zero _).eqSymm.eqTrans (h0.eqTrans (zero_add _))
          exact (congrMul (.eqRefl _) (monus_one_eqb_zero_of_eq hp_eq)).eqTrans (mul_zero _)
        · -- Case `inS M x = 1`: `eqb 1 0 = 0`
          have h10 : (inst2 inS (var 0) x' ≐ one) :: Δ ⊢[PRAAx]
              eqb (inst2 inS (var 0) x') zero ≐ zero :=
            eqb_of_ne (.impI (succ_ne_zero (a := zero) (Prf.hyp1.eqSymm.eqTrans Prf.hyp0)))
          exact (congrMul h10 (.eqRefl _)).eqTrans (zero_mul _)
      exact (sum_succ' v (var 0) x').eqTrans ((congrAdd hS hvt).eqTrans (add_zero zero))
  have hN : Γ ⊢[PRAAx] ap2 (sumF v) N x ≐ zero := (hall N).impE (le_refl N)
  have hvw : Γ ⊢[PRAAx] inst2 v w x ≐ zero := zt_eq_of_sum_zero hN hw
  rw [hv_at] at hvw
  have hmon0 : Γ ⊢[PRAAx] monus one (eqb (μ.val w x).pos (μ.val w x).neg) ≐ zero :=
    ((congrMul (eqb_of_eq hw_out) (.eqRefl _)).eqTrans (one_mul _)).eqSymm.eqTrans hvw
  have hp_eq : Γ ⊢[PRAAx] (μ.val w x).pos ≐ (μ.val w x).neg := eq_of_monus_one_eqb_zero hmon0
  apply ZT.derive
  rw [zt_toZ_ofNat_zero]
  simp only [ZT.toZ, natEq hp_eq, sub_self]

/-- Weighted Möbius sum over `[0, N)` restricts to the socle `inS`. -/
theorem posetWeightedSum_restrict_socle (leR : PTm 3) (μ F : ZB) (inS capS : PTm 2) {N x : PTm n}
    (htop : Γ ⊢[PRAAx] topOrder leR N x)
    (hrefl : Γ ⊢[PRAAx] posetRefl leR N x)
    (hμ : Γ ⊢[PRAAx] isPosetMobius leR μ N x)
    (hbool : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      (inst2 inS (var 0) (Syn.shift x) ≐ zero) ⋎ (inst2 inS (var 0) (Syn.shift x) ≐ one)))
    (hcap_lt : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      (inst2 inS (var 0) (Syn.shift x) ≐ zero) ⟶
      lt zero (inst2 capS (var 0) (Syn.shift x)) ⋏ lt (inst2 capS (var 0) (Syn.shift x)) (var 0)))
    (hcap_eq : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      (inst2 inS (var 0) (Syn.shift x) ≐ zero) ⟶
      Fm.all (lt (var 0) (var 1) ⟶
        (inst2 inS (var 0) (Syn.shift (Syn.shift x)) ≐ one) ⟶
        inst3 leR (var 0) (var 1) (Syn.shift (Syn.shift x)) ≐
          inst3 leR (var 0) (inst2 capS (var 1) (Syn.shift (Syn.shift x))) (Syn.shift (Syn.shift x))))) :
    let fullB : ZB :=
      let v := μ.val (var 0) (var 1) * F.val (var 0) (var 1)
      ⟨v.pos, v.neg⟩
    let socleB : ZB :=
      let v := ZT.ofNat (inst2 inS (var 0) (var 1)) * (μ.val (var 0) (var 1) * F.val (var 0) (var 1))
      ⟨v.pos, v.neg⟩
    Γ ⊢[PRAAx] ZT.eq (fullB.sum N x) (socleB.sum N x) := by
  intro fullB socleB
  change Γ ⊢[PRAAx] socleBool inS N x at hbool
  change Γ ⊢[PRAAx] socleCapLt inS capS N x at hcap_lt
  change Γ ⊢[PRAAx] socleCapEq leR inS capS N x at hcap_eq
  apply ZT.derive
  refine ZB.toZ_sum_congr fullB socleB x x N ?_
  ipra_enter [hw] with [htop, hrefl, hμ, hbool, hcap_lt, hcap_eq]
    using [ZB.subst_val, ZT.subst_eq, subst_topOrder, subst_posetRefl, subst_isPosetMobius,
           subst_socleBool, subst_socleCapLt, subst_socleCapEq]
  let Δw := lt (var 0) (Syn.subst (fun i => var i.succ) N) :: List.map Fm.shift Γ
  have hbw : Δw ⊢[PRAAx] (inst2 inS (var 0) (Syn.shift x) ≐ zero) ⋎
      (inst2 inS (var 0) (Syn.shift x) ≐ one) := socleBool_at hbool hw
  refine .orE hbw ?_ ?_
  · let Δw0 := (inst2 inS (var 0) (Syn.shift x) ≐ zero) :: Δw
    have hμ0 : Δw0 ⊢[PRAAx] ZT.eq (μ.val (var 0) (Syn.shift x)) (ZT.ofNat zero) :=
      posetMobius_socle_vanishing leR μ inS capS htop.wk hrefl.wk hμ.wk
        hbool.wk hcap_lt.wk hcap_eq.wk hw.wk Prf.hyp0
    apply ZT.derive
    change ZT.toZ Δw0 (fullB.val (var 0) (Syn.shift x)) = ZT.toZ Δw0 (socleB.val (var 0) (Syn.shift x))
    rw [zb_mk_val, zb_mk_val]
    simp only [ZT.subst_mul, ZT.subst_ofNat, subst_inst2, ZB.subst_val,
      Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, ZT.toZ_mul]
    rw [ZT.toZ_eq hμ0, zt_toZ_ofNat_zero]
    ring
  · let Δw1 := (inst2 inS (var 0) (Syn.shift x) ≐ one) :: Δw
    apply ZT.derive
    change ZT.toZ Δw1 (fullB.val (var 0) (Syn.shift x)) = ZT.toZ Δw1 (socleB.val (var 0) (Syn.shift x))
    rw [zb_mk_val, zb_mk_val]
    simp only [ZT.subst_mul, ZT.subst_ofNat, subst_inst2, ZB.subst_val,
      Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, ZT.toZ_mul]
    rw [zt_toZ_ofNat_congr Prf.hyp0, zt_toZ_ofNat_one]
    ring

/-! ## Section 4: Product poset multiplicativity, additive-weight cancellation & primary socle evaluation -/

/-- Factoring a separable double signed sum:
`∑_{u₁ < N₁} ∑_{u₂ < N₂} f₁(u₁, x₁) · f₂(u₂, x₂) = (∑_{u₁ < N₁} f₁(u₁, x₁)) · (∑_{u₂ < N₂} f₂(u₂, x₂))`. -/
theorem product_doubleSum_factor (f₁ f₂ : ZB) (N₁ N₂ x₁ x₂ : PTm n) :
    let prodZB3 : ZB3 :=
      let v := f₁.val (var 0) (fstT (var 2)) * f₂.val (var 1) (sndT (var 2))
      ⟨v.pos, v.neg⟩
    Γ ⊢[PRAAx] ZT.eq
      (prodZB3.rows.sum N₁ (pairT N₂ (pairT x₁ x₂)))
      (f₁.sum N₁ x₁ * f₂.sum N₂ x₂) := by
  intro prodZB3
  let x := pairT x₁ x₂
  apply ZT.derive
  rw [ZT.toZ_mul, _root_.mul_comm]
  refine ZB.toZ_sum_scale prodZB3.rows f₁ (f₂.sum N₂ x₂) N₁ (pairT N₂ x) x₁ ?_
  ipra_enter [hu₁] using [ZB.subst_val, ZT.subst_eq, subst_pairT, ZT.subst_mul]
  let Δ := lt (var 0) (Syn.subst (fun i => var i.succ) N₁) :: List.map Fm.shift Γ
  apply ZT.derive
  have hrv := ZB3.rows_val (Γ := Δ) prodZB3 (var 0) (Syn.shift N₂) (Syn.shift x)
  change ZT.toZ Δ (prodZB3.rows.val (var 0) (pairT (Syn.shift N₂) (Syn.shift x))) =
    ZT.toZ Δ (ZT.subst (fun i => var i.succ) (f₂.sum N₂ x₂) * f₁.val (var 0) (Syn.shift x₁))
  rw [ZT.toZ_eq hrv, ZT.toZ_mul, _root_.mul_comm]
  simp only [ZB.subst_sum]
  refine ZB.toZ_sum_scale prodZB3.rowBody f₂ (f₁.val (var 0) (Syn.shift x₁))
    (Syn.shift N₂) (pairT (var 0) (Syn.shift x)) (Syn.shift x₂) ?_
  ipra_enter [hu₂] using [ZB.subst_val, ZT.subst_eq, subst_pairT, ZT.subst_mul]
  apply ZT.derive
  let Δ2 := lt (var 0) (Syn.subst (fun i => var i.succ) (Syn.subst (fun i => var i.succ) N₂)) :: List.map Fm.shift Δ
  let x'' : PTm (n + 2) := Syn.subst (fun i => var i.succ) (Syn.subst (fun i => var i.succ) x)
  have hr := ZB3.rowBody_val (Γ := Δ2) prodZB3 (var 1) (var 0) x''
  rw [ZT.toZ_eq hr, zb3_mk_val]
  simp only [ZT.subst_mul, ZB.subst_val, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, vec3_two, ZT.toZ_mul]
  have hx₁ : Δ2 ⊢[PRAAx] fstT x'' ≐ Syn.shift (Syn.shift x₁) := by
    simpa only [x'', x, Syn.shift, subst_pairT] using fst_pair (Γ := Δ2) (Syn.shift (Syn.shift x₁)) (Syn.shift (Syn.shift x₂))
  have hx₂ : Δ2 ⊢[PRAAx] sndT x'' ≐ Syn.shift (Syn.shift x₂) := by
    simpa only [x'', x, Syn.shift, subst_pairT] using snd_pair (Γ := Δ2) (Syn.shift (Syn.shift x₁)) (Syn.shift (Syn.shift x₂))
  rw [ZT.toZ_eq (zt_val_congr (.eqRefl _) hx₁), ZT.toZ_eq (zt_val_congr (.eqRefl _) hx₂)]
  rfl

/-- **Product poset Möbius sum**:
`∑_{u₁ < N₁} ∑_{u₂ < N₂} leR₁(u₁, w₁) μ₁(u₁) · leR₂(u₂, w₂) μ₂(u₂) = [w₁ = 0] · [w₂ = 0]`. -/
theorem product_poset_mobius_sum (leR₁ leR₂ : PTm 3) (μ₁ μ₂ : ZB) {N₁ N₂ w₁ w₂ x₁ x₂ : PTm n}
    (hμ₁ : Γ ⊢[PRAAx] isPosetMobius leR₁ μ₁ N₁ x₁)
    (hμ₂ : Γ ⊢[PRAAx] isPosetMobius leR₂ μ₂ N₂ x₂)
    (hw₁ : Γ ⊢[PRAAx] lt w₁ N₁) (hw₂ : Γ ⊢[PRAAx] lt w₂ N₂) :
    let prodZB3 : ZB3 :=
      let v := (posetSumBody leR₁ μ₁).val (var 0) (fstT (var 2)) *
        (posetSumBody leR₂ μ₂).val (var 1) (sndT (var 2))
      ⟨v.pos, v.neg⟩
    Γ ⊢[PRAAx] ZT.eq
      (prodZB3.rows.sum N₁ (pairT N₂ (pairT (pairT w₁ x₁) (pairT w₂ x₂))))
      (ZT.ofNat (eqb w₁ zero * eqb w₂ zero)) := by
  intro prodZB3
  apply ZT.derive
  rw [ZT.toZ_eq (product_doubleSum_factor (posetSumBody leR₁ μ₁) (posetSumBody leR₂ μ₂)
      N₁ N₂ (pairT w₁ x₁) (pairT w₂ x₂)),
    ZT.toZ_mul,
    show ZT.toZ Γ ((posetSumBody leR₁ μ₁).sum N₁ (pairT w₁ x₁)) = ZT.toZ Γ (ZT.ofNat (eqb w₁ zero)) from
      ZT.toZ_eq (isPosetMobius_at hμ₁ hw₁),
    show ZT.toZ Γ ((posetSumBody leR₂ μ₂).sum N₂ (pairT w₂ x₂)) = ZT.toZ Γ (ZT.ofNat (eqb w₂ zero)) from
      ZT.toZ_eq (isPosetMobius_at hμ₂ hw₂),
    zt_toZ_ofNat_mul]

/-- **Product poset additive-weight cancellation** (`single_place_packets.md`, line 232):
whenever both components are nonzero (`0 < w₁ < N₁` and `0 < w₂ < N₂`), any additive weight
`λ₁(u₁) + λ₂(u₂)` sums to `0` against the product Möbius function `μ₁(u₁) μ₂(u₂)`. -/
theorem product_poset_additive_cancellation (leR₁ leR₂ : PTm 3) (μ₁ μ₂ lam₁ lam₂ : ZB)
    {N₁ N₂ w₁ w₂ x₁ x₂ : PTm n}
    (hμ₁ : Γ ⊢[PRAAx] isPosetMobius leR₁ μ₁ N₁ x₁)
    (hμ₂ : Γ ⊢[PRAAx] isPosetMobius leR₂ μ₂ N₂ x₂)
    (hw₁_pos : Γ ⊢[PRAAx] lt zero w₁) (hw₁ : Γ ⊢[PRAAx] lt w₁ N₁)
    (hw₂_pos : Γ ⊢[PRAAx] lt zero w₂) (hw₂ : Γ ⊢[PRAAx] lt w₂ N₂) :
    let z₁ := pairT w₁ x₁
    let z₂ := pairT w₂ x₂
    let sumZB3 : ZB3 :=
      let v := (posetSumBody leR₁ μ₁).val (var 0) (fstT (var 2)) *
        (posetSumBody leR₂ μ₂).val (var 1) (sndT (var 2)) *
        (lam₁.val (var 0) (sndT (fstT (var 2))) + lam₂.val (var 1) (sndT (sndT (var 2))))
      ⟨v.pos, v.neg⟩
    Γ ⊢[PRAAx] ZT.eq (sumZB3.rows.sum N₁ (pairT N₂ (pairT z₁ z₂))) (ZT.ofNat zero) := by
  intro z₁ z₂ sumZB3
  let f₁ : ZB :=
    let v := (posetSumBody leR₁ μ₁).val (var 0) (var 1) * lam₁.val (var 0) (sndT (var 1))
    ⟨v.pos, v.neg⟩
  let f₂ : ZB :=
    let v := (posetSumBody leR₂ μ₂).val (var 0) (var 1) * lam₂.val (var 0) (sndT (var 1))
    ⟨v.pos, v.neg⟩
  let p1 : ZB3 :=
    let v := f₁.val (var 0) (fstT (var 2)) * (posetSumBody leR₂ μ₂).val (var 1) (sndT (var 2))
    ⟨v.pos, v.neg⟩
  let p2 : ZB3 :=
    let v := (posetSumBody leR₁ μ₁).val (var 0) (fstT (var 2)) * f₂.val (var 1) (sndT (var 2))
    ⟨v.pos, v.neg⟩
  have hsplit : Γ ⊢[PRAAx] ZT.eq
      (sumZB3.rows.sum N₁ (pairT N₂ (pairT z₁ z₂)))
      (p1.rows.sum N₁ (pairT N₂ (pairT z₁ z₂)) + p2.rows.sum N₁ (pairT N₂ (pairT z₁ z₂))) := by
    apply ZT.derive
    rw [ZT.toZ_add, ← ZB.toZ_sum_add p1.rows p2.rows N₁ (pairT N₂ (pairT z₁ z₂))]
    refine ZB.toZ_sum_congr sumZB3.rows (p1.rows + p2.rows) _ _ N₁ ?_
    ipra_enter [hu₁] using [ZB.subst_val, ZT.subst_eq, subst_pairT]
    let Δ := lt (var 0) (Syn.subst (fun i => var i.succ) N₁) :: List.map Fm.shift Γ
    let N₂' : PTm (n + 1) := Syn.subst (fun i => var i.succ) N₂
    let z' : PTm (n + 1) := pairT (Syn.subst (fun i => var i.succ) z₁) (Syn.subst (fun i => var i.succ) z₂)
    apply ZT.derive
    change ZT.toZ Δ (sumZB3.rows.val (var 0) (pairT N₂' z')) =
      ZT.toZ Δ ((p1.rows + p2.rows).val (var 0) (pairT N₂' z'))
    rw [ZB.toZ_val_add,
      ZT.toZ_eq (ZB3.rows_val sumZB3 (var 0) N₂' z'),
      ZT.toZ_eq (ZB3.rows_val p1 (var 0) N₂' z'),
      ZT.toZ_eq (ZB3.rows_val p2 (var 0) N₂' z'),
      ← ZB.toZ_sum_add p1.rowBody p2.rowBody N₂' (pairT (var 0) z')]
    refine ZB.toZ_sum_congr sumZB3.rowBody (p1.rowBody + p2.rowBody) (pairT (var 0) z') (pairT (var 0) z') N₂' ?_
    ipra_enter [hu₂] using [ZB.subst_val, ZT.subst_eq, subst_pairT]
    let Δ2 := lt (var 0) (Syn.subst (fun i => var i.succ) N₂') :: List.map Fm.shift Δ
    let z'' : PTm (n + 2) := pairT
      (Syn.subst (fun i => var i.succ) (Syn.subst (fun i => var i.succ) z₁))
      (Syn.subst (fun i => var i.succ) (Syn.subst (fun i => var i.succ) z₂))
    apply ZT.derive
    simp only [z', subst_pairT]
    change ZT.toZ Δ2 (sumZB3.rowBody.val (var 0) (pairT (var 1) z'')) =
      ZT.toZ Δ2 ((p1.rowBody + p2.rowBody).val (var 0) (pairT (var 1) z''))
    rw [ZB.toZ_val_add,
      ZT.toZ_eq (ZB3.rowBody_val sumZB3 (var 1) (var 0) z''),
      ZT.toZ_eq (ZB3.rowBody_val p1 (var 1) (var 0) z''),
      ZT.toZ_eq (ZB3.rowBody_val p2 (var 1) (var 0) z''),
      zb3_mk_val, zb3_mk_val, zb3_mk_val]
    simp only [ZT.subst_mul, ZT.subst_add, ZB.subst_val, subst_fstT, subst_sndT,
      Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, vec3_two, ZT.toZ_mul, ZT.toZ_add]
    rw [zb_mk_val, zb_mk_val]
    simp only [ZT.subst_mul, ZB.subst_val, subst_sndT,
      Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, ZT.toZ_mul]
    ring
  have hne₁ : Γ ⊢[PRAAx] neg (w₁ ≐ zero) :=
    .impI (lt_irrefl zero _ (lt_congr (.eqRefl zero) Prf.hyp0 hw₁_pos.wk))
  have hne₂ : Γ ⊢[PRAAx] neg (w₂ ≐ zero) :=
    .impI (lt_irrefl zero _ (lt_congr (.eqRefl zero) Prf.hyp0 hw₂_pos.wk))
  apply ZT.derive
  rw [ZT.toZ_eq hsplit, ZT.toZ_add,
    ZT.toZ_eq (product_doubleSum_factor f₁ (posetSumBody leR₂ μ₂) N₁ N₂ z₁ z₂),
    ZT.toZ_eq (product_doubleSum_factor (posetSumBody leR₁ μ₁) f₂ N₁ N₂ z₁ z₂),
    ZT.toZ_mul, ZT.toZ_mul,
    show ZT.toZ Γ ((posetSumBody leR₂ μ₂).sum N₂ (pairT w₂ x₂)) = ZT.toZ Γ (ZT.ofNat (eqb w₂ zero)) from
      ZT.toZ_eq (isPosetMobius_at hμ₂ hw₂),
    show ZT.toZ Γ ((posetSumBody leR₁ μ₁).sum N₁ (pairT w₁ x₁)) = ZT.toZ Γ (ZT.ofNat (eqb w₁ zero)) from
      ZT.toZ_eq (isPosetMobius_at hμ₁ hw₁),
    zt_toZ_ofNat_congr (eqb_of_ne hne₂),
    zt_toZ_ofNat_congr (eqb_of_ne hne₁),
    zt_toZ_ofNat_zero]
  ring

/-- **Single-component product poset evaluation** (`single_place_packets.md`, line 232):
when the second component is trivial (`w₂ = 0`, `λ₂(0, x₂) = 0`), the additive-weight product
sum reduces to the single-component Möbius-weighted sum `∑_{u₁ < N₁} leR₁(u₁, w₁) μ₁(u₁) λ₁(u₁)`. -/
theorem product_poset_single_component_eval (leR₁ leR₂ : PTm 3) (μ₁ μ₂ lam₁ lam₂ : ZB)
    {N₁ N₂ w₁ x₁ x₂ : PTm n}
    (htop₂ : Γ ⊢[PRAAx] topOrder leR₂ N₂ x₂)
    (hrefl₂ : Γ ⊢[PRAAx] posetRefl leR₂ N₂ x₂)
    (hμ₂ : Γ ⊢[PRAAx] isPosetMobius leR₂ μ₂ N₂ x₂)
    (h0₂ : Γ ⊢[PRAAx] lt zero N₂)
    (hlam₂0 : Γ ⊢[PRAAx] ZT.eq (lam₂.val zero x₂) (ZT.ofNat zero)) :
    let z₁ := pairT w₁ x₁
    let z₂ := pairT zero x₂
    let f₁ : ZB :=
      let v := (posetSumBody leR₁ μ₁).val (var 0) (var 1) * lam₁.val (var 0) (sndT (var 1))
      ⟨v.pos, v.neg⟩
    let sumZB3 : ZB3 :=
      let v := (posetSumBody leR₁ μ₁).val (var 0) (fstT (var 2)) *
        (posetSumBody leR₂ μ₂).val (var 1) (sndT (var 2)) *
        (lam₁.val (var 0) (sndT (fstT (var 2))) + lam₂.val (var 1) (sndT (sndT (var 2))))
      ⟨v.pos, v.neg⟩
    Γ ⊢[PRAAx] ZT.eq (sumZB3.rows.sum N₁ (pairT N₂ (pairT z₁ z₂))) (f₁.sum N₁ z₁) := by
  intro z₁ z₂ f₁ sumZB3
  let f₂ : ZB :=
    let v := (posetSumBody leR₂ μ₂).val (var 0) (var 1) * lam₂.val (var 0) (sndT (var 1))
    ⟨v.pos, v.neg⟩
  let p1 : ZB3 :=
    let v := f₁.val (var 0) (fstT (var 2)) * (posetSumBody leR₂ μ₂).val (var 1) (sndT (var 2))
    ⟨v.pos, v.neg⟩
  let p2 : ZB3 :=
    let v := (posetSumBody leR₁ μ₁).val (var 0) (fstT (var 2)) * f₂.val (var 1) (sndT (var 2))
    ⟨v.pos, v.neg⟩
  have hsplit : Γ ⊢[PRAAx] ZT.eq
      (sumZB3.rows.sum N₁ (pairT N₂ (pairT z₁ z₂)))
      (p1.rows.sum N₁ (pairT N₂ (pairT z₁ z₂)) + p2.rows.sum N₁ (pairT N₂ (pairT z₁ z₂))) := by
    apply ZT.derive
    rw [ZT.toZ_add, ← ZB.toZ_sum_add p1.rows p2.rows N₁ (pairT N₂ (pairT z₁ z₂))]
    refine ZB.toZ_sum_congr sumZB3.rows (p1.rows + p2.rows) _ _ N₁ ?_
    ipra_enter [hu₁] using [ZB.subst_val, ZT.subst_eq, subst_pairT]
    let Δ := lt (var 0) (Syn.subst (fun i => var i.succ) N₁) :: List.map Fm.shift Γ
    let N₂' : PTm (n + 1) := Syn.subst (fun i => var i.succ) N₂
    let z' : PTm (n + 1) := pairT (Syn.subst (fun i => var i.succ) z₁) (Syn.subst (fun i => var i.succ) z₂)
    apply ZT.derive
    change ZT.toZ Δ (sumZB3.rows.val (var 0) (pairT N₂' z')) =
      ZT.toZ Δ ((p1.rows + p2.rows).val (var 0) (pairT N₂' z'))
    rw [ZB.toZ_val_add,
      ZT.toZ_eq (ZB3.rows_val sumZB3 (var 0) N₂' z'),
      ZT.toZ_eq (ZB3.rows_val p1 (var 0) N₂' z'),
      ZT.toZ_eq (ZB3.rows_val p2 (var 0) N₂' z'),
      ← ZB.toZ_sum_add p1.rowBody p2.rowBody N₂' (pairT (var 0) z')]
    refine ZB.toZ_sum_congr sumZB3.rowBody (p1.rowBody + p2.rowBody) (pairT (var 0) z') (pairT (var 0) z') N₂' ?_
    ipra_enter [hu₂] using [ZB.subst_val, ZT.subst_eq, subst_pairT]
    let Δ2 := lt (var 0) (Syn.subst (fun i => var i.succ) N₂') :: List.map Fm.shift Δ
    let z'' : PTm (n + 2) := pairT
      (Syn.subst (fun i => var i.succ) (Syn.subst (fun i => var i.succ) z₁))
      (Syn.subst (fun i => var i.succ) (Syn.subst (fun i => var i.succ) z₂))
    apply ZT.derive
    simp only [z', subst_pairT]
    change ZT.toZ Δ2 (sumZB3.rowBody.val (var 0) (pairT (var 1) z'')) =
      ZT.toZ Δ2 ((p1.rowBody + p2.rowBody).val (var 0) (pairT (var 1) z''))
    rw [ZB.toZ_val_add,
      ZT.toZ_eq (ZB3.rowBody_val sumZB3 (var 1) (var 0) z''),
      ZT.toZ_eq (ZB3.rowBody_val p1 (var 1) (var 0) z''),
      ZT.toZ_eq (ZB3.rowBody_val p2 (var 1) (var 0) z''),
      zb3_mk_val, zb3_mk_val, zb3_mk_val]
    simp only [ZT.subst_mul, ZT.subst_add, ZB.subst_val, subst_fstT, subst_sndT,
      Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, vec3_two, ZT.toZ_mul, ZT.toZ_add]
    rw [zb_mk_val, zb_mk_val]
    simp only [ZT.subst_mul, ZB.subst_val, subst_sndT,
      Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, ZT.toZ_mul]
    ring
  have hf₂_sum0 : ZT.toZ Γ (f₂.sum N₂ z₂) = 0 := by
    have hp := ZB.toZ_sum_point f₂ (x := z₂) h0₂ ?_
    · rw [hp, zb_mk_val]
      simp only [ZT.subst_mul, ZB.subst_val, subst_sndT, Syn.subst_var,
        Matrix.cons_val_zero, Matrix.cons_val_one, ZT.toZ_mul]
      rw [ZT.toZ_eq (zt_val_congr (.eqRefl zero) (snd_pair zero x₂)),
        ZT.toZ_eq hlam₂0, zt_toZ_ofNat_zero]
      ring
    · ipra_enter [hu, hne] with [htop₂, h0₂] using [ZB.subst_val, ZT.subst_eq, subst_pairT, ZT.subst_ofNat, PTm.subst_zero, subst_topOrder]
      let Δ := neg (var 0 ≐ zero) :: lt (var 0) (Syn.subst (fun i => var i.succ) N₂) :: List.map Fm.shift Γ
      have h0u : Δ ⊢[PRAAx] lt zero (var 0) :=
        .orE (zero_or_succ (var 0))
          (.botE _ (hne.wk.impE Prf.hyp0))
          (le_congr (.eqRefl one) Prf.hyp0.eqSymm (Order.succ_le_succ (zero_le _)))
      have hleR0 : Δ ⊢[PRAAx] inst3 leR₂ (var 0) zero (Syn.shift x₂) ≐ zero :=
        topOrder_at htop₂ hu h0₂ h0u
      apply ZT.derive
      simp only [z₂, subst_pairT, PTm.subst_zero]
      change ZT.toZ Δ (f₂.val (var 0) (pairT zero (Syn.shift x₂))) = ZT.toZ Δ (ZT.ofNat zero)
      rw [zb_mk_val]
      simp only [ZT.subst_mul, ZB.subst_val, subst_sndT, Syn.subst_var,
        Matrix.cons_val_zero, Matrix.cons_val_one, ZT.toZ_mul]
      rw [ZT.toZ_eq (posetSumBody_at leR₂ μ₂ (var 0) zero (Syn.shift x₂)),
        ZT.toZ_mul, zt_toZ_ofNat_congr hleR0, zt_toZ_ofNat_zero]
      ring
  have hμ₂0 : ZT.toZ Γ ((posetSumBody leR₂ μ₂).sum N₂ z₂) = 1 := by
    rw [← posetSum, ZT.toZ_eq (isPosetMobius_at hμ₂ h0₂),
      zt_toZ_ofNat_congr (eqb_of_eq (.eqRefl zero)), zt_toZ_ofNat_one]
  let _ := hrefl₂
  apply ZT.derive
  rw [ZT.toZ_eq hsplit, ZT.toZ_add,
    ZT.toZ_eq (product_doubleSum_factor f₁ (posetSumBody leR₂ μ₂) N₁ N₂ z₁ z₂),
    ZT.toZ_eq (product_doubleSum_factor (posetSumBody leR₁ μ₁) f₂ N₁ N₂ z₁ z₂),
    ZT.toZ_mul, ZT.toZ_mul, hμ₂0, hf₂_sum0]
  ring

/-- **Subspace-socle primary evaluation** (`single_place_packets.md`, line 232):
for `Q ≥ 2`, `r ≥ 1`, and any eigenvalue-orbit sum `S`,
`∑_{j ≤ r} (-1)^j · Q^{j(j-1)/2} · [r choose j]_Q · j · S = -S · primaryWeight Q r`. -/
theorem subspace_socle_primary_eval {Q r : PTm n} (S : ZT n)
    (hQ : Γ ⊢[PRAAx] le two Q) (hr : Γ ⊢[PRAAx] le one r) :
    let body : ZB :=
      let v := sign (var 0) *
        ZT.ofNat (var 0 * staircase (fstT (fstT (var 1))) (var 0) *
          qBinom (fstT (fstT (var 1))) (sndT (fstT (var 1))) (var 0)) *
        ⟨fstT (sndT (var 1)), sndT (sndT (var 1))⟩
      ⟨v.pos, v.neg⟩
    Γ ⊢[PRAAx] ZT.eq
      (body.sum (succ r) (pairT (pairT Q r) (pairT S.pos S.neg)))
      (ZT.ofNat zero - S * primaryWeight Q r) := by
  intro body
  apply ZT.derive
  have hscale :
      ZT.toZ Γ (body.sum (succ r) (pairT (pairT Q r) (pairT S.pos S.neg))) =
      ZT.toZ Γ (-S) * ZT.toZ Γ (primaryWeightSubspaceSum Q r) := by
    rw [primaryWeightSubspaceSum]
    refine ZB.toZ_sum_scale body primaryWeightSubspaceBody (-S) (succ r)
      (pairT (pairT Q r) (pairT S.pos S.neg)) (pairT Q r) ?_
    ipra_enter [hj] using [ZB.subst_val, ZT.subst_eq, subst_pairT, ZT.subst_mul]
    let Δ := lt (var 0) (succ (Syn.subst (fun i => var i.succ) r)) :: List.map Fm.shift Γ
    apply ZT.derive
    let p := pairT (pairT (Syn.shift Q) (Syn.shift r)) (pairT (Syn.shift S.pos) (Syn.shift S.neg))
    have hQr := fst_pair (Γ := Δ) (pairT (Syn.shift Q) (Syn.shift r)) (pairT (Syn.shift S.pos) (Syn.shift S.neg))
    have hSpn := snd_pair (Γ := Δ) (pairT (Syn.shift Q) (Syn.shift r)) (pairT (Syn.shift S.pos) (Syn.shift S.neg))
    have hQ' := (congrFst hQr).eqTrans (fst_pair _ _)
    have hr' := (congrSnd hQr).eqTrans (snd_pair _ _)
    have hSp := (congrFst hSpn).eqTrans (fst_pair _ _)
    have hSn := (congrSnd hSpn).eqTrans (snd_pair _ _)
    have hbody : ZT.toZ Δ (body.val (var 0) p) =
        ZT.toZ Δ (sign (var 0)) *
          ZT.toZ Δ (ZT.ofNat (var 0 * staircase (fstT (fstT p)) (var 0) *
            qBinom (fstT (fstT p)) (sndT (fstT p)) (var 0))) *
          ZT.toZ Δ ⟨fstT (sndT p), sndT (sndT p)⟩ := by
      rw [zb_mk_val]
      simp only [ZT.subst_mul, subst_sign, ZT.subst_ofNat, PTm.subst_mul, subst_staircase,
        subst_qBinom, ZT.toZ_mul]
      simp only [ZT.subst, subst_fstT, subst_sndT, Syn.subst_var,
        Matrix.cons_val_zero, Matrix.cons_val_one]
    have hnat : Δ ⊢[PRAAx]
        var 0 * staircase (fstT (fstT p)) (var 0) * qBinom (fstT (fstT p)) (sndT (fstT p)) (var 0) ≐
        var 0 * staircase (Syn.shift Q) (var 0) * qBinom (Syn.shift Q) (Syn.shift r) (var 0) := by
      have hsc : Δ ⊢[PRAAx] staircase (fstT (fstT p)) (var 0) ≐ staircase (Syn.shift Q) (var 0) := by
        ipra_congr (staircase (var 0) (var 1)) with [hQ', (.eqRefl (var 0))] using [subst_staircase]
      have hqb : Δ ⊢[PRAAx] qBinom (fstT (fstT p)) (sndT (fstT p)) (var 0) ≐ qBinom (Syn.shift Q) (Syn.shift r) (var 0) := by
        ipra_congr (qBinom (var 0) (var 1) (var 2)) with [hQ', hr', (.eqRefl (var 0))] using [subst_qBinom]
      exact congrMul (congrMul (.eqRefl _) hsc) hqb
    have hS_eq : ZT.toZ Δ ⟨fstT (sndT p), sndT (sndT p)⟩ =
        ZT.toZ Δ (S.subst (fun i => var i.succ)) := by
      simp only [ZT.toZ, ZT.subst]
      rw [natEq hSp, natEq hSn]
      rfl
    have hpw : ZT.toZ Δ (primaryWeightSubspaceBody.val (var 0) (pairT (Syn.shift Q) (Syn.shift r))) =
        (-ZT.toZ Δ (sign (var 0))) *
          ZT.toZ Δ (ZT.ofNat (var 0 * staircase (fstT (pairT (Syn.shift Q) (Syn.shift r))) (var 0) *
            qBinom (fstT (pairT (Syn.shift Q) (Syn.shift r))) (sndT (pairT (Syn.shift Q) (Syn.shift r))) (var 0))) := by
      rw [primaryWeightSubspaceBody, zb_mk_val]
      simp only [ZT.subst_mul, ZT.subst_neg, subst_sign, ZT.subst_ofNat, PTm.subst_mul,
        subst_staircase, subst_qBinom, subst_fstT, subst_sndT, Syn.subst_var,
        Matrix.cons_val_zero, Matrix.cons_val_one, ZT.toZ_mul, ZT.toZ_neg]
    have hQ2 := fst_pair (Γ := Δ) (Syn.shift Q) (Syn.shift r)
    have hr2 := snd_pair (Γ := Δ) (Syn.shift Q) (Syn.shift r)
    have hnat2 : Δ ⊢[PRAAx]
        var 0 * staircase (fstT (pairT (Syn.shift Q) (Syn.shift r))) (var 0) *
          qBinom (fstT (pairT (Syn.shift Q) (Syn.shift r))) (sndT (pairT (Syn.shift Q) (Syn.shift r))) (var 0) ≐
        var 0 * staircase (Syn.shift Q) (var 0) * qBinom (Syn.shift Q) (Syn.shift r) (var 0) := by
      have hsc : Δ ⊢[PRAAx]
          staircase (fstT (pairT (Syn.shift Q) (Syn.shift r))) (var 0) ≐
          staircase (Syn.shift Q) (var 0) := by
        ipra_congr (staircase (var 0) (var 1)) with [hQ2, (.eqRefl (var 0))] using [subst_staircase]
      have hqb : Δ ⊢[PRAAx]
          qBinom (fstT (pairT (Syn.shift Q) (Syn.shift r))) (sndT (pairT (Syn.shift Q) (Syn.shift r))) (var 0) ≐
          qBinom (Syn.shift Q) (Syn.shift r) (var 0) := by
        ipra_congr (qBinom (var 0) (var 1) (var 2)) with [hQ2, hr2, (.eqRefl (var 0))] using [subst_qBinom]
      exact congrMul (congrMul (.eqRefl _) hsc) hqb
    change ZT.toZ Δ (body.val (var 0) p) =
      ZT.toZ Δ ((-S.subst (fun i => var i.succ)) *
        primaryWeightSubspaceBody.val (var 0) (pairT (Syn.shift Q) (Syn.shift r)))
    rw [ZT.toZ_mul, ZT.toZ_neg, hbody, zt_toZ_ofNat_congr hnat, hS_eq, hpw, zt_toZ_ofNat_congr hnat2]
    ring
  rw [hscale, ← ZT.toZ_eq (primaryWeight_subspace_sum hQ hr),
    ZT.toZ_neg, ZT.toZ_sub, zt_toZ_ofNat_zero, ZT.toZ_mul]
  ring

end LeanProofs.IPRA.Combinatorics.FinitePosetMobius

#print axioms LeanProofs.IPRA.Combinatorics.FinitePosetMobius.posetSumBody_at
#print axioms LeanProofs.IPRA.Combinatorics.FinitePosetMobius.posetSum_eq_prefix
#print axioms LeanProofs.IPRA.Combinatorics.FinitePosetMobius.posetSum_split_top
#print axioms LeanProofs.IPRA.Combinatorics.FinitePosetMobius.posetMobius_at_zero
#print axioms LeanProofs.IPRA.Combinatorics.FinitePosetMobius.posetMobius_unique
#print axioms LeanProofs.IPRA.Combinatorics.FinitePosetMobius.poset_mobius_inversion_forward
#print axioms LeanProofs.IPRA.Combinatorics.FinitePosetMobius.poset_mobius_inversion_backward
#print axioms LeanProofs.IPRA.Combinatorics.FinitePosetMobius.posetMobius_socle_vanishing
#print axioms LeanProofs.IPRA.Combinatorics.FinitePosetMobius.posetWeightedSum_restrict_socle
#print axioms LeanProofs.IPRA.Combinatorics.FinitePosetMobius.product_doubleSum_factor
#print axioms LeanProofs.IPRA.Combinatorics.FinitePosetMobius.product_poset_mobius_sum
#print axioms LeanProofs.IPRA.Combinatorics.FinitePosetMobius.product_poset_additive_cancellation
#print axioms LeanProofs.IPRA.Combinatorics.FinitePosetMobius.product_poset_single_component_eval
#print axioms LeanProofs.IPRA.Combinatorics.FinitePosetMobius.subspace_socle_primary_eval
