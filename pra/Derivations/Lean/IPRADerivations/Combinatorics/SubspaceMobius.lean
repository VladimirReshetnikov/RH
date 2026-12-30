import IPRADerivations.Combinatorics.GaussianBinomialSymmetry
import IPRADerivations.Combinatorics.ParabolicFlags
import IPRADerivations.Combinatorics.FrameMoments.AlternatingTerms
import IPRADerivations.Foundations.SignedSumLemmas
import IPRADerivations.Foundations.BoundedInduction
import IPRADerivations.Core.SumTactics
import IPRADerivations.Core.ProdLemmas

/-! # Signed `q`-binomial theorem, subspace Möbius inversion, `q`-Vandermonde, and primary-weight sum in iPRA

Pure `Combinatorics/` module (zero direct `Analysis/`, `AnalyticNumberTheory/`, or `GRH/` imports;
zero transitive `GRH/` imports; zero `sorryAx`; standard Lean axioms only) formalizing the
subspace-lattice identities from `pra/docs/reports/grh_ipra_proof/single_place_packets.md`
(lines 98–114):

1. **Section 1 — Sign arithmetic, general signed primitive-recursive product `zprod`, and `zpow`** (7 theorems):
   - `sign_add`, `sign_sq`, `zprod_zero`, `zprod_succ`, `zprod_ext`, `zpow_zero`, `zpow_succ`.
2. **Section 2 — Signed `q`-Pochhammer product and Cauchy's `q`-binomial theorem** (4 theorems):
   - `qPochhammer_zero`, `qPochhammer_succ`, `cauchy_qBinom_theorem`, `cauchy_qBinom_one`.
3. **Section 3 — Subspace Möbius orthogonality, `q`-Möbius inversion, and `q`-Vandermonde** (8 theorems):
   - `qPochhammer_diag_zero`, `subspace_mobius_sum`, `qBinom_subset_identity`,
     `subspace_mobius_orthogonality_left`, `subspace_mobius_orthogonality_right`,
     `subspace_mobius_inversion_forward`, `subspace_mobius_inversion_backward`, `qVandermonde`.
4. **Section 4 — Primary-weight derivative identity and cleared primary-norm identity** (5 theorems):
   - `primaryWeight_one`, `primaryWeight_succ`, `primaryWeight_eq_qPochhammer`,
     `primaryWeight_subspace_sum`, `primary_norm_cleared_identity`.

Every theorem is proved directly inside `Prf PRAAx`.
-/

set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 2000

namespace LeanProofs.IPRA.Combinatorics.SubspaceMobius

open_ipra
open LeanProofs.IPRA.Common (pos_of_one_le one_le_of_pos one_le_two one_le_mul mul_cancel_eq)
open LeanProofs.IPRA.Foundations.PowerStaircase (staircase subst_staircase stair_succ)
open LeanProofs.IPRA.Combinatorics.GaussianBinomial
  (qFactorial subst_qFactorial qFactorial_zero qFactorial_succ qFactorial_last qFactorial_pos
   qDen qBinom subst_qBinom qBinom_spec qBinom_gt_zero qBinom_zero_right qBinom_self
   qBinom_recurrence qBinom_symm)
open LeanProofs.IPRA.Combinatorics.ParabolicFlags (glOrder)
open LeanProofs.IPRA.Combinatorics.FrameMoments (sign subst_sign sign_zero sign_succ)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Local helpers -/

private theorem subst_pw_local {k r : ℕ} (σ : Fin k → PTm r) (a b : PTm k) :
    Syn.subst σ (pw a b) = pw (Syn.subst σ a) (Syn.subst σ b) := by
  simp [pw, subst_ap2]

private theorem subst_one_local {k r : ℕ} (σ : Fin k → PTm r) :
    Syn.subst σ (one : PTm k) = one := by
  simp [one]

private theorem subst_glOrder_local {k r : ℕ} (σ : Fin k → PTm r) (Q m : PTm k) :
    Syn.subst σ (glOrder Q m) = glOrder (Syn.subst σ Q) (Syn.subst σ m) := by
  simp [glOrder, subst_staircase, subst_qFactorial]

private theorem qBinom_congr_local {Q₁ Q₂ m₁ m₂ k₁ k₂ : PTm n}
    (hQ : Γ ⊢[PRAAx] Q₁ ≐ Q₂) (hm : Γ ⊢[PRAAx] m₁ ≐ m₂) (hk : Γ ⊢[PRAAx] k₁ ≐ k₂) :
    Γ ⊢[PRAAx] qBinom Q₁ m₁ k₁ ≐ qBinom Q₂ m₂ k₂ := by
  ipra_congr (qBinom (var 0) (var 1) (var 2) : PTm 3)
    with [hQ, hm, hk] using [subst_qBinom]

private theorem staircase_zero_local (Q : PTm n) : Γ ⊢[PRAAx] staircase Q zero ≐ one :=
  prod_zero _ _

private theorem staircase_congr_local {Q₁ Q₂ m₁ m₂ : PTm n}
    (hQ : Γ ⊢[PRAAx] Q₁ ≐ Q₂) (hm : Γ ⊢[PRAAx] m₁ ≐ m₂) :
    Γ ⊢[PRAAx] staircase Q₁ m₁ ≐ staircase Q₂ m₂ := by
  ipra_congr (staircase (var 0) (var 1) : PTm 2)
    with [hQ, hm] using [subst_staircase]

private theorem zt_eq_refl (X : ZT n) : Γ ⊢[PRAAx] ZT.eq X X :=
  ZT.derive rfl

private theorem zt_ofNat_inj {a b : PTm n} (h : Γ ⊢[PRAAx] ZT.eq (ZT.ofNat a) (ZT.ofNat b)) :
    Γ ⊢[PRAAx] a ≐ b :=
  (add_zero a).eqSymm.eqTrans (h.eqTrans (add_zero b))

private theorem zt_eq_congr {a₁ a₂ b₁ b₂ : ZT n}
    (ha : ZT.toZ Γ a₁ = ZT.toZ Γ a₂) (hb : ZT.toZ Γ b₁ = ZT.toZ Γ b₂) :
    ZT.toZ Γ a₁ = ZT.toZ Γ b₁ ↔ ZT.toZ Γ a₂ = ZT.toZ Γ b₂ := by
  rw [ha, hb]

private theorem zt_toZ_ofNat_congr {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) :
    ZT.toZ Γ (ZT.ofNat a) = ZT.toZ Γ (ZT.ofNat b) := by
  simp only [ZT.toZ_ofNat, natEq h]

private theorem zt_toZ_sign_congr {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) :
    ZT.toZ Γ (sign a) = ZT.toZ Γ (sign b) := by
  have h1 : Γ ⊢[PRAAx] ZT.eq (sign a) (sign b) := by
    apply ZT.derive
    have he := congrFst (by ipra_congr (pairT (sign (var 0)).pos (sign (var 0)).neg : PTm 1)
      with [h] using [subst_pairT, subst_sign] :
        Γ ⊢[PRAAx] pairT (sign a).pos (sign a).neg ≐ pairT (sign b).pos (sign b).neg)
    have h1p : Γ ⊢[PRAAx] (sign a).pos ≐ (sign b).pos :=
      (fst_pair _ _).eqSymm.eqTrans (he.eqTrans (fst_pair _ _))
    have h1n : Γ ⊢[PRAAx] (sign a).neg ≐ (sign b).neg :=
      (snd_pair _ _).eqSymm.eqTrans
        ((congrSnd (by ipra_congr (pairT (sign (var 0)).pos (sign (var 0)).neg : PTm 1)
          with [h] using [subst_pairT, subst_sign] :
            Γ ⊢[PRAAx] pairT (sign a).pos (sign a).neg ≐ pairT (sign b).pos (sign b).neg)).eqTrans
          (snd_pair _ _))
    simp only [ZT.toZ, natEq h1p, natEq h1n]
  exact ZT.toZ_eq h1

private theorem zt_toZ_ofNat_zero : ZT.toZ Γ (ZT.ofNat (zero : PTm n)) = 0 := by
  simp [ZT.toZ_ofNat, LeanProofs.IPRA.Q.mk_zero]

private theorem zt_toZ_ofNat_one : ZT.toZ Γ (ZT.ofNat (one : PTm n)) = 1 := by
  simp [ZT.toZ_ofNat, one, LeanProofs.IPRA.Q.mk_succ, LeanProofs.IPRA.Q.mk_zero]

private theorem zt_toZ_ofNat_add (a b : PTm n) :
    ZT.toZ Γ (ZT.ofNat (a + b)) = ZT.toZ Γ (ZT.ofNat a) + ZT.toZ Γ (ZT.ofNat b) := by
  simp [ZT.toZ_ofNat, LeanProofs.IPRA.Q.mk_add]

private theorem zt_toZ_ofNat_mul (a b : PTm n) :
    ZT.toZ Γ (ZT.ofNat (a * b)) = ZT.toZ Γ (ZT.ofNat a) * ZT.toZ Γ (ZT.ofNat b) := by
  simp [ZT.toZ_ofNat, LeanProofs.IPRA.Q.mk_mul]

/-! ## Section 1 — Sign arithmetic, signed product `zprod`, and signed power `zpow` -/

/-- Multiplicativity of the alternating sign: `(-1)^{a + b} = (-1)^a · (-1)^b`. -/
theorem sign_add (a b : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (sign (a + b)) (sign a * sign b) := by
  ipra_induct b using [ZT.subst_eq, ZT.subst_mul, subst_sign, PTm.subst_add]
  · apply ZT.derive
    rw [zt_toZ_sign_congr (add_zero a), ZT.toZ_mul, sign_zero]
    ring
  · ipra_step [ih] using [ZT.subst_eq, ZT.subst_mul, subst_sign, PTm.subst_add]
    ipra_scope k sh Δ shifting [a]
    apply ZT.derive
    have hs_sign : LeanProofs.IPRA.InductTactics.ztShift (sign a) = sign (Syn.subst (fun i => var i.succ) a) :=
      subst_sign _ a
    have hih := ZT.toZ_eq ih
    have hs_z : ZT.toZ Δ (LeanProofs.IPRA.InductTactics.ztShift (sign a)) =
        ZT.toZ Δ (sign (Syn.subst (fun i => var i.succ) a)) :=
      congrArg (ZT.toZ Δ) hs_sign
    rw [ZT.toZ_mul, hs_z] at hih
    change ZT.toZ Δ (sign (Syn.subst (fun i => var i.succ) a + succ (var 0))) =
      ZT.toZ Δ (LeanProofs.IPRA.InductTactics.ztShift (sign a) * sign (succ (var 0)))
    rw [zt_toZ_sign_congr (add_succ (Syn.subst (fun i => var i.succ) a) (var 0)),
      sign_succ, ZT.toZ_mul, hs_z, sign_succ]
    linear_combination -hih

/-- Idempotence of the alternating sign: `(-1)^a · (-1)^a = 1`. -/
theorem sign_sq (a : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (sign a * sign a) (ZT.ofNat one) := by
  ipra_induct a using [ZT.subst_eq, ZT.subst_mul, subst_sign, ZT.subst_ofNat, subst_one_local]
  · apply ZT.derive
    rw [ZT.toZ_mul, sign_zero, zt_toZ_ofNat_one]
    ring
  · ipra_step [ih] using [ZT.subst_eq, ZT.subst_mul, subst_sign, ZT.subst_ofNat, subst_one_local]
    ipra_scope k sh Δ
    apply ZT.derive
    rw [ZT.toZ_mul, sign_succ]
    have h := ZT.toZ_eq ih
    rw [ZT.toZ_mul] at h
    linear_combination h

/-- Primitive-recursive step computing `(a⁺, a⁻) * (b⁺, b⁻) = (a⁺b⁺ + a⁻b⁻, a⁺b⁻ + a⁻b⁺)`. -/
def zprodStep (f : ZB) : PTm 3 :=
  let ap := fstT (var 1)
  let am := sndT (var 1)
  let bp := bodyStep f.pos
  let bm := bodyStep f.neg
  pairT (ap * bp + am * bm) (ap * bm + am * bp)

/-- Primitive-recursive signed product accumulator over `i < N`. -/
def zprodF (f : ZB) : PR 2 := rec2 (pairT one zero) (zprodStep f)

/-- Signed product `∏_{i < N} f(i, x)` as a `ZT`. -/
def zprod (f : ZB) (N x : PTm n) : ZT n :=
  ⟨fstT (ap2 (zprodF f) N x), sndT (ap2 (zprodF f) N x)⟩

@[simp] theorem subst_zprod {k : ℕ} (σ : Fin n → PTm k) (f : ZB) (N x : PTm n) :
    (zprod f N x).subst σ = zprod f (Syn.subst σ N) (Syn.subst σ x) := by
  simp only [zprod, ZT.subst, subst_fstT, subst_sndT, subst_ap2]

private theorem zprod_congr {f : ZB} {N₁ N₂ x₁ x₂ : PTm n}
    (hN : Γ ⊢[PRAAx] N₁ ≐ N₂) (hx : Γ ⊢[PRAAx] x₁ ≐ x₂) :
    Γ ⊢[PRAAx] ZT.eq (zprod f N₁ x₁) (zprod f N₂ x₂) := by
  apply ZT.derive
  have h1 : Γ ⊢[PRAAx] ap2 (zprodF f) N₁ x₁ ≐ ap2 (zprodF f) N₂ x₂ :=
    congrAp2 (zprodF f) hN hx
  simp only [zprod, ZT.toZ, natEq (congrFst h1), natEq (congrSnd h1)]

/-- Empty signed product: `∏_{i < 0} f(i, x) = 1`. -/
theorem zprod_zero (f : ZB) (x : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (zprod f zero x) (ZT.ofNat one) := by
  have h0 := rec2_zero (Γ := Γ) (pairT one zero) (zprodStep f) x
  have h0' : Γ ⊢[PRAAx] ap2 (zprodF f) zero x ≐ pairT one zero := by
    simpa only [zprodF, subst_pairT, subst_one_local, PTm.subst_zero] using h0
  apply ZT.derive
  have hp := (congrFst h0').eqTrans (fst_pair one zero)
  have hm := (congrSnd h0').eqTrans (snd_pair one zero)
  simp only [zprod, ZT.toZ, ZT.ofNat, natEq hp, natEq hm, LeanProofs.IPRA.Q.mk_zero, map_zero]

/-- Step law for signed products: `∏_{i < k + 1} f(i, x) = (∏_{i < k} f(i, x)) · f(k, x)`. -/
theorem zprod_succ (f : ZB) (k x : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (zprod f (succ k) x) (zprod f k x * f.val k x) := by
  have hs := rec2_succ (Γ := Γ) (pairT one zero) (zprodStep f) k x
  have hs' : Γ ⊢[PRAAx]
      ap2 (zprodF f) (succ k) x ≐
        pairT
          (fstT (ap2 (zprodF f) k x) * inst2 f.pos k x + sndT (ap2 (zprodF f) k x) * inst2 f.neg k x)
          (fstT (ap2 (zprodF f) k x) * inst2 f.neg k x + sndT (ap2 (zprodF f) k x) * inst2 f.pos k x) := by
    simpa only [zprodF, zprodStep, subst_pairT, subst_fstT, subst_sndT,
      PTm.subst_add, PTm.subst_mul, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.tail_cons, subst_bodyStep, inst2] using hs
  apply ZT.derive
  have hp := (congrFst hs').eqTrans (fst_pair _ _)
  have hm := (congrSnd hs').eqTrans (snd_pair _ _)
  rw [ZT.toZ_mul]
  simp only [zprod, ZB.val, ZT.toZ, natEq hp, natEq hm, LeanProofs.IPRA.Q.mk_add, LeanProofs.IPRA.Q.mk_mul, map_add, map_mul]
  ring

private def zprodEqAll (f g : ZB) (N x y : PTm n) : Fm PTm n :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    ZT.eq (f.val (var 0) (Syn.shift x)) (g.val (var 0) (Syn.shift y)))

private theorem subst_zprodEqAll {k : ℕ} (σ : Fin n → PTm k) (f g : ZB) (N x y : PTm n) :
    (zprodEqAll f g N x y).subst σ =
      zprodEqAll f g (Syn.subst σ N) (Syn.subst σ x) (Syn.subst σ y) := by
  simp only [zprodEqAll, Fm.subst_all, Fm.subst_imp, ZT.subst_eq, subst_lt,
    ZB.subst_val, Syn.subst_var, Syn.up_zero, Syn.subst_up_shift]

private theorem zprodEqAll_at {f g : ZB} {N x y i : PTm n}
    (h : Γ ⊢[PRAAx] zprodEqAll f g N x y) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] ZT.eq (f.val i x) (g.val i y) := by
  have h1 : Γ ⊢[PRAAx] lt i N ⟶ ZT.eq (f.val i x) (g.val i y) := by
    simpa only [Fm.subst_imp, subst_lt, ZT.subst_eq, ZB.subst_val,
      Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using h.allE i
  exact h1.impE hi

/-- Pointwise extensionality for signed products: equal factors below `N` give equal products. -/
theorem zprod_ext (f g : ZB) {N x y : PTm n}
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      ZT.eq (f.val (var 0) (Syn.shift x)) (g.val (var 0) (Syn.shift y)))) :
    Γ ⊢[PRAAx] ZT.eq (zprod f N x) (zprod g N y) := by
  change Γ ⊢[PRAAx] zprodEqAll f g N x y at h
  have hall : ∀ (k : PTm n), Γ ⊢[PRAAx] le k N ⟶ ZT.eq (zprod f k x) (zprod g k y) := by
    intro k
    ipra_induct k using [Fm.subst_imp, subst_le, ZT.subst_eq, subst_zprod]
    · refine .impI (ZT.derive ?_)
      rw [ZT.toZ_eq (zprod_zero f x), ZT.toZ_eq (zprod_zero g y)]
    · ipra_step [ih] with [h]
        using [Fm.subst_imp, subst_le, ZT.subst_eq, subst_zprod, subst_zprodEqAll]
      ipra_scope j sh Δ0 shifting [x]
      refine .impI (ZT.derive ?_)
      let N' := sh N; let y' := sh y
      let Δ := le (succ j) N' :: Δ0
      have hlt_j : Δ ⊢[PRAAx] lt j N' := Prf.hyp0
      have hle_j : Δ ⊢[PRAAx] le j N' := le_trans (le_succ_self j) hlt_j
      have hih : Δ ⊢[PRAAx] ZT.eq (zprod f j (sh x)) (zprod g j (sh y)) :=
        (Prf.wk (ψ := le (succ j) N') ih).impE hle_j
      have hfac : Δ ⊢[PRAAx] ZT.eq (f.val j (sh x)) (g.val j (sh y)) :=
        zprodEqAll_at (Prf.wk (ψ := le (succ j) N') h) hlt_j
      change ZT.toZ Δ (zprod f (succ j) (sh x)) = ZT.toZ Δ (zprod g (succ j) (sh y))
      rw [ZT.toZ_eq (zprod_succ f j (sh x)), ZT.toZ_eq (zprod_succ g j (sh y)),
        ZT.toZ_mul, ZT.toZ_mul, ZT.toZ_eq hih, ZT.toZ_eq hfac]
  exact (hall N).impE (le_refl N)

/-- Factor body for signed powers `X^k`. -/
def zpowFactor : ZB := ⟨fstT (var 1), sndT (var 1)⟩

/-- Signed integer power `X^k` for any `X : ZT n` and `k : PTm n`. -/
def zpow (X : ZT n) (k : PTm n) : ZT n :=
  zprod zpowFactor k (pairT X.pos X.neg)

@[simp] theorem subst_zpow {k : ℕ} (σ : Fin n → PTm k) (X : ZT n) (m : PTm n) :
    (zpow X m).subst σ = zpow (X.subst σ) (Syn.subst σ m) := by
  rw [zpow, subst_zprod, subst_pairT]; rfl

private theorem zpowFactor_at (X : ZT n) (i : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (zpowFactor.val i (pairT X.pos X.neg)) X := by
  apply ZT.derive
  have hp : Γ ⊢[PRAAx] inst2 zpowFactor.pos i (pairT X.pos X.neg) ≐ X.pos := by
    simpa only [zpowFactor, inst2, subst_fstT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one] using
      fst_pair (Γ := Γ) X.pos X.neg
  have hm : Γ ⊢[PRAAx] inst2 zpowFactor.neg i (pairT X.pos X.neg) ≐ X.neg := by
    simpa only [zpowFactor, inst2, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one] using
      snd_pair (Γ := Γ) X.pos X.neg
  simp only [ZB.val, ZT.toZ, natEq hp, natEq hm]

/-- `X^0 = 1` for every signed term `X`. -/
theorem zpow_zero (X : ZT n) :
    Γ ⊢[PRAAx] ZT.eq (zpow X zero) (ZT.ofNat one) :=
  zprod_zero zpowFactor (pairT X.pos X.neg)

/-- `X^{k + 1} = X^k · X` for every signed term `X`. -/
theorem zpow_succ (X : ZT n) (k : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (zpow X (succ k)) (zpow X k * X) := by
  apply ZT.derive
  rw [zpow, ZT.toZ_eq (zprod_succ zpowFactor k (pairT X.pos X.neg)),
    ZT.toZ_mul, ZT.toZ_mul, ZT.toZ_eq (zpowFactor_at X k)]; rfl

private theorem zpow_congr {X Y : ZT n} {a b : PTm n}
    (hXY : Γ ⊢[PRAAx] ZT.eq X Y) (hab : Γ ⊢[PRAAx] a ≐ b) :
    ZT.toZ Γ (zpow X a) = ZT.toZ Γ (zpow Y b) := by
  have heq1 : Γ ⊢[PRAAx] ZT.eq (zpow X a) (zpow X b) :=
    zprod_congr hab (.eqRefl _)
  have heq2 : Γ ⊢[PRAAx] ZT.eq (zpow X b) (zpow Y b) := by
    refine zprod_ext zpowFactor zpowFactor ?_
    ipra_enter [_hi] with [hXY] using [ZT.subst_eq, ZB.subst_val, subst_pairT]
    let S {k : ℕ} (v : PTm k) : PTm (k + 1) := Syn.shift v
    apply ZT.derive
    rw [ZT.toZ_eq (zpowFactor_at (X.subst (fun i => var i.succ)) (var 0)),
      ZT.toZ_eq (zpowFactor_at (Y.subst (fun i => var i.succ)) (var 0)),
      ZT.toZ_eq hXY]
  exact (ZT.toZ_eq heq1).trans (ZT.toZ_eq heq2)

private theorem zpow_one_base (k : PTm n) :
    ZT.toZ Γ (zpow (ZT.ofNat one) k) = 1 := by
  have h : Γ ⊢[PRAAx] ZT.eq (zpow (ZT.ofNat one) k) (ZT.ofNat one) := by
    ipra_induct k using [ZT.subst_eq, subst_zpow, ZT.subst_ofNat, subst_one_local]
    · exact zpow_zero _
    · ipra_step [ih] using [ZT.subst_eq, subst_zpow, ZT.subst_ofNat, subst_one_local]
      ipra_scope j sh Δ
      apply ZT.derive
      have h1 : LeanProofs.IPRA.InductTactics.ztShift (ZT.ofNat (one : PTm n)) = ZT.ofNat one := by
        simp only [LeanProofs.IPRA.InductTactics.ztShift, ZT.subst_ofNat, subst_one_local]
      have hih : ZT.toZ Δ (zpow (ZT.ofNat one) j) = ZT.toZ Δ (ZT.ofNat one) := by
        simpa only [h1] using ZT.toZ_eq ih
      change ZT.toZ Δ (zpow (LeanProofs.IPRA.InductTactics.ztShift (ZT.ofNat one)) (succ j)) =
        ZT.toZ Δ (LeanProofs.IPRA.InductTactics.ztShift (ZT.ofNat one))
      rw [h1, ZT.toZ_eq (zpow_succ (ZT.ofNat one) j), ZT.toZ_mul, hih, zt_toZ_ofNat_one]
      ring
  exact (ZT.toZ_eq h).trans zt_toZ_ofNat_one

private theorem zpow_add (X : ZT n) (a b : PTm n) :
    ZT.toZ Γ (zpow X (a + b)) = ZT.toZ Γ (zpow X a) * ZT.toZ Γ (zpow X b) := by
  have h : Γ ⊢[PRAAx] ZT.eq (zpow X (a + b)) (zpow X a * zpow X b) := by
    ipra_induct b using [ZT.subst_eq, ZT.subst_mul, subst_zpow, PTm.subst_add]
    · apply ZT.derive
      rw [zpow_congr (zt_eq_refl X) (add_zero a), ZT.toZ_mul, ZT.toZ_eq (zpow_zero X), zt_toZ_ofNat_one]
      ring
    · ipra_step [ih] using [ZT.subst_eq, ZT.subst_mul, subst_zpow, PTm.subst_add]
      ipra_scope j sh Δ
      apply ZT.derive
      let X' : ZT (n + 1) := LeanProofs.IPRA.InductTactics.ztShift X
      have hza : LeanProofs.IPRA.InductTactics.ztShift (zpow X a) = zpow X' (sh a) :=
        subst_zpow _ X a
      have h1 : ZT.toZ Δ (zpow X' (sh a + succ j)) = ZT.toZ Δ (zpow X' (succ (sh a + j))) :=
        zpow_congr (Γ := Δ) (zt_eq_refl X') (add_succ (sh a) j)
      have hza_z : ZT.toZ Δ (LeanProofs.IPRA.InductTactics.ztShift (zpow X a)) = ZT.toZ Δ (zpow X' (sh a)) :=
        congrArg (ZT.toZ Δ) hza
      have hih : ZT.toZ Δ (zpow X' (sh a + j)) = ZT.toZ Δ (zpow X' (sh a)) * ZT.toZ Δ (zpow X' j) := by
        have h0 := ZT.toZ_eq ih
        rw [ZT.toZ_mul, hza_z] at h0
        exact h0
      change ZT.toZ Δ (zpow X' (sh a + succ j)) =
        ZT.toZ Δ (LeanProofs.IPRA.InductTactics.ztShift (zpow X a) * zpow X' (succ j))
      rw [h1, ZT.toZ_eq (zpow_succ X' (sh a + j)), ZT.toZ_mul, hih,
        ZT.toZ_mul, hza_z, ZT.toZ_eq (zpow_succ X' j), ZT.toZ_mul]
      ring
  exact (ZT.toZ_eq h).trans (ZT.toZ_mul _ _)

/-! ## Section 2 — Signed `q`-Pochhammer product and Cauchy's `q`-binomial theorem -/

/-- Packed arguments `(Q, (X, Y))` for `qPochhammer`. -/
def qPochArgs (Q : PTm n) (X Y : ZT n) : PTm n :=
  pairT Q (pairT (pairT X.pos X.neg) (pairT Y.pos Y.neg))

@[simp] theorem subst_qPochArgs {k : ℕ} (σ : Fin n → PTm k) (Q : PTm n) (X Y : ZT n) :
    Syn.subst σ (qPochArgs Q X Y) = qPochArgs (Syn.subst σ Q) (X.subst σ) (Y.subst σ) := by
  simp only [qPochArgs, subst_pairT, ZT.subst]

/-- Signed factor `X - Q^i · Y` inside `qPochhammer`. -/
def qPochFactor : ZB :=
  let Q := fstT (var 1)
  let Xp := fstT (fstT (sndT (var 1)))
  let Xm := sndT (fstT (sndT (var 1)))
  let Yp := fstT (sndT (sndT (var 1)))
  let Ym := sndT (sndT (sndT (var 1)))
  let qi := pw Q (var 0)
  ⟨Xp + qi * Ym, Xm + qi * Yp⟩

/-- Finite signed `q`-Pochhammer product `∏_{i < b} (X - Q^i · Y)`. -/
def qPochhammer (Q : PTm n) (X Y : ZT n) (b : PTm n) : ZT n :=
  zprod qPochFactor b (qPochArgs Q X Y)

@[simp] theorem subst_qPochhammer {k : ℕ} (σ : Fin n → PTm k) (Q : PTm n) (X Y : ZT n) (b : PTm n) :
    (qPochhammer Q X Y b).subst σ =
      qPochhammer (Syn.subst σ Q) (X.subst σ) (Y.subst σ) (Syn.subst σ b) := by
  simp only [qPochhammer, subst_zprod, subst_qPochArgs]

private theorem qPochFactor_at (Q : PTm n) (X Y : ZT n) (i : PTm n) :
    ZT.toZ Γ (qPochFactor.val i (qPochArgs Q X Y)) =
      ZT.toZ Γ X - ZT.toZ Γ (ZT.ofNat (pw Q i)) * ZT.toZ Γ Y := by
  let a := qPochArgs Q X Y
  have hQ : Γ ⊢[PRAAx] fstT a ≐ Q := fst_pair _ _
  have hXp : Γ ⊢[PRAAx] fstT (fstT (sndT a)) ≐ X.pos :=
    (congrFst (congrFst (snd_pair _ _))).eqTrans ((congrFst (fst_pair _ _)).eqTrans (fst_pair _ _))
  have hXm : Γ ⊢[PRAAx] sndT (fstT (sndT a)) ≐ X.neg :=
    (congrSnd (congrFst (snd_pair _ _))).eqTrans ((congrSnd (fst_pair _ _)).eqTrans (snd_pair _ _))
  have hYp : Γ ⊢[PRAAx] fstT (sndT (sndT a)) ≐ Y.pos :=
    (congrFst (congrSnd (snd_pair _ _))).eqTrans ((congrFst (snd_pair _ _)).eqTrans (fst_pair _ _))
  have hYm : Γ ⊢[PRAAx] sndT (sndT (sndT a)) ≐ Y.neg :=
    (congrSnd (congrSnd (snd_pair _ _))).eqTrans ((congrSnd (snd_pair _ _)).eqTrans (snd_pair _ _))
  have hqi : Γ ⊢[PRAAx] pw (fstT a) i ≐ pw Q i := congrAp2 powF (.eqRefl i) hQ
  have hpos : Γ ⊢[PRAAx] inst2 qPochFactor.pos i a ≐ X.pos + pw Q i * Y.neg := by
    change Γ ⊢[PRAAx] Syn.subst ![i, a] qPochFactor.pos ≐ _
    simp only [qPochFactor, PTm.subst_add, PTm.subst_mul, subst_pw_local,
      subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact congrAdd hXp (congrMul hqi hYm)
  have hneg : Γ ⊢[PRAAx] inst2 qPochFactor.neg i a ≐ X.neg + pw Q i * Y.pos := by
    change Γ ⊢[PRAAx] Syn.subst ![i, a] qPochFactor.neg ≐ _
    simp only [qPochFactor, PTm.subst_add, PTm.subst_mul, subst_pw_local,
      subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact congrAdd hXm (congrMul hqi hYp)
  show ZT.toZ Γ ⟨inst2 qPochFactor.pos i a, inst2 qPochFactor.neg i a⟩ = _
  simp only [ZT.toZ, ZT.ofNat, natEq hpos, natEq hneg,
    LeanProofs.IPRA.Q.mk_add, LeanProofs.IPRA.Q.mk_mul, LeanProofs.IPRA.Q.mk_zero, map_add, map_mul, map_zero]
  ring

/-- Empty `q`-Pochhammer product: `∏_{i < 0} (X - Q^i Y) = 1`. -/
theorem qPochhammer_zero (Q : PTm n) (X Y : ZT n) :
    Γ ⊢[PRAAx] ZT.eq (qPochhammer Q X Y zero) (ZT.ofNat one) :=
  zprod_zero qPochFactor (qPochArgs Q X Y)

/-- Step law for `q`-Pochhammer products. -/
theorem qPochhammer_succ (Q : PTm n) (X Y : ZT n) (b : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (qPochhammer Q X Y (succ b))
      (qPochhammer Q X Y b * (X - ZT.ofNat (pw Q b) * Y)) := by
  apply ZT.derive
  rw [qPochhammer, ZT.toZ_eq (zprod_succ qPochFactor b (qPochArgs Q X Y)),
    ZT.toZ_mul, ZT.toZ_mul, qPochFactor_at, ZT.toZ_sub, ZT.toZ_mul]; rfl

/-- The `j`-th summand of Cauchy's `q`-binomial expansion:
`(-1)^j · Q^{j(j-1)/2} · [b choose j]_Q · X^{b ∸ j} · Y^j`. -/
def cauchyQBinomTerm (Q b : PTm n) (X Y : ZT n) (j : PTm n) : ZT n :=
  sign j * ZT.ofNat (staircase Q j * qBinom Q b j) * zpow X (monus b j) * zpow Y j

/-- Signed body for `cauchyQBinomSum`, taking `j = var 0` and `pairT b (qPochArgs Q X Y) = var 1`. -/
def cauchyQBinomBody : ZB :=
  let b := fstT (var 1)
  let a := sndT (var 1)
  let Q := fstT a
  let X : ZT 2 := ⟨fstT (fstT (sndT a)), sndT (fstT (sndT a))⟩
  let Y : ZT 2 := ⟨fstT (sndT (sndT a)), sndT (sndT (sndT a))⟩
  let t := cauchyQBinomTerm Q b X Y (var 0)
  ⟨t.pos, t.neg⟩

/-- Cauchy's `q`-binomial sum `∑_{j ≤ b} (-1)^j Q^{j(j-1)/2} [b choose j]_Q X^{b ∸ j} Y^j`. -/
def cauchyQBinomSum (Q : PTm n) (X Y : ZT n) (b : PTm n) : ZT n :=
  cauchyQBinomBody.sum (succ b) (pairT b (qPochArgs Q X Y))

@[simp] theorem subst_cauchyQBinomTerm {k : ℕ} (σ : Fin n → PTm k)
    (Q b : PTm n) (X Y : ZT n) (j : PTm n) :
    (cauchyQBinomTerm Q b X Y j).subst σ =
      cauchyQBinomTerm (Syn.subst σ Q) (Syn.subst σ b) (X.subst σ) (Y.subst σ) (Syn.subst σ j) := by
  simp [cauchyQBinomTerm, ZT.subst_mul, ZT.subst_ofNat, subst_sign,
    subst_staircase, subst_qBinom, subst_zpow, PTm.subst_mul, PTm.subst_monus]

@[simp] theorem subst_cauchyQBinomSum {k : ℕ} (σ : Fin n → PTm k)
    (Q : PTm n) (X Y : ZT n) (b : PTm n) :
    (cauchyQBinomSum Q X Y b).subst σ =
      cauchyQBinomSum (Syn.subst σ Q) (X.subst σ) (Y.subst σ) (Syn.subst σ b) := by
  simp [cauchyQBinomSum, ZB.subst_sum, PTm.subst_succ, subst_pairT, subst_qPochArgs]

private theorem cauchyQBinomBody_at (Q b : PTm n) (X Y : ZT n) (j : PTm n) :
    ZT.toZ Γ (cauchyQBinomBody.val j (pairT b (qPochArgs Q X Y))) =
      ZT.toZ Γ (cauchyQBinomTerm Q b X Y j) := by
  let p := pairT b (qPochArgs Q X Y)
  have hb : Γ ⊢[PRAAx] fstT p ≐ b := fst_pair _ _
  have ha : Γ ⊢[PRAAx] sndT p ≐ qPochArgs Q X Y := snd_pair _ _
  have hQ : Γ ⊢[PRAAx] fstT (sndT p) ≐ Q := (congrFst ha).eqTrans (fst_pair _ _)
  have hXp : Γ ⊢[PRAAx] fstT (fstT (sndT (sndT p))) ≐ X.pos :=
    (congrFst (congrFst (congrSnd ha))).eqTrans
      ((congrFst (congrFst (snd_pair _ _))).eqTrans ((congrFst (fst_pair _ _)).eqTrans (fst_pair _ _)))
  have hXm : Γ ⊢[PRAAx] sndT (fstT (sndT (sndT p))) ≐ X.neg :=
    (congrSnd (congrFst (congrSnd ha))).eqTrans
      ((congrSnd (congrFst (snd_pair _ _))).eqTrans ((congrSnd (fst_pair _ _)).eqTrans (snd_pair _ _)))
  have hYp : Γ ⊢[PRAAx] fstT (sndT (sndT (sndT p))) ≐ Y.pos :=
    (congrFst (congrSnd (congrSnd ha))).eqTrans
      ((congrFst (congrSnd (snd_pair _ _))).eqTrans ((congrFst (snd_pair _ _)).eqTrans (fst_pair _ _)))
  have hYm : Γ ⊢[PRAAx] sndT (sndT (sndT (sndT p))) ≐ Y.neg :=
    (congrSnd (congrSnd (congrSnd ha))).eqTrans
      ((congrSnd (congrSnd (snd_pair _ _))).eqTrans ((congrSnd (snd_pair _ _)).eqTrans (snd_pair _ _)))
  have hX : Γ ⊢[PRAAx] ZT.eq ⟨fstT (fstT (sndT (sndT p))), sndT (fstT (sndT (sndT p)))⟩ X := by
    apply ZT.derive; simp only [ZT.toZ, natEq hXp, natEq hXm]
  have hY : Γ ⊢[PRAAx] ZT.eq ⟨fstT (sndT (sndT (sndT p))), sndT (sndT (sndT (sndT p)))⟩ Y := by
    apply ZT.derive; simp only [ZT.toZ, natEq hYp, natEq hYm]
  have hval : cauchyQBinomBody.val j p =
      cauchyQBinomTerm (fstT (sndT p)) (fstT p)
        ⟨fstT (fstT (sndT (sndT p))), sndT (fstT (sndT (sndT p)))⟩
        ⟨fstT (sndT (sndT (sndT p))), sndT (sndT (sndT (sndT p)))⟩ j := by
    rw [ZB.val]
    dsimp only [cauchyQBinomBody]
    change (cauchyQBinomTerm _ _ _ _ _).subst ![j, p] = _
    rw [subst_cauchyQBinomTerm]
    simp only [ZT.subst, subst_fstT, subst_sndT,
      Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hval]
  simp only [cauchyQBinomTerm, ZT.toZ_mul]
  rw [zt_toZ_ofNat_congr (congrMul (staircase_congr_local hQ (.eqRefl j)) (qBinom_congr_local hQ hb (.eqRefl j))),
    zpow_congr hX (congrMonus hb (.eqRefl j)),
    zpow_congr hY (.eqRefl j)]

private def cauchyPart1Body : ZB :=
  let b' := fstT (var 1)
  let a := sndT (var 1)
  let Q' := fstT a
  let X' : ZT 2 := ⟨fstT (fstT (sndT a)), sndT (fstT (sndT a))⟩
  let Y' : ZT 2 := ⟨fstT (sndT (sndT a)), sndT (sndT (sndT a))⟩
  let t := cauchyQBinomTerm Q' b' X' Y' (succ (var 0))
  ⟨t.pos, t.neg⟩

private theorem cauchyPart1Body_at (Q b : PTm n) (X Y : ZT n) (k : PTm n) :
    ZT.toZ Γ (cauchyPart1Body.val k (pairT b (qPochArgs Q X Y))) =
      ZT.toZ Γ (cauchyQBinomTerm Q b X Y (succ k)) := by
  let p := pairT b (qPochArgs Q X Y)
  have hb : Γ ⊢[PRAAx] fstT p ≐ b := fst_pair _ _
  have ha : Γ ⊢[PRAAx] sndT p ≐ qPochArgs Q X Y := snd_pair _ _
  have hQ : Γ ⊢[PRAAx] fstT (sndT p) ≐ Q := (congrFst ha).eqTrans (fst_pair _ _)
  have hXp : Γ ⊢[PRAAx] fstT (fstT (sndT (sndT p))) ≐ X.pos :=
    (congrFst (congrFst (congrSnd ha))).eqTrans
      ((congrFst (congrFst (snd_pair _ _))).eqTrans ((congrFst (fst_pair _ _)).eqTrans (fst_pair _ _)))
  have hXm : Γ ⊢[PRAAx] sndT (fstT (sndT (sndT p))) ≐ X.neg :=
    (congrSnd (congrFst (congrSnd ha))).eqTrans
      ((congrSnd (congrFst (snd_pair _ _))).eqTrans ((congrSnd (fst_pair _ _)).eqTrans (snd_pair _ _)))
  have hYp : Γ ⊢[PRAAx] fstT (sndT (sndT (sndT p))) ≐ Y.pos :=
    (congrFst (congrSnd (congrSnd ha))).eqTrans
      ((congrFst (congrSnd (snd_pair _ _))).eqTrans ((congrFst (snd_pair _ _)).eqTrans (fst_pair _ _)))
  have hYm : Γ ⊢[PRAAx] sndT (sndT (sndT (sndT p))) ≐ Y.neg :=
    (congrSnd (congrSnd (congrSnd ha))).eqTrans
      ((congrSnd (congrSnd (snd_pair _ _))).eqTrans ((congrSnd (snd_pair _ _)).eqTrans (snd_pair _ _)))
  have hX : Γ ⊢[PRAAx] ZT.eq ⟨fstT (fstT (sndT (sndT p))), sndT (fstT (sndT (sndT p)))⟩ X := by
    apply ZT.derive; simp only [ZT.toZ, natEq hXp, natEq hXm]
  have hY : Γ ⊢[PRAAx] ZT.eq ⟨fstT (sndT (sndT (sndT p))), sndT (sndT (sndT (sndT p)))⟩ Y := by
    apply ZT.derive; simp only [ZT.toZ, natEq hYp, natEq hYm]
  have hval : cauchyPart1Body.val k p =
      cauchyQBinomTerm (fstT (sndT p)) (fstT p)
        ⟨fstT (fstT (sndT (sndT p))), sndT (fstT (sndT (sndT p)))⟩
        ⟨fstT (sndT (sndT (sndT p))), sndT (sndT (sndT (sndT p)))⟩ (succ k) := by
    rw [ZB.val]
    dsimp only [cauchyPart1Body]
    change (cauchyQBinomTerm _ _ _ _ _).subst ![k, p] = _
    rw [subst_cauchyQBinomTerm]
    simp only [ZT.subst, PTm.subst_succ, subst_fstT, subst_sndT,
      Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hval]
  simp only [cauchyQBinomTerm, ZT.toZ_mul]
  rw [zt_toZ_ofNat_congr (congrMul (staircase_congr_local hQ (.eqRefl _)) (qBinom_congr_local hQ hb (.eqRefl _))),
    zpow_congr hX (congrMonus hb (.eqRefl _)),
    zpow_congr hY (.eqRefl _)]

private theorem cauchy_sum_step {Q : PTm n} (hq : Γ ⊢[PRAAx] le two Q) (X Y : ZT n) (b : PTm n) :
    ZT.toZ Γ (cauchyQBinomSum Q X Y (succ b)) =
      ZT.toZ Γ (cauchyQBinomSum Q X Y b) *
        (ZT.toZ Γ X - ZT.toZ Γ (ZT.ofNat (pw Q b)) * ZT.toZ Γ Y) := by
  let p := pairT b (qPochArgs Q X Y)
  let ps := pairT (succ b) (qPochArgs Q X Y)
  have hsplit : ZT.toZ Γ (cauchyQBinomSum Q X Y (succ b)) =
      ZT.toZ Γ (cauchyQBinomBody.val zero ps) +
      ZT.toZ Γ ((ZB.offZB cauchyQBinomBody).sum (succ b) (pairT one ps)) := by
    have h1 := ZB.toZ_sum_split (Γ := Γ) cauchyQBinomBody one (succ b) ps
    have hadd : Γ ⊢[PRAAx] succ (succ b) ≐ one + succ b := by ipra_ring
    rw [cauchyQBinomSum, ZB.toZ_sum_bound_congr cauchyQBinomBody hadd ps, h1,
      ZB.toZ_sum_succ cauchyQBinomBody zero ps, ZB.toZ_sum_zero]
    ring
  have hzero_term : ZT.toZ Γ (cauchyQBinomBody.val zero ps) =
      ZT.toZ Γ X * ZT.toZ Γ (zpow X b) := by
    rw [cauchyQBinomBody_at Q (succ b) X Y zero]
    simp only [cauchyQBinomTerm, ZT.toZ_mul]
    rw [sign_zero, zt_toZ_ofNat_congr (congrMul (staircase_zero_local Q) (qBinom_zero_right hq (succ b))),
      zt_toZ_ofNat_congr (Common.mul_one_right one), zt_toZ_ofNat_one,
      zpow_congr (zt_eq_refl X) (monus_zero (succ b)), ZT.toZ_eq (zpow_succ X b),
      ZT.toZ_mul, ZT.toZ_eq (zpow_zero Y), zt_toZ_ofNat_one]
    ring
  -- Split the shifted sum over k < succ b into part1 (X * tail) and part2 (-Q^b * Y * all)
  let part1Body : ZB := cauchyPart1Body
  let part2Body : ZB := cauchyQBinomBody
  have hpart1_at : ∀ (k : PTm n),
      ZT.toZ Γ (part1Body.val k p) =
        ZT.toZ Γ (cauchyQBinomTerm Q b X Y (succ k)) :=
    cauchyPart1Body_at Q b X Y
  have hrec_sum : ZT.toZ Γ ((ZB.offZB cauchyQBinomBody).sum (succ b) (pairT one ps)) =
      ZT.toZ Γ X * ZT.toZ Γ (part1Body.sum (succ b) p) +
      (-(ZT.toZ Γ (ZT.ofNat (pw Q b)) * ZT.toZ Γ Y)) * ZT.toZ Γ (part2Body.sum (succ b) p) := by
    let pAll := pairT (pairT X.pos X.neg) (pairT (pairT (-(ZT.ofNat (pw Q b) * Y)).pos (-(ZT.ofNat (pw Q b) * Y)).neg) p)
    let mix1 : ZB :=
      let X' : ZT 2 := ⟨fstT (fstT (var 1)), sndT (fstT (var 1))⟩
      let p' := sndT (sndT (var 1))
      let t := X' * part1Body.val (var 0) p'
      ⟨t.pos, t.neg⟩
    let mix2 : ZB :=
      let C' : ZT 2 := ⟨fstT (fstT (sndT (var 1))), sndT (fstT (sndT (var 1)))⟩
      let p' := sndT (sndT (var 1))
      let t := C' * part2Body.val (var 0) p'
      ⟨t.pos, t.neg⟩
    have hmix1 : ZT.toZ Γ (mix1.sum (succ b) pAll) = ZT.toZ Γ X * ZT.toZ Γ (part1Body.sum (succ b) p) := by
      refine ZB.toZ_sum_scale mix1 part1Body X (succ b) pAll p ?_
      ipra_enter [_hk] using [ZT.subst_eq, ZT.subst_mul, ZB.subst_val, subst_pairT]
      apply ZT.derive
      let pAll' := Syn.subst (fun i => var i.succ) pAll
      have hpAll_eq : pAll' =
          pairT (pairT (Syn.subst (fun i => var i.succ) X.pos) (Syn.subst (fun i => var i.succ) X.neg))
            (pairT (pairT (Syn.subst (fun i => var i.succ) (-(ZT.ofNat (pw Q b) * Y)).pos)
              (Syn.subst (fun i => var i.succ) (-(ZT.ofNat (pw Q b) * Y)).neg))
              (Syn.subst (fun i => var i.succ) p)) := by
        dsimp only [pAll', pAll]; simp only [subst_pairT]
      have hX_e : lt (var 0) (succ (Syn.subst (fun i => var i.succ) b)) :: List.map Fm.shift Γ ⊢[PRAAx]
          ZT.eq ⟨fstT (fstT pAll'), sndT (fstT pAll')⟩ (X.subst (fun i => var i.succ)) := by
        rw [hpAll_eq]; apply ZT.derive
        simp only [ZT.toZ, ZT.subst,
          natEq ((congrFst (fst_pair _ _)).eqTrans (fst_pair _ _)),
          natEq ((congrSnd (fst_pair _ _)).eqTrans (snd_pair _ _))]
      have hp_e : lt (var 0) (succ (Syn.subst (fun i => var i.succ) b)) :: List.map Fm.shift Γ ⊢[PRAAx]
          sndT (sndT pAll') ≐ Syn.subst (fun i => var i.succ) p := by
        rw [hpAll_eq]
        exact (congrSnd (snd_pair _ _)).eqTrans (snd_pair _ _)
      have hmix1_val : mix1.val (var 0) pAll' =
          ⟨fstT (fstT pAll'), sndT (fstT pAll')⟩ *
            part1Body.val (var 0) (sndT (sndT pAll')) := by
        rw [ZB.val]; dsimp only [mix1]
        change (({ pos := fstT (fstT (var 1)), neg := sndT (fstT (var 1)) } : ZT 2) *
          part1Body.val (var 0) (sndT (sndT (var 1)))).subst ![var 0, pAll'] = _
        rw [ZT.subst_mul, ZB.subst_val]
        simp only [ZT.subst, subst_fstT, subst_sndT, Syn.subst_var,
          Matrix.cons_val_zero, Matrix.cons_val_one]
      change ZT.toZ _ (mix1.val (var 0) pAll') = _
      rw [hmix1_val, ZT.toZ_mul, ZT.toZ_eq hX_e, ZB.toZ_val_congr part1Body (.eqRefl _) hp_e, ZT.toZ_mul]
    have hmix2 : ZT.toZ Γ (mix2.sum (succ b) pAll) =
        (-(ZT.toZ Γ (ZT.ofNat (pw Q b)) * ZT.toZ Γ Y)) * ZT.toZ Γ (part2Body.sum (succ b) p) := by
      have hsc := ZB.toZ_sum_scale (Γ := Γ) mix2 part2Body (-(ZT.ofNat (pw Q b) * Y)) (succ b) pAll p ?_
      · simpa only [ZT.toZ_neg, ZT.toZ_mul] using hsc
      · ipra_enter [_hk] using [ZT.subst_eq, ZT.subst_mul, ZB.subst_val, subst_pairT,
          ZT.subst_neg, ZT.subst_ofNat, subst_pw_local]
        apply ZT.derive
        let pAll' := Syn.subst (fun i => var i.succ) pAll
        have hpAll_eq : pAll' =
            pairT (pairT (Syn.subst (fun i => var i.succ) X.pos) (Syn.subst (fun i => var i.succ) X.neg))
              (pairT (pairT (Syn.subst (fun i => var i.succ) (-(ZT.ofNat (pw Q b) * Y)).pos)
                (Syn.subst (fun i => var i.succ) (-(ZT.ofNat (pw Q b) * Y)).neg))
                (Syn.subst (fun i => var i.succ) p)) := by
          dsimp only [pAll', pAll]; simp only [subst_pairT]
        have hC_e : lt (var 0) (succ (Syn.subst (fun i => var i.succ) b)) :: List.map Fm.shift Γ ⊢[PRAAx]
            ZT.eq ⟨fstT (fstT (sndT pAll')), sndT (fstT (sndT pAll'))⟩
              ((-(ZT.ofNat (pw Q b) * Y)).subst (fun i => var i.succ)) := by
          rw [hpAll_eq]; apply ZT.derive
          simp only [ZT.toZ, ZT.subst,
            natEq ((congrFst (congrFst (snd_pair _ _))).eqTrans ((congrFst (fst_pair _ _)).eqTrans (fst_pair _ _))),
            natEq ((congrSnd (congrFst (snd_pair _ _))).eqTrans ((congrSnd (fst_pair _ _)).eqTrans (snd_pair _ _)))]
        have hp_e : lt (var 0) (succ (Syn.subst (fun i => var i.succ) b)) :: List.map Fm.shift Γ ⊢[PRAAx]
            sndT (sndT pAll') ≐ Syn.subst (fun i => var i.succ) p := by
          rw [hpAll_eq]
          exact (congrSnd (snd_pair _ _)).eqTrans (snd_pair _ _)
        have hmix2_val : mix2.val (var 0) pAll' =
            ⟨fstT (fstT (sndT pAll')), sndT (fstT (sndT pAll'))⟩ *
              part2Body.val (var 0) (sndT (sndT pAll')) := by
          rw [ZB.val]; dsimp only [mix2]
          change (({ pos := fstT (fstT (sndT (var 1))), neg := sndT (fstT (sndT (var 1))) } : ZT 2) *
            part2Body.val (var 0) (sndT (sndT (var 1)))).subst ![var 0, pAll'] = _
          rw [ZT.subst_mul, ZB.subst_val]
          simp only [ZT.subst, subst_fstT, subst_sndT, Syn.subst_var,
            Matrix.cons_val_zero, Matrix.cons_val_one]
        change ZT.toZ _ (mix2.val (var 0) pAll') = _
        rw [hmix2_val, ZT.toZ_mul, ZT.toZ_eq hC_e, ZB.toZ_val_congr part2Body (.eqRefl _) hp_e,
          ZT.toZ_mul]
        rw [ZT.subst_neg, ZT.subst_mul, ZT.subst_ofNat, subst_pw_local]
    rw [← hmix1, ← hmix2, ← ZB.toZ_sum_add]
    refine ZB.toZ_sum_congr (ZB.offZB cauchyQBinomBody) (mix1 + mix2) (pairT one ps) pAll (succ b) ?_
    ipra_enter [hk] with [hq] using [ZT.subst_eq, ZB.subst_val, subst_pairT, subst_one_local, PTm.subst_succ]
    let S {r : ℕ} (v : PTm r) : PTm (r + 1) := Syn.shift v
    apply ZT.derive
    have hkb : _ ⊢[PRAAx] le (var 0) (S b) := Order.le_of_lt_succ hk
    rw [ZT.toZ_eq (ZB.offZB_val _ _ _ _), ZB.toZ_val_add]
    have h1a : lt (var 0) (succ (Syn.subst (fun i => var i.succ) b)) :: List.map Fm.shift Γ ⊢[PRAAx]
        succ zero + var 0 ≐ succ (var 0) := by ipra_ring
    have hps_eq : Syn.subst (fun i => var i.succ) ps =
        pairT (succ (S b)) (qPochArgs (S Q) (X.subst (fun i => var i.succ)) (Y.subst (fun i => var i.succ))) := by
      dsimp only [S, ps]; simp only [Syn.shift, subst_pairT, PTm.subst_succ, subst_qPochArgs]
    rw [ZB.toZ_val_congr cauchyQBinomBody h1a (.eqRefl _), hps_eq, cauchyQBinomBody_at]
    let Δc := lt (var 0) (succ (Syn.subst (fun i => var i.succ) b)) :: List.map Fm.shift Γ
    let pAll' := Syn.subst (fun i => var i.succ) pAll
    have hpAll_eq : pAll' =
        pairT (pairT (Syn.subst (fun i => var i.succ) X.pos) (Syn.subst (fun i => var i.succ) X.neg))
          (pairT (pairT (Syn.subst (fun i => var i.succ) (-(ZT.ofNat (pw Q b) * Y)).pos)
            (Syn.subst (fun i => var i.succ) (-(ZT.ofNat (pw Q b) * Y)).neg))
            (Syn.subst (fun i => var i.succ) p)) := by
      dsimp only [pAll', pAll]; simp only [subst_pairT]
    have hC_e : Δc ⊢[PRAAx] ZT.eq ⟨fstT (fstT (sndT pAll')), sndT (fstT (sndT pAll'))⟩
        (-(ZT.ofNat (pw (S Q) (S b)) * Y.subst (fun i => var i.succ))) := by
      rw [hpAll_eq]; apply ZT.derive
      have h1 : ZT.subst (fun i => var i.succ) (-(ZT.ofNat (pw Q b) * Y)) =
          -(ZT.ofNat (pw (S Q) (S b)) * Y.subst (fun i => var i.succ)) := by
        simp only [ZT.subst_neg, ZT.subst_mul, ZT.subst_ofNat, subst_pw_local]; rfl
      rw [← h1]
      simp only [ZT.toZ, ZT.subst,
        natEq ((congrFst (congrFst (snd_pair _ _))).eqTrans ((congrFst (fst_pair _ _)).eqTrans (fst_pair _ _))),
        natEq ((congrSnd (congrFst (snd_pair _ _))).eqTrans ((congrSnd (fst_pair _ _)).eqTrans (snd_pair _ _)))]
    have hX_e : Δc ⊢[PRAAx] ZT.eq ⟨fstT (fstT pAll'), sndT (fstT pAll')⟩ (X.subst (fun i => var i.succ)) := by
      rw [hpAll_eq]; apply ZT.derive
      simp only [ZT.toZ, ZT.subst,
        natEq ((congrFst (fst_pair _ _)).eqTrans (fst_pair _ _)),
        natEq ((congrSnd (fst_pair _ _)).eqTrans (snd_pair _ _))]
    have hp_e : Δc ⊢[PRAAx] sndT (sndT pAll') ≐ Syn.subst (fun i => var i.succ) p := by
      rw [hpAll_eq]
      exact (congrSnd (snd_pair _ _)).eqTrans (snd_pair _ _)
    have hp_eq : Syn.subst (fun i => var i.succ) p =
        pairT (S b) (qPochArgs (S Q) (X.subst (fun i => var i.succ)) (Y.subst (fun i => var i.succ))) := by
      dsimp only [S, p]; simp only [Syn.shift, subst_pairT, subst_qPochArgs]
    have hm1 : ZT.toZ Δc (mix1.val (var 0) pAll') =
        ZT.toZ Δc (X.subst (fun i => var i.succ)) *
          ZT.toZ Δc (cauchyQBinomTerm (S Q) (S b) (X.subst (fun i => var i.succ)) (Y.subst (fun i => var i.succ)) (succ (var 0))) := by
      have hmix1_val : mix1.val (var 0) pAll' =
          ⟨fstT (fstT pAll'), sndT (fstT pAll')⟩ *
            part1Body.val (var 0) (sndT (sndT pAll')) := by
        rw [ZB.val]; dsimp only [mix1]
        change (({ pos := fstT (fstT (var 1)), neg := sndT (fstT (var 1)) } : ZT 2) *
          part1Body.val (var 0) (sndT (sndT (var 1)))).subst ![var 0, pAll'] = _
        rw [ZT.subst_mul, ZB.subst_val]
        simp only [ZT.subst, subst_fstT, subst_sndT, Syn.subst_var,
          Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hmix1_val, ZT.toZ_mul, ZT.toZ_eq hX_e, ZB.toZ_val_congr part1Body (.eqRefl _) hp_e,
        hp_eq, cauchyPart1Body_at]
    have hm2 : ZT.toZ Δc (mix2.val (var 0) pAll') =
        (-(ZT.toZ Δc (ZT.ofNat (pw (S Q) (S b))) * ZT.toZ Δc (Y.subst (fun i => var i.succ)))) *
          ZT.toZ Δc (cauchyQBinomTerm (S Q) (S b) (X.subst (fun i => var i.succ)) (Y.subst (fun i => var i.succ)) (var 0)) := by
      have hmix2_val : mix2.val (var 0) pAll' =
          ⟨fstT (fstT (sndT pAll')), sndT (fstT (sndT pAll'))⟩ *
            part2Body.val (var 0) (sndT (sndT pAll')) := by
        rw [ZB.val]; dsimp only [mix2]
        change (({ pos := fstT (fstT (sndT (var 1))), neg := sndT (fstT (sndT (var 1))) } : ZT 2) *
          part2Body.val (var 0) (sndT (sndT (var 1)))).subst ![var 0, pAll'] = _
        rw [ZT.subst_mul, ZB.subst_val]
        simp only [ZT.subst, subst_fstT, subst_sndT, Syn.subst_var,
          Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hmix2_val, ZT.toZ_mul, ZT.toZ_eq hC_e, ZT.toZ_neg, ZT.toZ_mul,
        ZB.toZ_val_congr part2Body (.eqRefl _) hp_e, hp_eq, cauchyQBinomBody_at]
    rw [hm1, hm2]
    have hrec : Δc ⊢[PRAAx] qBinom (S Q) (succ (S b)) (succ (var 0)) ≐
        qBinom (S Q) (S b) (succ (var 0)) + pw (S Q) (monus (S b) (var 0)) * qBinom (S Q) (S b) (var 0) :=
      qBinom_recurrence hq (S b) (var 0)
    have hpow_eq : _ ⊢[PRAAx] pw (S Q) (var 0) * pw (S Q) (monus (S b) (var 0)) ≐ pw (S Q) (S b) :=
      (pw_add (S Q) (var 0) (monus (S b) (var 0))).eqSymm.eqTrans
        (congrAp2 powF (eq_add_of_le hkb).eqSymm (.eqRefl (S Q)))
    have hst := stair_succ (Γ := Δc) (S Q) (var 0)
    have hterm1 : ZT.toZ Δc (sign (succ (var 0))) *
        ZT.toZ Δc (ZT.ofNat (staircase (S Q) (succ (var 0)) * qBinom (S Q) (S b) (succ (var 0)))) *
        ZT.toZ Δc (zpow (X.subst (fun i => var i.succ)) (monus (S b) (var 0))) *
        ZT.toZ Δc (zpow (Y.subst (fun i => var i.succ)) (succ (var 0))) =
        ZT.toZ Δc (X.subst (fun i => var i.succ)) *
          ZT.toZ Δc (cauchyQBinomTerm (S Q) (S b) (X.subst (fun i => var i.succ)) (Y.subst (fun i => var i.succ)) (succ (var 0))) := by
      have hpr : Δc ⊢[PRAAx] ZT.eq
          (sign (succ (var 0)) *
            ZT.ofNat (staircase (S Q) (succ (var 0)) * qBinom (S Q) (S b) (succ (var 0))) *
            zpow (X.subst (fun i => var i.succ)) (monus (S b) (var 0)) *
            zpow (Y.subst (fun i => var i.succ)) (succ (var 0)))
          (X.subst (fun i => var i.succ) *
            cauchyQBinomTerm (S Q) (S b) (X.subst (fun i => var i.succ)) (Y.subst (fun i => var i.succ)) (succ (var 0))) := by
        refine .orE (lt_or_eq_of_le hkb) ?_ ?_
        · apply ZT.derive
          have hms : lt (var 0) (S b) :: Δc ⊢[PRAAx] monus (S b) (var 0) ≐ succ (monus (S b) (succ (var 0))) :=
            Common.monus_succ_of_lt Prf.hyp0
          simp only [cauchyQBinomTerm, ZT.toZ_mul]
          rw [zpow_congr (zt_eq_refl _) hms, ZT.toZ_eq (zpow_succ _ _), ZT.toZ_mul]
          ring
        · apply ZT.derive
          have hgt : (var 0 ≐ S b) :: Δc ⊢[PRAAx] lt (S b) (succ (var 0)) :=
            le_congr (congrSucc Prf.hyp0) (.eqRefl _) (le_refl (succ (var 0)))
          simp only [cauchyQBinomTerm, ZT.toZ_mul]
          rw [zt_toZ_ofNat_congr (congrMul (.eqRefl _) (qBinom_gt_zero _ hgt)),
            zt_toZ_ofNat_congr (mul_zero _), zt_toZ_ofNat_zero]
          ring
      simpa only [ZT.toZ_mul] using ZT.toZ_eq hpr
    have hterm2 : ZT.toZ Δc (sign (succ (var 0))) *
        ZT.toZ Δc (ZT.ofNat (staircase (S Q) (succ (var 0)) * (pw (S Q) (monus (S b) (var 0)) * qBinom (S Q) (S b) (var 0)))) *
        ZT.toZ Δc (zpow (X.subst (fun i => var i.succ)) (monus (S b) (var 0))) *
        ZT.toZ Δc (zpow (Y.subst (fun i => var i.succ)) (succ (var 0))) =
        (-(ZT.toZ Δc (ZT.ofNat (pw (S Q) (S b))) * ZT.toZ Δc (Y.subst (fun i => var i.succ)))) *
          ZT.toZ Δc (cauchyQBinomTerm (S Q) (S b) (X.subst (fun i => var i.succ)) (Y.subst (fun i => var i.succ)) (var 0)) := by
      rw [sign_succ, ZT.toZ_eq (zpow_succ (Y.subst (fun i => var i.succ)) (var 0)), ZT.toZ_mul]
      have hst' : Δc ⊢[PRAAx]
          staircase (S Q) (succ (var 0)) * (pw (S Q) (monus (S b) (var 0)) * qBinom (S Q) (S b) (var 0)) ≐
            pw (S Q) (S b) * (staircase (S Q) (var 0) * qBinom (S Q) (S b) (var 0)) :=
        (congrMul hst (.eqRefl _)).eqTrans
          ((by ipra_ring : Δc ⊢[PRAAx]
              staircase (S Q) (var 0) * pw (S Q) (var 0) * (pw (S Q) (monus (S b) (var 0)) * qBinom (S Q) (S b) (var 0)) ≐
                (pw (S Q) (var 0) * pw (S Q) (monus (S b) (var 0))) * (staircase (S Q) (var 0) * qBinom (S Q) (S b) (var 0))).eqTrans
            (congrMul hpow_eq (.eqRefl _)))
      rw [zt_toZ_ofNat_congr hst', zt_toZ_ofNat_mul]
      simp only [cauchyQBinomTerm, ZT.toZ_mul]
      ring
    simp only [cauchyQBinomTerm, ZT.toZ_mul]
    rw [zpow_congr (zt_eq_refl _) (succ_monus_succ (S b) (var 0)),
      zt_toZ_ofNat_congr (congrMul (.eqRefl (staircase (S Q) (succ (var 0)))) hrec),
      zt_toZ_ofNat_congr (mul_add _ _ _), zt_toZ_ofNat_add]
    simp only [cauchyQBinomTerm, ZT.toZ_mul] at hterm1 hterm2
    dsimp only [Δc] at hterm1 hterm2 ⊢
    linear_combination hterm1 + hterm2
  have hpart1_total : ZT.toZ Γ X * ZT.toZ Γ (part1Body.sum (succ b) p) +
      ZT.toZ Γ X * ZT.toZ Γ (zpow X b) =
      ZT.toZ Γ X * ZT.toZ Γ (cauchyQBinomSum Q X Y b) := by
    have hlast : ZT.toZ Γ (part1Body.val b p) = 0 := by
      rw [hpart1_at b]
      simp only [cauchyQBinomTerm, ZT.toZ_mul]
      rw [zt_toZ_ofNat_congr (congrMul (.eqRefl _) (qBinom_gt_zero Q (le_refl (succ b)))),
        zt_toZ_ofNat_congr (mul_zero _), zt_toZ_ofNat_zero]
      ring
    rw [ZB.toZ_sum_succ part1Body b p, hlast, _root_.add_zero]
    have hsh : ZT.toZ Γ (part1Body.sum b p) =
        ZT.toZ Γ ((ZB.offZB cauchyQBinomBody).sum b (pairT one p)) := by
      refine ZB.toZ_sum_congr part1Body (ZB.offZB cauchyQBinomBody) p (pairT one p) b ?_
      ipra_enter [_hk] using [ZB.subst_val, subst_pairT, subst_one_local]
      apply ZT.derive
      have hp_eq : Syn.subst (fun i => var i.succ) p =
          pairT (Syn.subst (fun i => var i.succ) b)
            (qPochArgs (Syn.subst (fun i => var i.succ) Q)
              (X.subst (fun i => var i.succ)) (Y.subst (fun i => var i.succ))) := by
        simp only [p, subst_pairT, subst_qPochArgs]
      rw [hp_eq, cauchyPart1Body_at, ZT.toZ_eq (ZB.offZB_val _ _ _ _)]
      have h1a : lt (var 0) (Syn.subst (fun i => var i.succ) b) :: List.map Fm.shift Γ ⊢[PRAAx]
          one + var 0 ≐ succ (var 0) := by ipra_ring
      rw [ZB.toZ_val_congr cauchyQBinomBody h1a (.eqRefl _), cauchyQBinomBody_at]
    have hsp := ZB.toZ_sum_split (Γ := Γ) cauchyQBinomBody one b p
    have hadd : Γ ⊢[PRAAx] succ b ≐ one + b := by ipra_ring
    rw [cauchyQBinomSum, ZB.toZ_sum_bound_congr cauchyQBinomBody hadd p, hsp,
      ZB.toZ_sum_succ cauchyQBinomBody zero p, ZB.toZ_sum_zero, _root_.zero_add]
    rw [hsh]
    have hz0 : ZT.toZ Γ (cauchyQBinomBody.val zero p) = ZT.toZ Γ (zpow X b) := by
      rw [cauchyQBinomBody_at Q b X Y zero]
      simp only [cauchyQBinomTerm, ZT.toZ_mul]
      rw [sign_zero, zt_toZ_ofNat_congr (congrMul (staircase_zero_local Q) (qBinom_zero_right hq b)),
        zt_toZ_ofNat_congr (Common.mul_one_right one), zt_toZ_ofNat_one,
        zpow_congr (zt_eq_refl X) (monus_zero b), ZT.toZ_eq (zpow_zero Y), zt_toZ_ofNat_one]
      ring
    rw [hz0]
    ring
  unfold cauchyQBinomSum at hpart1_total hsplit ⊢
  rw [hsplit, hzero_term, hrec_sum]
  dsimp only [part2Body, p]
  linear_combination hpart1_total

/-- **Cauchy's `q`-binomial theorem** (`single_place_packets.md`, line 102):
for `Q ≥ 2` and any signed `X, Y`,
`∏_{i < b} (X - Q^i Y) = ∑_{j ≤ b} (-1)^j Q^{j(j-1)/2} [b choose j]_Q X^{b ∸ j} Y^j`. -/
theorem cauchy_qBinom_theorem {Q : PTm n} (hq : Γ ⊢[PRAAx] le two Q)
    (X Y : ZT n) (b : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (qPochhammer Q X Y b) (cauchyQBinomSum Q X Y b) := by
  ipra_induct b using [ZT.subst_eq, subst_qPochhammer, subst_cauchyQBinomSum]
  · apply ZT.derive
    rw [ZT.toZ_eq (qPochhammer_zero Q X Y), cauchyQBinomSum,
      ZB.toZ_sum_succ cauchyQBinomBody zero, ZB.toZ_sum_zero, _root_.zero_add,
      cauchyQBinomBody_at Q zero X Y zero]
    simp only [cauchyQBinomTerm, ZT.toZ_mul]
    rw [sign_zero, zt_toZ_ofNat_congr (congrMul (staircase_zero_local Q) (qBinom_zero_right hq zero)),
      zt_toZ_ofNat_congr (Common.mul_one_right one), zt_toZ_ofNat_one,
      zpow_congr (zt_eq_refl X) (monus_zero zero), ZT.toZ_eq (zpow_zero X), ZT.toZ_eq (zpow_zero Y), zt_toZ_ofNat_one]
    ring
  · ipra_step [ih] with [hq] using [ZT.subst_eq, subst_qPochhammer, subst_cauchyQBinomSum]
    ipra_scope k sh Δ
    apply ZT.derive
    let X' : ZT (n + 1) := LeanProofs.IPRA.InductTactics.ztShift X
    let Y' : ZT (n + 1) := LeanProofs.IPRA.InductTactics.ztShift Y
    change ZT.toZ Δ (qPochhammer (sh Q) X' Y' (succ k)) =
      ZT.toZ Δ (cauchyQBinomSum (sh Q) X' Y' (succ k))
    have hih : ZT.toZ Δ (qPochhammer (sh Q) X' Y' k) = ZT.toZ Δ (cauchyQBinomSum (sh Q) X' Y' k) :=
      ZT.toZ_eq ih
    have hq' : Δ ⊢[PRAAx] le two (sh Q) := hq
    rw [ZT.toZ_eq (qPochhammer_succ (sh Q) X' Y' k),
      ZT.toZ_mul, ZT.toZ_sub, ZT.toZ_mul, hih, cauchy_sum_step hq']

/-- Specialization of Cauchy's `q`-binomial theorem at `X = 1`, `Y = Z`:
`∏_{i < b} (1 - Q^i Z) = ∑_{j ≤ b} (-1)^j Q^{j(j-1)/2} [b choose j]_Q Z^j`. -/
theorem cauchy_qBinom_one {Q : PTm n} (hq : Γ ⊢[PRAAx] le two Q)
    (Z : ZT n) (b : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (qPochhammer Q (ZT.ofNat one) Z b) (cauchyQBinomSum Q (ZT.ofNat one) Z b) :=
  cauchy_qBinom_theorem hq (ZT.ofNat one) Z b

/-! ## Section 3 — Subspace Möbius orthogonality, `q`-Möbius inversion, and `q`-Vandermonde -/

/-- Vanishing of the diagonal `q`-Pochhammer product: for `b ≥ 1`, `∏_{i < b} (X - Q^i X) = 0`. -/
theorem qPochhammer_diag_zero (Q : PTm n) (X : ZT n) {b : PTm n}
    (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] ZT.eq (qPochhammer Q X X b) (ZT.ofNat zero) := by
  have hb_eq : Γ ⊢[PRAAx] b ≐ succ (pred b) := pos_of_one_le hb
  have hall : ∀ (k : PTm n), Γ ⊢[PRAAx] ZT.eq (qPochhammer Q X X (succ k)) (ZT.ofNat zero) := by
    intro k
    ipra_induct k using [ZT.subst_eq, subst_qPochhammer, ZT.subst_ofNat, PTm.subst_zero, PTm.subst_succ]
    · apply ZT.derive
      rw [ZT.toZ_eq (qPochhammer_succ Q X X zero), ZT.toZ_mul, ZT.toZ_sub, ZT.toZ_mul,
        ZT.toZ_eq (qPochhammer_zero Q X X), zt_toZ_ofNat_congr (pw_zero Q),
        zt_toZ_ofNat_one, zt_toZ_ofNat_zero]
      ring
    · ipra_step [ih] using [ZT.subst_eq, subst_qPochhammer, ZT.subst_ofNat, PTm.subst_zero, PTm.subst_succ]
      ipra_scope j sh Δ
      apply ZT.derive
      have hz0 : LeanProofs.IPRA.InductTactics.ztShift (ZT.ofNat (zero : PTm n)) = ZT.ofNat zero := by
        simp only [LeanProofs.IPRA.InductTactics.ztShift, ZT.subst_ofNat, PTm.subst_zero]
      change ZT.toZ Δ (qPochhammer (sh Q) (LeanProofs.IPRA.InductTactics.ztShift X) (LeanProofs.IPRA.InductTactics.ztShift X) (succ (succ j))) =
        ZT.toZ Δ (LeanProofs.IPRA.InductTactics.ztShift (ZT.ofNat zero))
      have hih : ZT.toZ Δ (qPochhammer (sh Q) (LeanProofs.IPRA.InductTactics.ztShift X) (LeanProofs.IPRA.InductTactics.ztShift X) (succ j)) =
          ZT.toZ Δ (LeanProofs.IPRA.InductTactics.ztShift (ZT.ofNat zero)) := ZT.toZ_eq ih
      rw [ZT.toZ_eq (qPochhammer_succ _ _ _ _), ZT.toZ_mul, hih, hz0, zt_toZ_ofNat_zero]
      ring
  apply ZT.derive
  have h1 : Γ ⊢[PRAAx] ZT.eq (qPochhammer Q X X b) (qPochhammer Q X X (succ (pred b))) :=
    zprod_congr hb_eq (.eqRefl _)
  rw [ZT.toZ_eq h1, ZT.toZ_eq (hall (pred b))]

/-- Signed body for the subspace Möbius sum `∑_{j ≤ b} (-1)^j Q^{j(j-1)/2} [b choose j]_Q`. -/
def subspaceMobiusBody : ZB :=
  let Q := fstT (var 1)
  let b := sndT (var 1)
  let t := sign (var 0) * ZT.ofNat (staircase Q (var 0) * qBinom Q b (var 0))
  ⟨t.pos, t.neg⟩

/-- Subspace Möbius sum `∑_{j ≤ b} (-1)^j Q^{j(j-1)/2} [b choose j]_Q`. -/
def subspaceMobiusSum (Q b : PTm n) : ZT n :=
  subspaceMobiusBody.sum (succ b) (pairT Q b)

@[simp] theorem subst_subspaceMobiusSum {k : ℕ} (σ : Fin n → PTm k) (Q b : PTm n) :
    (subspaceMobiusSum Q b).subst σ = subspaceMobiusSum (Syn.subst σ Q) (Syn.subst σ b) := by
  simp only [subspaceMobiusSum, ZB.subst_sum, PTm.subst_succ, subst_pairT]

private theorem subspaceMobiusBody_at (Q b j : PTm n) :
    ZT.toZ Γ (subspaceMobiusBody.val j (pairT Q b)) =
      ZT.toZ Γ (sign j) * ZT.toZ Γ (ZT.ofNat (staircase Q j * qBinom Q b j)) := by
  have hQ : Γ ⊢[PRAAx] fstT (pairT Q b) ≐ Q := fst_pair Q b
  have hb : Γ ⊢[PRAAx] sndT (pairT Q b) ≐ b := snd_pair Q b
  have hval : subspaceMobiusBody.val j (pairT Q b) =
      sign j * ZT.ofNat (staircase (fstT (pairT Q b)) j * qBinom (fstT (pairT Q b)) (sndT (pairT Q b)) j) := by
    show (sign (var 0) * ZT.ofNat (staircase (fstT (var 1)) (var 0) *
      qBinom (fstT (var 1)) (sndT (var 1)) (var 0))).subst ![j, pairT Q b] = _
    simp only [ZT.subst_mul, ZT.subst_ofNat, subst_sign, PTm.subst_mul,
      subst_staircase, subst_qBinom, subst_fstT, subst_sndT,
      Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hval, ZT.toZ_mul,
    zt_toZ_ofNat_congr (congrMul (staircase_congr_local hQ (.eqRefl j)) (qBinom_congr_local hQ hb (.eqRefl j)))]

private theorem subspaceMobiusSum_eq_cauchy (Q b : PTm n) :
    ZT.toZ Γ (subspaceMobiusSum Q b) =
      ZT.toZ Γ (cauchyQBinomSum Q (ZT.ofNat one) (ZT.ofNat one) b) := by
  refine ZB.toZ_sum_congr subspaceMobiusBody cauchyQBinomBody (pairT Q b)
    (pairT b (qPochArgs Q (ZT.ofNat one) (ZT.ofNat one))) (succ b) ?_
  ipra_enter [_hj] using [ZT.subst_eq, ZB.subst_val, subst_pairT, subst_qPochArgs,
    ZT.subst_ofNat, subst_one_local]
  let S {k : ℕ} (v : PTm k) : PTm (k + 1) := Syn.shift v
  apply ZT.derive
  rw [subspaceMobiusBody_at, cauchyQBinomBody_at]
  simp only [cauchyQBinomTerm, ZT.toZ_mul]
  rw [zpow_one_base, zpow_one_base]
  ring

/-- Subspace Möbius orthogonality sum:
`∑_{j ≤ b} (-1)^j Q^{j(j-1)/2} [b choose j]_Q = [b = 0]`. -/
theorem subspace_mobius_sum {Q b : PTm n} (hq : Γ ⊢[PRAAx] le two Q) :
    Γ ⊢[PRAAx]
      (b ≐ zero ⟶ ZT.eq (subspaceMobiusSum Q b) (ZT.ofNat one)) ⋏
      (le one b ⟶ ZT.eq (subspaceMobiusSum Q b) (ZT.ofNat zero)) := by
  refine .andI (.impI (ZT.derive ?_)) (.impI (ZT.derive ?_))
  · have hc := cauchy_qBinom_theorem (Prf.wk (ψ := b ≐ zero) hq) (ZT.ofNat one) (ZT.ofNat one) b
    rw [subspaceMobiusSum_eq_cauchy, ← ZT.toZ_eq hc, qPochhammer,
      ZT.toZ_eq (zprod_congr (f := qPochFactor) Prf.hyp0 (.eqRefl _)),
      ZT.toZ_eq (zprod_zero _ _)]
  · have hc := cauchy_qBinom_theorem (Prf.wk (ψ := le one b) hq) (ZT.ofNat one) (ZT.ofNat one) b
    rw [subspaceMobiusSum_eq_cauchy, ← ZT.toZ_eq hc,
      ZT.toZ_eq (qPochhammer_diag_zero _ _ Prf.hyp0)]

/-- Subset-chain identity for Gaussian binomial coefficients:
for `Q ≥ 2` and `k ≤ j ≤ m`, `[m choose j]_Q · [j choose k]_Q = [m choose k]_Q · [m ∸ k choose j ∸ k]_Q`. -/
theorem qBinom_subset_identity {Q m j k : PTm n} (hq : Γ ⊢[PRAAx] le two Q)
    (hkj : Γ ⊢[PRAAx] le k j) (hjm : Γ ⊢[PRAAx] le j m) :
    Γ ⊢[PRAAx] qBinom Q m j * qBinom Q j k ≐ qBinom Q m k * qBinom Q (monus m k) (monus j k) := by
  have hQ1 : Γ ⊢[PRAAx] le one Q := le_trans one_le_two hq
  have hkm : Γ ⊢[PRAAx] le k m := le_trans hkj hjm
  have hsub : Γ ⊢[PRAAx] le (monus j k) (monus m k) :=
    le_of_add_le_add_right (c := k)
      (le_congr ((eq_add_of_le hkj).eqTrans (add_comm k (monus j k)))
        ((eq_add_of_le hkm).eqTrans (add_comm k (monus m k))) hjm)
  have hm_sub : Γ ⊢[PRAAx] monus (monus m k) (monus j k) ≐ monus m j := by
    apply zt_ofNat_inj; apply ZT.derive
    simp only [ZT.toZ_ofNat]
    have e1 := natEq (eq_add_of_le hkj)
    have e2 := natEq (eq_add_of_le hjm)
    have e3 := natEq (eq_add_of_le hkm)
    have e4 := natEq (eq_add_of_le hsub)
    simp only [LeanProofs.IPRA.Q.mk_add, map_add] at e1 e2 e3 e4
    linear_combination e1 + e2 - e3 - e4
  have hs1 := qBinom_spec hQ1 hjm
  have hs2 := qBinom_spec hQ1 hkj
  have hs3 := qBinom_spec hQ1 hkm
  have hs4 := qBinom_spec hQ1 hsub
  unfold qDen at hs1 hs2 hs3 hs4
  have hd_pos : Γ ⊢[PRAAx] le one (qFactorial Q k * qFactorial Q (monus j k) * qFactorial Q (monus m j)) :=
    one_le_mul _ _ (one_le_mul _ _ (qFactorial_pos hq k) (qFactorial_pos hq (monus j k)))
      (qFactorial_pos hq (monus m j))
  refine mul_cancel_eq (pos_of_one_le hd_pos) ?_
  have hL : Γ ⊢[PRAAx]
      qFactorial Q k * qFactorial Q (monus j k) * qFactorial Q (monus m j) * (qBinom Q m j * qBinom Q j k) ≐
      qFactorial Q m := by
    have ha : Γ ⊢[PRAAx]
        qFactorial Q k * qFactorial Q (monus j k) * qFactorial Q (monus m j) * (qBinom Q m j * qBinom Q j k) ≐
        (qFactorial Q k * qFactorial Q (monus j k) * qBinom Q j k) * qFactorial Q (monus m j) * qBinom Q m j := by
      ipra_ring
    exact ha.eqTrans ((congrMul (congrMul hs2.eqSymm (.eqRefl _)) (.eqRefl _)).eqTrans hs1.eqSymm)
  have hR : Γ ⊢[PRAAx]
      qFactorial Q k * qFactorial Q (monus j k) * qFactorial Q (monus m j) *
        (qBinom Q m k * qBinom Q (monus m k) (monus j k)) ≐
      qFactorial Q m := by
    have hf_sub : Γ ⊢[PRAAx] qFactorial Q (monus (monus m k) (monus j k)) ≐ qFactorial Q (monus m j) := by
      ipra_congr (qFactorial (var 0) (var 1) : PTm 2) with [.eqRefl Q, hm_sub] using [subst_qFactorial]
    have ha : Γ ⊢[PRAAx]
        qFactorial Q k * qFactorial Q (monus j k) * qFactorial Q (monus m j) *
          (qBinom Q m k * qBinom Q (monus m k) (monus j k)) ≐
        qFactorial Q k * (qFactorial Q (monus j k) * qFactorial Q (monus m j) *
          qBinom Q (monus m k) (monus j k)) * qBinom Q m k := by
      ipra_ring
    have hs4' : Γ ⊢[PRAAx]
        qFactorial Q (monus j k) * qFactorial Q (monus m j) * qBinom Q (monus m k) (monus j k) ≐
        qFactorial Q (monus m k) :=
      (congrMul (congrMul (.eqRefl _) hf_sub.eqSymm) (.eqRefl _)).eqTrans hs4.eqSymm
    exact ha.eqTrans ((congrMul (congrMul (.eqRefl _) hs4') (.eqRefl _)).eqTrans hs3.eqSymm)
  exact hL.eqTrans hR.eqSymm

/-- Left orthogonality body:
`(-1)^t · Q^{t(t-1)/2} · [m choose k + t]_Q · [k + t choose k]_Q`. -/
def mobiusOrthLeftBody : ZB :=
  let Q := fstT (var 1)
  let m := fstT (sndT (var 1))
  let k := sndT (sndT (var 1))
  let t := var 0
  let v := sign t * ZT.ofNat (staircase Q t * (qBinom Q m (k + t) * qBinom Q (k + t) k))
  ⟨v.pos, v.neg⟩

private theorem mobiusOrthLeftBody_at (Q m k t : PTm n) :
    ZT.toZ Γ (mobiusOrthLeftBody.val t (pairT Q (pairT m k))) =
      ZT.toZ Γ (sign t) * ZT.toZ Γ (ZT.ofNat (staircase Q t * (qBinom Q m (k + t) * qBinom Q (k + t) k))) := by
  let p := pairT Q (pairT m k)
  have hQ : Γ ⊢[PRAAx] fstT p ≐ Q := fst_pair _ _
  have hm : Γ ⊢[PRAAx] fstT (sndT p) ≐ m := (congrFst (snd_pair _ _)).eqTrans (fst_pair _ _)
  have hk : Γ ⊢[PRAAx] sndT (sndT p) ≐ k := (congrSnd (snd_pair _ _)).eqTrans (snd_pair _ _)
  have hval : mobiusOrthLeftBody.val t p =
      sign t * ZT.ofNat (staircase (fstT p) t *
        (qBinom (fstT p) (fstT (sndT p)) (sndT (sndT p) + t) *
         qBinom (fstT p) (sndT (sndT p) + t) (sndT (sndT p)))) := by
    show (sign (var 0) * ZT.ofNat (staircase (fstT (var 1)) (var 0) *
      (qBinom (fstT (var 1)) (fstT (sndT (var 1))) (sndT (sndT (var 1)) + var 0) *
       qBinom (fstT (var 1)) (sndT (sndT (var 1)) + var 0) (sndT (sndT (var 1)))))).subst ![t, p] = _
    simp only [ZT.subst_mul, ZT.subst_ofNat, subst_sign, PTm.subst_mul, PTm.subst_add,
      subst_staircase, subst_qBinom, subst_fstT, subst_sndT,
      Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hval, ZT.toZ_mul]
  have hkt := congrAdd hk (.eqRefl t)
  exact congrArg (ZT.toZ Γ (sign t) * ·)
    (zt_toZ_ofNat_congr (congrMul (staircase_congr_local hQ (.eqRefl t))
      (congrMul (qBinom_congr_local hQ hm hkt) (qBinom_congr_local hQ hkt hk))))

/-- Left subspace-Möbius orthogonality: for `Q ≥ 2` and `k ≤ m`,
`∑_{t ≤ m ∸ k} (-1)^t Q^{t(t-1)/2} [m choose k + t]_Q [k + t choose k]_Q = [m = k]`. -/
theorem subspace_mobius_orthogonality_left {Q m k : PTm n}
    (hq : Γ ⊢[PRAAx] le two Q) (hkm : Γ ⊢[PRAAx] le k m) :
    Γ ⊢[PRAAx]
      (m ≐ k ⟶ ZT.eq (mobiusOrthLeftBody.sum (succ (monus m k)) (pairT Q (pairT m k))) (ZT.ofNat one)) ⋏
      (lt k m ⟶ ZT.eq (mobiusOrthLeftBody.sum (succ (monus m k)) (pairT Q (pairT m k))) (ZT.ofNat zero)) := by
  have hfactor : Γ ⊢[PRAAx] ZT.eq (mobiusOrthLeftBody.sum (succ (monus m k)) (pairT Q (pairT m k)))
      (ZT.ofNat (qBinom Q m k) * subspaceMobiusSum Q (monus m k)) := by
    apply ZT.derive
    rw [ZT.toZ_mul]
    refine ZB.toZ_sum_scale mobiusOrthLeftBody subspaceMobiusBody (ZT.ofNat (qBinom Q m k))
      (succ (monus m k)) (pairT Q (pairT m k)) (pairT Q (monus m k)) ?_
    ipra_enter [ht] with [hq, hkm] using [ZT.subst_eq, ZT.subst_mul, ZT.subst_ofNat, ZB.subst_val,
      subst_pairT, subst_qBinom, PTm.subst_monus]
    let S {r : ℕ} (v : PTm r) : PTm (r + 1) := Syn.shift v
    apply ZT.derive
    have htle : lt (var 0) (succ (monus (S m) (S k))) :: List.map Fm.shift Γ ⊢[PRAAx] le (var 0) (monus (S m) (S k)) := Order.le_of_lt_succ ht
    have hkj : lt (var 0) (succ (monus (S m) (S k))) :: List.map Fm.shift Γ ⊢[PRAAx] le (S k) (S k + var 0) := le_add_right (S k) (var 0)
    have hjm := le_congr (.eqRefl _) (eq_add_of_le hkm).eqSymm (add_le_add_left (S k) htle)
    have hsub := qBinom_subset_identity hq hkj hjm
    have hkm_eq : lt (var 0) (succ (monus (S m) (S k))) :: List.map Fm.shift Γ ⊢[PRAAx]
        monus (S k + var 0) (S k) ≐ var 0 := add_monus' (var 0) (S k)
    have hsub' := hsub.eqTrans (congrMul (.eqRefl _) (qBinom_congr_local (.eqRefl _) (.eqRefl _) hkm_eq))
    dsimp only [S, Syn.shift] at hsub'
    rw [mobiusOrthLeftBody_at, ZT.toZ_mul, subspaceMobiusBody_at,
      zt_toZ_ofNat_congr (congrMul (.eqRefl _) hsub'),
      zt_toZ_ofNat_mul, zt_toZ_ofNat_mul, zt_toZ_ofNat_mul]
    ring
  have hm := subspace_mobius_sum (Q := Q) (b := monus m k) hq
  refine .andI (.impI (ZT.derive ?_)) (.impI (ZT.derive ?_))
  · have h0 : (m ≐ k) :: Γ ⊢[PRAAx] monus m k ≐ zero :=
      (congrMonus Prf.hyp0 (.eqRefl k)).eqTrans (monus_self k)
    have hms := hm.andE₁.wk.impE h0
    rw [ZT.toZ_eq hfactor.wk, ZT.toZ_mul, ZT.toZ_eq hms,
      zt_toZ_ofNat_congr (qBinom_congr_local (.eqRefl Q) Prf.hyp0 (.eqRefl k)),
      zt_toZ_ofNat_congr (qBinom_self hq.wk k), zt_toZ_ofNat_one]
    ring
  · have h1 : lt k m :: Γ ⊢[PRAAx] le one (monus m k) :=
      Common.one_le_monus_of_lt k m Prf.hyp0
    have hms := hm.andE₂.wk.impE h1
    rw [ZT.toZ_eq hfactor.wk, ZT.toZ_mul, ZT.toZ_eq hms, zt_toZ_ofNat_zero]
    ring

/-- Right orthogonality body:
`(-1)^{(m ∸ k) ∸ t} · Q^{((m ∸ k) ∸ t)((m ∸ k) ∸ t - 1)/2} · [m choose k + t]_Q · [k + t choose k]_Q`. -/
def mobiusOrthRightBody : ZB :=
  let Q := fstT (var 1)
  let m := fstT (sndT (var 1))
  let k := sndT (sndT (var 1))
  let d := monus (monus m k) (var 0)
  let v := sign d * ZT.ofNat (staircase Q d * (qBinom Q m (k + var 0) * qBinom Q (k + var 0) k))
  ⟨v.pos, v.neg⟩

private theorem mobiusOrthRightBody_at (Q m k t : PTm n) :
    ZT.toZ Γ (mobiusOrthRightBody.val t (pairT Q (pairT m k))) =
      let d := monus (monus m k) t
      ZT.toZ Γ (sign d) * ZT.toZ Γ (ZT.ofNat (staircase Q d * (qBinom Q m (k + t) * qBinom Q (k + t) k))) := by
  let p := pairT Q (pairT m k)
  have hQ : Γ ⊢[PRAAx] fstT p ≐ Q := fst_pair _ _
  have hm : Γ ⊢[PRAAx] fstT (sndT p) ≐ m := (congrFst (snd_pair _ _)).eqTrans (fst_pair _ _)
  have hk : Γ ⊢[PRAAx] sndT (sndT p) ≐ k := (congrSnd (snd_pair _ _)).eqTrans (snd_pair _ _)
  have hd : Γ ⊢[PRAAx] monus (monus (fstT (sndT p)) (sndT (sndT p))) t ≐ monus (monus m k) t :=
    congrMonus (congrMonus hm hk) (.eqRefl t)
  have hkt := congrAdd hk (.eqRefl t)
  have hval : mobiusOrthRightBody.val t p =
      sign (monus (monus (fstT (sndT p)) (sndT (sndT p))) t) *
        ZT.ofNat (staircase (fstT p) (monus (monus (fstT (sndT p)) (sndT (sndT p))) t) *
          (qBinom (fstT p) (fstT (sndT p)) (sndT (sndT p) + t) *
           qBinom (fstT p) (sndT (sndT p) + t) (sndT (sndT p)))) := by
    show (sign (monus (monus (fstT (sndT (var 1))) (sndT (sndT (var 1)))) (var 0)) *
      ZT.ofNat (staircase (fstT (var 1)) (monus (monus (fstT (sndT (var 1))) (sndT (sndT (var 1)))) (var 0)) *
        (qBinom (fstT (var 1)) (fstT (sndT (var 1))) (sndT (sndT (var 1)) + var 0) *
         qBinom (fstT (var 1)) (sndT (sndT (var 1)) + var 0) (sndT (sndT (var 1)))))).subst ![t, p] = _
    simp only [ZT.subst_mul, ZT.subst_ofNat, subst_sign, PTm.subst_mul, PTm.subst_add, PTm.subst_monus,
      subst_staircase, subst_qBinom, subst_fstT, subst_sndT,
      Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hval, ZT.toZ_mul, zt_toZ_sign_congr hd]
  exact congrArg (ZT.toZ Γ (sign (monus (monus m k) t)) * ·)
    (zt_toZ_ofNat_congr (congrMul (staircase_congr_local hQ hd)
      (congrMul (qBinom_congr_local hQ hm hkt) (qBinom_congr_local hQ hkt hk))))

private theorem zb_sum_reverse (b : ZB) (M x : PTm n) :
    let revB : ZB :=
      let d := monus (fstT (var 1)) (var 0)
      let v := b.val d (sndT (var 1))
      ⟨v.pos, v.neg⟩
    ZT.toZ Γ (b.sum (succ M) x) = ZT.toZ Γ (revB.sum (succ M) (pairT M x)) := by
  intro revB
  have hgen : ∀ (r : PTm n), Γ ⊢[PRAAx] le r M ⟶
      ZT.eq (revB.sum (succ r) (pairT M x))
        ((ZB.offZB b).sum (succ r) (pairT (monus M r) x)) := by
    intro r
    ipra_induct r using [Fm.subst_imp, subst_le, ZT.subst_eq, ZB.subst_sum,
      PTm.subst_succ, subst_pairT, PTm.subst_monus]
    · refine .impI (ZT.derive ?_)
      rw [ZB.toZ_sum_succ revB zero, ZB.toZ_sum_zero, _root_.zero_add,
        ZB.toZ_sum_succ (ZB.offZB b) zero, ZB.toZ_sum_zero, _root_.zero_add,
        ZT.toZ_eq (ZB.offZB_val b zero (monus M zero) x)]
      have h1 : le zero M :: Γ ⊢[PRAAx] ZT.eq (revB.val zero (pairT M x)) (b.val M x) := by
        apply ZT.derive
        have hval : revB.val zero (pairT M x) =
            b.val (monus (fstT (pairT M x)) zero) (sndT (pairT M x)) := by
          show (b.val _ _).subst ![zero, pairT M x] = _
          simp only [ZB.subst_val, PTm.subst_monus, subst_fstT, subst_sndT,
            Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [hval]
        exact ZB.toZ_val_congr b ((congrMonus (fst_pair M x) (.eqRefl zero)).eqTrans (monus_zero M))
          (snd_pair M x)
      rw [ZT.toZ_eq h1]
      exact ZB.toZ_val_congr b (((congrAdd (monus_zero M) (.eqRefl zero)).eqTrans (add_zero M)).eqSymm) (.eqRefl x)
    · ipra_step [ih] using [Fm.subst_imp, subst_le, ZT.subst_eq, ZB.subst_sum,
        PTm.subst_succ, subst_pairT, PTm.subst_monus]
      ipra_scope j sh Δ0 shifting [M]
      refine .impI (ZT.derive ?_)
      let x' := sh x
      let Δ := le (succ j) M' :: Δ0
      have hlt_j : Δ ⊢[PRAAx] lt j M' := Prf.hyp0
      have hle_j : Δ ⊢[PRAAx] le j M' := le_trans (le_succ_self j) hlt_j
      have hih : ZT.toZ Δ (revB.sum (succ j) (pairT M' x')) =
          ZT.toZ Δ ((ZB.offZB b).sum (succ j) (pairT (monus M' j) x')) :=
        ZT.toZ_eq ((Prf.wk (ψ := le (succ j) M') ih).impE hle_j)
      change ZT.toZ Δ (revB.sum (succ (succ j)) (pairT M' x')) =
        ZT.toZ Δ ((ZB.offZB b).sum (succ (succ j)) (pairT (monus M' (succ j)) x'))
      rw [ZB.toZ_sum_succ revB (succ j), hih]
      have hsplit := ZB.toZ_sum_split (Γ := Δ) (ZB.offZB b) one (succ j) (pairT (monus M' (succ j)) x')
      have hadd : Δ ⊢[PRAAx] succ (succ j) ≐ one + succ j := by ipra_ring
      rw [ZB.toZ_sum_bound_congr (ZB.offZB b) hadd _, hsplit,
        ZB.toZ_sum_succ (ZB.offZB b) zero, ZB.toZ_sum_zero, _root_.zero_add,
        ZT.toZ_eq (ZB.offZB_val b zero (monus M' (succ j)) x')]
      have htail : ZT.toZ Δ ((ZB.offZB (ZB.offZB b)).sum (succ j)
            (pairT one (pairT (monus M' (succ j)) x'))) =
          ZT.toZ Δ ((ZB.offZB b).sum (succ j) (pairT (monus M' j) x')) := by
        refine ZB.toZ_sum_congr _ _ _ _ (succ j) ?_
        ipra_enter [_hi] with [hlt_j] using [ZT.subst_eq, ZB.subst_val, subst_pairT,
          subst_one_local, PTm.subst_monus]
        let S {k : ℕ} (v : PTm k) : PTm (k + 1) := Syn.shift v
        apply ZT.derive
        rw [ZT.toZ_eq (ZB.offZB_val _ _ _ _), ZT.toZ_eq (ZB.offZB_val _ _ _ _), ZT.toZ_eq (ZB.offZB_val _ _ _ _)]
        have heq_idx :=
          (by ipra_ring : _ ⊢[PRAAx]
            monus (S M') (succ (S j)) + (one + var 0) ≐ succ (monus (S M') (succ (S j))) + var 0).eqTrans
          (congrAdd (Common.monus_succ_of_lt hlt_j).eqSymm (.eqRefl _))
        exact ZB.toZ_val_congr b heq_idx (.eqRefl _)
      have hhead : ZT.toZ Δ (revB.val (succ j) (pairT M' x')) =
          ZT.toZ Δ (b.val (monus M' (succ j) + zero) x') := by
        have hval : revB.val (succ j) (pairT M' x') =
            b.val (monus (fstT (pairT M' x')) (succ j)) (sndT (pairT M' x')) := by
          show (b.val _ _).subst ![succ j, pairT M' x'] = _
          simp only [ZB.subst_val, PTm.subst_monus, subst_fstT, subst_sndT,
            Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [hval]
        exact ZB.toZ_val_congr b
          ((congrMonus (fst_pair M' x') (.eqRefl _)).eqTrans (add_zero _).eqSymm)
          (snd_pair M' x')
      rw [htail, hhead]
      ring
  have hM := ZT.toZ_eq ((hgen M).impE (le_refl M))
  rw [hM]
  refine (ZB.toZ_sum_congr (ZB.offZB b) b (pairT (monus M M) x) x (succ M) ?_).symm
  ipra_enter [_hi] using [ZT.subst_eq, ZB.subst_val, subst_pairT, PTm.subst_monus]
  apply ZT.derive
  rw [ZT.toZ_eq (ZB.offZB_val _ _ _ _)]
  exact ZB.toZ_val_congr b
    ((congrAdd (monus_self (Syn.shift M)) (.eqRefl _)).eqTrans (zero_add _))
    (.eqRefl _)

/-- Right subspace-Möbius orthogonality: for `Q ≥ 2` and `k ≤ m`,
`∑_{t ≤ m ∸ k} (-1)^{(m ∸ k) ∸ t} Q^{((m ∸ k) ∸ t)((m ∸ k) ∸ t - 1)/2} [m choose k + t]_Q [k + t choose k]_Q = [m = k]`. -/
theorem subspace_mobius_orthogonality_right {Q m k : PTm n}
    (hq : Γ ⊢[PRAAx] le two Q) (hkm : Γ ⊢[PRAAx] le k m) :
    Γ ⊢[PRAAx]
      (m ≐ k ⟶ ZT.eq (mobiusOrthRightBody.sum (succ (monus m k)) (pairT Q (pairT m k))) (ZT.ofNat one)) ⋏
      (lt k m ⟶ ZT.eq (mobiusOrthRightBody.sum (succ (monus m k)) (pairT Q (pairT m k))) (ZT.ofNat zero)) := by
  have hrev : Γ ⊢[PRAAx] ZT.eq (mobiusOrthRightBody.sum (succ (monus m k)) (pairT Q (pairT m k)))
      (ZT.ofNat (qBinom Q m k) * subspaceMobiusSum Q (monus m k)) := by
    apply ZT.derive
    rw [ZT.toZ_mul]
    let revMob : ZB :=
      ⟨(subspaceMobiusBody.val (monus (fstT (sndT (var 1))) (var 0))
          (pairT (fstT (var 1)) (fstT (sndT (var 1))))).pos,
       (subspaceMobiusBody.val (monus (fstT (sndT (var 1))) (var 0))
          (pairT (fstT (var 1)) (fstT (sndT (var 1))))).neg⟩
    have hfactor : ZT.toZ Γ (mobiusOrthRightBody.sum (succ (monus m k)) (pairT Q (pairT m k))) =
        ZT.toZ Γ (ZT.ofNat (qBinom Q m k)) *
          ZT.toZ Γ (revMob.sum (succ (monus m k)) (pairT Q (pairT (monus m k) zero))) := by
      refine ZB.toZ_sum_scale mobiusOrthRightBody revMob (ZT.ofNat (qBinom Q m k))
        (succ (monus m k)) (pairT Q (pairT m k)) (pairT Q (pairT (monus m k) zero)) ?_
      ipra_enter [ht] with [hq, hkm] using [ZT.subst_eq, ZT.subst_mul, ZT.subst_ofNat, ZB.subst_val,
        subst_pairT, subst_qBinom, PTm.subst_monus]
      let S {r : ℕ} (v : PTm r) : PTm (r + 1) := Syn.shift v
      apply ZT.derive
      have htle : lt (var 0) (succ (monus (S m) (S k))) :: List.map Fm.shift Γ ⊢[PRAAx] le (var 0) (monus (S m) (S k)) := Order.le_of_lt_succ ht
      have hkj : lt (var 0) (succ (monus (S m) (S k))) :: List.map Fm.shift Γ ⊢[PRAAx] le (S k) (S k + var 0) := le_add_right (S k) (var 0)
      have hjm := le_congr (.eqRefl _) (eq_add_of_le hkm).eqSymm (add_le_add_left (S k) htle)
      have hsub := qBinom_subset_identity hq hkj hjm
      have hkm_eq : lt (var 0) (succ (monus (S m) (S k))) :: List.map Fm.shift Γ ⊢[PRAAx]
        monus (S k + var 0) (S k) ≐ var 0 := add_monus' (var 0) (S k)
      have hsymm := qBinom_symm (S Q) htle
      have hsub' :=
        hsub.eqTrans (congrMul (.eqRefl _) ((qBinom_congr_local (.eqRefl _) (.eqRefl _) hkm_eq).eqTrans hsymm))
      have hrev_at : ZT.toZ (lt (var 0) (succ (monus (S m) (S k))) :: List.map Fm.shift Γ)
            (revMob.val (var 0) (pairT (S Q) (pairT (monus (S m) (S k)) zero))) =
          ZT.toZ (lt (var 0) (succ (monus (S m) (S k))) :: List.map Fm.shift Γ)
            (subspaceMobiusBody.val (monus (monus (S m) (S k)) (var 0)) (pairT (S Q) (monus (S m) (S k)))) := by
        let p := pairT (S Q) (pairT (monus (S m) (S k)) zero)
        have hval : revMob.val (var 0) p =
            subspaceMobiusBody.val (monus (fstT (sndT p)) (var 0)) (pairT (fstT p) (fstT (sndT p))) := by
          show (subspaceMobiusBody.val _ _).subst ![var 0, p] = _
          simp only [ZB.subst_val, PTm.subst_monus, subst_pairT, subst_fstT, subst_sndT,
            Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [hval]
        exact ZB.toZ_val_congr subspaceMobiusBody
          (congrMonus ((congrFst (snd_pair _ _)).eqTrans (fst_pair _ _)) (.eqRefl _))
          (congrPairT (fst_pair _ _) ((congrFst (snd_pair _ _)).eqTrans (fst_pair _ _)))
      dsimp only [S, Syn.shift] at hsub' hrev_at
      rw [mobiusOrthRightBody_at]
      dsimp only
      rw [ZT.toZ_mul, hrev_at, subspaceMobiusBody_at,
        zt_toZ_ofNat_congr (congrMul (.eqRefl _) hsub'), zt_toZ_ofNat_mul, zt_toZ_ofNat_mul,
        zt_toZ_ofNat_mul]
      ring
    rw [hfactor]
    congr 1
    rw [subspaceMobiusSum, zb_sum_reverse subspaceMobiusBody (monus m k) (pairT Q (monus m k))]
    refine ZB.toZ_sum_congr _ _ _ _ (succ (monus m k)) ?_
    ipra_enter [_ht] using [ZT.subst_eq, ZB.subst_val, subst_pairT, PTm.subst_monus, PTm.subst_zero]
    apply ZT.derive
    show ZT.toZ _ ((subspaceMobiusBody.val _ _).subst _) = ZT.toZ _ ((subspaceMobiusBody.val _ _).subst _)
    simp only [ZB.subst_val, PTm.subst_monus, subst_pairT, subst_fstT, subst_sndT,
      Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ZB.toZ_val_congr subspaceMobiusBody
      (congrMonus (((congrFst (snd_pair _ _)).eqTrans (fst_pair _ _)).eqTrans (fst_pair _ _).eqSymm) (.eqRefl _))
      ((congrPairT (fst_pair _ _) ((congrFst (snd_pair _ _)).eqTrans (fst_pair _ _))).eqTrans (snd_pair _ _).eqSymm)
  have hm := subspace_mobius_sum (Q := Q) (b := monus m k) hq
  refine .andI (.impI (ZT.derive ?_)) (.impI (ZT.derive ?_))
  · have h0 : (m ≐ k) :: Γ ⊢[PRAAx] monus m k ≐ zero :=
      (congrMonus Prf.hyp0 (.eqRefl k)).eqTrans (monus_self k)
    have hms := hm.andE₁.wk.impE h0
    rw [ZT.toZ_eq hrev.wk, ZT.toZ_mul, ZT.toZ_eq hms,
      zt_toZ_ofNat_congr (qBinom_congr_local (.eqRefl Q) Prf.hyp0 (.eqRefl k)),
      zt_toZ_ofNat_congr (qBinom_self hq.wk k), zt_toZ_ofNat_one]
    ring
  · have h1 : lt k m :: Γ ⊢[PRAAx] le one (monus m k) :=
      Common.one_le_monus_of_lt k m Prf.hyp0
    have hms := hm.andE₂.wk.impE h1
    rw [ZT.toZ_eq hrev.wk, ZT.toZ_mul, ZT.toZ_eq hms, zt_toZ_ofNat_zero]
    ring

/-- Forward subspace-transform body: `[m choose k]_Q · f(k, x)`. -/
def qBinomTransformBody (f : ZB) : ZB :=
  let Q := fstT (var 1)
  let m := fstT (sndT (var 1))
  let x := sndT (sndT (var 1))
  let v := ZT.ofNat (qBinom Q m (var 0)) * f.val (var 0) x
  ⟨v.pos, v.neg⟩

/-- Forward Gaussian-binomial transform: `∑_{k ≤ m} [m choose k]_Q · f(k, x)`. -/
def qBinomTransform (f : ZB) (Q m x : PTm n) : ZT n :=
  (qBinomTransformBody f).sum (succ m) (pairT Q (pairT m x))

/-- Inverse subspace-Möbius body: `(-1)^{m ∸ j} Q^{(m ∸ j)(m ∸ j - 1)/2} [m choose j]_Q · g(j, x)`. -/
def qMobiusTransformBody (g : ZB) : ZB :=
  let Q := fstT (var 1)
  let m := fstT (sndT (var 1))
  let x := sndT (sndT (var 1))
  let d := monus m (var 0)
  let v := sign d * ZT.ofNat (staircase Q d * qBinom Q m (var 0)) * g.val (var 0) x
  ⟨v.pos, v.neg⟩

/-- Inverse subspace-Möbius transform:
`∑_{j ≤ m} (-1)^{m ∸ j} Q^{(m ∸ j)(m ∸ j - 1)/2} [m choose j]_Q · g(j, x)`. -/
def qMobiusTransform (g : ZB) (Q m x : PTm n) : ZT n :=
  (qMobiusTransformBody g).sum (succ m) (pairT Q (pairT m x))

@[simp] theorem subst_qBinomTransform {k : ℕ} (σ : Fin n → PTm k) (f : ZB) (Q m x : PTm n) :
    (qBinomTransform f Q m x).subst σ =
      qBinomTransform f (Syn.subst σ Q) (Syn.subst σ m) (Syn.subst σ x) := by
  simp only [qBinomTransform, ZB.subst_sum, PTm.subst_succ, subst_pairT]

@[simp] theorem subst_qMobiusTransform {k : ℕ} (σ : Fin n → PTm k) (g : ZB) (Q m x : PTm n) :
    (qMobiusTransform g Q m x).subst σ =
      qMobiusTransform g (Syn.subst σ Q) (Syn.subst σ m) (Syn.subst σ x) := by
  simp only [qMobiusTransform, ZB.subst_sum, PTm.subst_succ, subst_pairT]

private theorem qBinomTransformBody_at (f : ZB) (Q m x k : PTm n) :
    ZT.toZ Γ ((qBinomTransformBody f).val k (pairT Q (pairT m x))) =
      ZT.toZ Γ (ZT.ofNat (qBinom Q m k)) * ZT.toZ Γ (f.val k x) := by
  let p := pairT Q (pairT m x)
  have hQ : Γ ⊢[PRAAx] fstT p ≐ Q := fst_pair _ _
  have hm : Γ ⊢[PRAAx] fstT (sndT p) ≐ m := (congrFst (snd_pair _ _)).eqTrans (fst_pair _ _)
  have hx : Γ ⊢[PRAAx] sndT (sndT p) ≐ x := (congrSnd (snd_pair _ _)).eqTrans (snd_pair _ _)
  have hval : (qBinomTransformBody f).val k p =
      ZT.ofNat (qBinom (fstT p) (fstT (sndT p)) k) * f.val k (sndT (sndT p)) := by
    show (ZT.ofNat (qBinom (fstT (var 1)) (fstT (sndT (var 1))) (var 0)) *
      f.val (var 0) (sndT (sndT (var 1)))).subst ![k, p] = _
    simp only [ZT.subst_mul, ZT.subst_ofNat, subst_qBinom, ZB.subst_val,
      subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hval, ZT.toZ_mul, zt_toZ_ofNat_congr (qBinom_congr_local hQ hm (.eqRefl k)),
    ZB.toZ_val_congr f (.eqRefl k) hx]

private theorem qMobiusTransformBody_at (g : ZB) (Q m x j : PTm n) :
    ZT.toZ Γ ((qMobiusTransformBody g).val j (pairT Q (pairT m x))) =
      let d := monus m j
      ZT.toZ Γ (sign d) * ZT.toZ Γ (ZT.ofNat (staircase Q d * qBinom Q m j)) * ZT.toZ Γ (g.val j x) := by
  let p := pairT Q (pairT m x)
  have hQ : Γ ⊢[PRAAx] fstT p ≐ Q := fst_pair _ _
  have hm : Γ ⊢[PRAAx] fstT (sndT p) ≐ m := (congrFst (snd_pair _ _)).eqTrans (fst_pair _ _)
  have hx : Γ ⊢[PRAAx] sndT (sndT p) ≐ x := (congrSnd (snd_pair _ _)).eqTrans (snd_pair _ _)
  have hd : Γ ⊢[PRAAx] monus (fstT (sndT p)) j ≐ monus m j := congrMonus hm (.eqRefl j)
  have hval : (qMobiusTransformBody g).val j p =
      sign (monus (fstT (sndT p)) j) *
        ZT.ofNat (staircase (fstT p) (monus (fstT (sndT p)) j) *
          qBinom (fstT p) (fstT (sndT p)) j) *
        g.val j (sndT (sndT p)) := by
    show (sign (monus (fstT (sndT (var 1))) (var 0)) *
      ZT.ofNat (staircase (fstT (var 1)) (monus (fstT (sndT (var 1))) (var 0)) *
        qBinom (fstT (var 1)) (fstT (sndT (var 1))) (var 0)) *
      g.val (var 0) (sndT (sndT (var 1)))).subst ![j, p] = _
    simp only [ZT.subst_mul, ZT.subst_ofNat, subst_sign, PTm.subst_mul, PTm.subst_monus,
      subst_staircase, subst_qBinom, ZB.subst_val, subst_fstT, subst_sndT,
      Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hval, ZT.toZ_mul, ZT.toZ_mul, zt_toZ_sign_congr hd,
    zt_toZ_ofNat_congr (congrMul (staircase_congr_local hQ hd) (qBinom_congr_local hQ hm (.eqRefl j))),
    ZB.toZ_val_congr g (.eqRefl j) hx]

private def forwardRelAll (f g : ZB) (Q m x : PTm n) : Fm PTm n :=
  Fm.all (lt (var 0) (Syn.shift (succ m)) ⟶
    ZT.eq (g.val (var 0) (Syn.shift x)) (qBinomTransform f (Syn.shift Q) (var 0) (Syn.shift x)))

private theorem subst_forwardRelAll {k : ℕ} (σ : Fin n → PTm k) (f g : ZB) (Q m x : PTm n) :
    (forwardRelAll f g Q m x).subst σ =
      forwardRelAll f g (Syn.subst σ Q) (Syn.subst σ m) (Syn.subst σ x) := by
  simp only [forwardRelAll, Fm.subst_all, Fm.subst_imp, ZT.subst_eq, subst_lt,
    PTm.subst_succ, ZB.subst_val, subst_qBinomTransform,
    Syn.subst_var, Syn.up_zero, Syn.subst_up_shift]

private theorem forwardRelAll_at {f g : ZB} {Q m x j : PTm n}
    (h : Γ ⊢[PRAAx] forwardRelAll f g Q m x) (hj : Γ ⊢[PRAAx] le j m) :
    Γ ⊢[PRAAx] ZT.eq (g.val j x) (qBinomTransform f Q j x) := by
  have h1 : Γ ⊢[PRAAx] lt j (succ m) ⟶ ZT.eq (g.val j x) (qBinomTransform f Q j x) := by
    simpa only [Fm.subst_imp, subst_lt, PTm.subst_succ, ZT.subst_eq, ZB.subst_val,
      subst_qBinomTransform, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using h.allE j
  exact h1.impE (Order.lt_succ_of_le hj)

/-- **Forward subspace-Möbius inversion**: if `g(j, x) = ∑_{k ≤ j} [j choose k]_Q f(k, x)`
for all `j ≤ m`, then `∑_{j ≤ m} (-1)^{m ∸ j} Q^{C(m ∸ j, 2)} [m choose j]_Q g(j, x) = f(m, x)`. -/
theorem subspace_mobius_inversion_forward (f g : ZB) {Q m x : PTm n}
    (hq : Γ ⊢[PRAAx] le two Q)
    (hg : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (succ m)) ⟶
      ZT.eq (g.val (var 0) (Syn.shift x)) (qBinomTransform f (Syn.shift Q) (var 0) (Syn.shift x)))) :
    Γ ⊢[PRAAx] ZT.eq (qMobiusTransform g Q m x) (f.val m x) := by
  change Γ ⊢[PRAAx] forwardRelAll f g Q m x at hg
  -- Double sum kernel over j = var 0, k = var 1, param = pairT Q (pairT m x) = var 2
  let K : ZB3 :=
    let Q' := fstT (var 2)
    let m' := fstT (sndT (var 2))
    let x' := sndT (sndT (var 2))
    let j := var 0
    let k := var 1
    let d := monus m' j
    let v := sign d * ZT.ofNat (staircase Q' d * (qBinom Q' m' j * qBinom Q' j k)) * f.val k x'
    ⟨v.pos, v.neg⟩
  let p := pairT Q (pairT m x)
  have hK_val : ∀ {r₁ : ℕ} (j k p' : PTm r₁),
      K.val j k p' =
        sign (monus (fstT (sndT p')) j) *
          ZT.ofNat (staircase (fstT p') (monus (fstT (sndT p')) j) *
            (qBinom (fstT p') (fstT (sndT p')) j * qBinom (fstT p') j k)) *
          f.val k (sndT (sndT p')) := by
    intro r₁ j k p'
    rw [ZB3.val]
    dsimp only [K]
    change (sign (monus (fstT (sndT (var 2))) (var 0)) *
      ZT.ofNat (staircase (fstT (var 2)) (monus (fstT (sndT (var 2))) (var 0)) *
        (qBinom (fstT (var 2)) (fstT (sndT (var 2))) (var 0) * qBinom (fstT (var 2)) (var 0) (var 1))) *
      f.val (var 1) (sndT (sndT (var 2)))).subst ![j, k, p'] = _
    simp only [ZT.subst_mul, ZT.subst_ofNat, subst_sign, PTm.subst_mul, PTm.subst_monus,
      subst_staircase, subst_qBinom, ZB.subst_val, subst_fstT, subst_sndT,
      Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
  have hrow_eq : ZT.toZ Γ (qMobiusTransform g Q m x) =
      ZT.toZ Γ (K.rows.sum (succ m) (pairT (succ m) p)) := by
    refine ZB.toZ_sum_congr (qMobiusTransformBody g) K.rows p (pairT (succ m) p) (succ m) ?_
    ipra_enter [hj] with [hg] using [ZT.subst_eq, ZB.subst_val, subst_pairT,
      PTm.subst_succ, subst_forwardRelAll]
    let S {r : ℕ} (v : PTm r) : PTm (r + 1) := Syn.shift v
    apply ZT.derive
    have hjle : _ ⊢[PRAAx] le (var 0) (S m) := Order.le_of_lt_succ hj
    have hp_eq : S p = pairT (S Q) (pairT (S m) (S x)) := by
      dsimp only [S, p]; rw [Syn.shift, subst_pairT, subst_pairT]; rfl
    change ZT.toZ _ ((qMobiusTransformBody g).val (var 0) (S p)) =
      ZT.toZ _ (K.rows.val (var 0) (pairT (succ (S m)) (S p)))
    rw [hp_eq, qMobiusTransformBody_at]
    dsimp only
    have hfg : ZT.toZ _ (g.val (var 0) (S x)) = ZT.toZ _ (qBinomTransform f (S Q) (var 0) (S x)) :=
      ZT.toZ_eq (forwardRelAll_at hg hjle)
    rw [hfg, ← hp_eq, ZT.toZ_eq (ZB3.rows_val K (var 0) (succ (S m)) (S p))]
    let Δj := lt (var 0) (succ (Syn.subst (fun i => var i.succ) m)) :: List.map Fm.shift Γ
    have hcoeff : ZT.toZ Δj (sign (monus (S m) (var 0))) *
        ZT.toZ Δj (ZT.ofNat (staircase (S Q) (monus (S m) (var 0)) * qBinom (S Q) (S m) (var 0))) *
        ZT.toZ Δj (qBinomTransform f (S Q) (var 0) (S x)) =
      ZT.toZ Δj (K.rowBody.sum (succ (var 0)) (pairT (var 0) (S p))) := by
      have hsc := ZB.toZ_sum_scale (Γ := Δj) K.rowBody (qBinomTransformBody f)
        (sign (monus (S m) (var 0)) *
          ZT.ofNat (staircase (S Q) (monus (S m) (var 0)) * qBinom (S Q) (S m) (var 0)))
        (succ (var 0)) (pairT (var 0) (S p)) (pairT (S Q) (pairT (var 0) (S x))) ?_
      · simpa only [qBinomTransform, ZT.toZ_mul] using hsc.symm
      · ipra_enter [_hk] using [ZT.subst_eq, ZT.subst_mul, ZB.subst_val, subst_pairT,
          subst_sign, ZT.subst_ofNat, subst_staircase, subst_qBinom, PTm.subst_mul, PTm.subst_monus]
        let S2 {r : ℕ} (v : PTm r) : PTm (r + 1) := Syn.shift v
        apply ZT.derive
        rw [ZT.toZ_eq (ZB3.rowBody_val K (var 1) (var 0) (Syn.subst (fun i => var i.succ) (S p))),
          ZT.toZ_mul, qBinomTransformBody_at]
        rw [hK_val, ZT.toZ_mul, ZT.toZ_mul]
        let Δjk := lt (var 0) (succ (var 1)) :: List.map Fm.shift Δj
        have hp2_eq : Syn.subst (fun i => var i.succ) (S p) =
            pairT (S2 (S Q)) (pairT (S2 (S m)) (S2 (S x))) := by
          dsimp only [S2, S, p, Syn.shift]; simp only [subst_pairT]
        rw [hp2_eq]
        have hQ2 : Δjk ⊢[PRAAx] fstT (pairT (S2 (S Q)) (pairT (S2 (S m)) (S2 (S x)))) ≐ S2 (S Q) :=
          fst_pair _ _
        have hm2 : Δjk ⊢[PRAAx] fstT (sndT (pairT (S2 (S Q)) (pairT (S2 (S m)) (S2 (S x))))) ≐ S2 (S m) :=
          (congrFst (snd_pair _ _)).eqTrans (fst_pair _ _)
        have hx2 : Δjk ⊢[PRAAx] sndT (sndT (pairT (S2 (S Q)) (pairT (S2 (S m)) (S2 (S x))))) ≐ S2 (S x) :=
          (congrSnd (snd_pair _ _)).eqTrans (snd_pair _ _)
        have hd2 := congrMonus hm2 (.eqRefl (var 1))
        rw [zt_toZ_sign_congr hd2,
          zt_toZ_ofNat_congr (congrMul (staircase_congr_local hQ2 hd2)
            (congrMul (qBinom_congr_local hQ2 hm2 (.eqRefl _)) (qBinom_congr_local hQ2 (.eqRefl _) (.eqRefl _)))),
          zt_toZ_ofNat_mul, ZB.toZ_val_congr f (.eqRefl _) hx2]
        rw [ZT.toZ_mul, zt_toZ_ofNat_mul, zt_toZ_ofNat_mul]
        dsimp only [Δjk, S2, Syn.shift]
        ring
    rw [hcoeff]
    have hrem : _ ⊢[PRAAx] succ (S m) ≐ succ (var 0) + monus (succ (S m)) (succ (var 0)) :=
      eq_add_of_le (Order.succ_le_succ hjle)
    rw [ZB.toZ_sum_bound_congr K.rowBody hrem _, ZB.toZ_sum_split]
    have htail0 : ZT.toZ Δj ((ZB.offZB K.rowBody).sum (monus (succ (S m)) (succ (var 0)))
        (pairT (succ (var 0)) (pairT (var 0) (S p)))) = 0 := by
      refine ZB.toZ_sum_zero_of_all _ _ _ ?_
      ipra_enter [_ht] using [ZT.subst_eq, ZB.subst_val, ZT.subst_ofNat, PTm.subst_zero]
      apply ZT.derive
      rw [ZT.toZ_eq (ZB.offZB_val _ _ _ _), ZT.toZ_eq (ZB3.rowBody_val K _ _ _)]
      have hgt : lt (var 0) (monus (succ (Syn.subst (fun i => var i.succ) (S m))) (succ (var 1))) :: List.map Fm.shift Δj ⊢[PRAAx]
          lt (var 1) (succ (var 1) + var 0) :=
        le_add_right (succ (var 1)) (var 0)
      rw [hK_val, ZT.toZ_mul, ZT.toZ_mul, zt_toZ_ofNat_zero]
      have hq0 := qBinom_gt_zero (fstT (Syn.subst (fun i => var i.succ) (S p))) hgt
      rw [zt_toZ_ofNat_congr (congrMul (.eqRefl _) (congrMul (.eqRefl _) hq0)),
        zt_toZ_ofNat_congr (congrMul (.eqRefl _) (mul_zero _)),
        zt_toZ_ofNat_congr (mul_zero _), zt_toZ_ofNat_zero]
      ring
    rw [htail0, _root_.add_zero]
  have hcol_eq : ZT.toZ Γ (K.cols.sum (succ m) (pairT (succ m) p)) = ZT.toZ Γ (f.val m x) := by
    refine (ZB.toZ_sum_point K.cols (le_refl (succ m)) ?_).trans ?_
    · -- Every k < m has zero column sum by right orthogonality
      ipra_enter [hk, hne] with [hq] using [ZT.subst_eq, ZB.subst_val, subst_pairT,
        PTm.subst_succ, ZT.subst_ofNat, PTm.subst_zero]
      let S {r : ℕ} (v : PTm r) : PTm (r + 1) := Syn.shift v
      apply ZT.derive
      let Δk : List (Fm PTm (n + 1)) :=
        neg (var 0 ≐ Syn.subst (fun i => var i.succ) m) ::
          lt (var 0) (succ (Syn.subst (fun i => var i.succ) m)) :: List.map Fm.shift Γ
      have hklt : Δk ⊢[PRAAx] lt (var 0) (S m) := Order.lt_of_le_of_ne (Order.le_of_lt_succ hk) hne
      change ZT.toZ Δk (K.cols.val (var 0) (pairT (succ (S m)) (S p))) = ZT.toZ Δk (ZT.ofNat zero)
      rw [ZT.toZ_eq (ZB3.cols_val K (var 0) (succ (S m)) (S p)), zt_toZ_ofNat_zero]
      have hsplit := ZB.toZ_sum_split (Γ := Δk) K.colBody (var 0) (succ (monus (S m) (var 0))) (pairT (var 0) (S p))
      have hadd := (congrSucc (eq_add_of_le (le_of_lt hklt))).eqTrans (add_succ _ _).eqSymm
      rw [ZB.toZ_sum_bound_congr K.colBody hadd _, hsplit]
      have hpre0 : ZT.toZ Δk (K.colBody.sum (var 0) (pairT (var 0) (S p))) = 0 := by
        refine ZB.toZ_sum_zero_of_all _ _ _ ?_
        ipra_enter [hj] using [ZT.subst_eq, ZB.subst_val, ZT.subst_ofNat, PTm.subst_zero]
        apply ZT.derive
        rw [ZT.toZ_eq (ZB3.colBody_val K _ _ _)]
        have hq0 := qBinom_gt_zero (fstT (Syn.subst (fun i => var i.succ) (S p))) hj
        rw [hK_val, ZT.toZ_mul, ZT.toZ_mul, zt_toZ_ofNat_zero]
        rw [zt_toZ_ofNat_congr (congrMul (.eqRefl _) (congrMul (.eqRefl _) hq0)),
          zt_toZ_ofNat_congr (congrMul (.eqRefl _) (mul_zero _)),
          zt_toZ_ofNat_congr (mul_zero _), zt_toZ_ofNat_zero]
        ring
      have htail : ZT.toZ Δk ((ZB.offZB K.colBody).sum (succ (monus (S m) (var 0)))
          (pairT (var 0) (pairT (var 0) (S p)))) =
          ZT.toZ Δk (f.val (var 0) (S x)) *
            ZT.toZ Δk (mobiusOrthRightBody.sum (succ (monus (S m) (var 0))) (pairT (S Q) (pairT (S m) (var 0)))) := by
        refine ZB.toZ_sum_scale (ZB.offZB K.colBody) mobiusOrthRightBody (f.val (var 0) (S x))
          (succ (monus (S m) (var 0))) (pairT (var 0) (pairT (var 0) (S p)))
          (pairT (S Q) (pairT (S m) (var 0))) ?_
        ipra_enter [ht] with [hklt] using [ZT.subst_eq, ZT.subst_mul, ZB.subst_val, subst_pairT, PTm.subst_monus]
        let Δt : List (Fm PTm (n + 1 + 1)) :=
          lt (var 0) (succ (monus (Syn.subst (fun i => var i.succ) (S m)) (var 1))) :: List.map Fm.shift Δk
        apply ZT.derive
        rw [ZT.toZ_eq (ZB.offZB_val _ _ _ _), ZT.toZ_eq (ZB3.colBody_val K _ _ _), ZT.toZ_mul,
          mobiusOrthRightBody_at]
        rw [hK_val, ZT.toZ_mul, ZT.toZ_mul]
        have hp_eq2 : Syn.subst (fun i => var i.succ) (S p) =
            pairT (Syn.shift (S Q)) (pairT (Syn.shift (S m)) (Syn.shift (S x))) := by
          simp only [p, S, Syn.shift, subst_pairT]
        rw [hp_eq2]
        have hQ2 : Δt ⊢[PRAAx] fstT (pairT (Syn.shift (S Q)) (pairT (Syn.shift (S m)) (Syn.shift (S x)))) ≐ Syn.shift (S Q) :=
          fst_pair (Γ := Δt) (Syn.shift (S Q)) (pairT (Syn.shift (S m)) (Syn.shift (S x)))
        have hm2 : Δt ⊢[PRAAx] fstT (sndT (pairT (Syn.shift (S Q)) (pairT (Syn.shift (S m)) (Syn.shift (S x))))) ≐ Syn.shift (S m) :=
          (congrFst (snd_pair (Γ := Δt) (Syn.shift (S Q)) (pairT (Syn.shift (S m)) (Syn.shift (S x))))).eqTrans (fst_pair _ _)
        have hx2 : Δt ⊢[PRAAx] sndT (sndT (pairT (Syn.shift (S Q)) (pairT (Syn.shift (S m)) (Syn.shift (S x))))) ≐ Syn.shift (S x) :=
          (congrSnd (snd_pair (Γ := Δt) (Syn.shift (S Q)) (pairT (Syn.shift (S m)) (Syn.shift (S x))))).eqTrans (snd_pair _ _)
        have htle := Order.le_of_lt_succ ht
        have hsub_eq := Common.monus_of_eq
          ((eq_add_of_le (le_of_lt hklt)).eqTrans
            ((congrAdd (.eqRefl _) (eq_add_of_le htle)).eqTrans (add_assoc _ _ _).eqSymm))
        have hd2 := (congrMonus hm2 (.eqRefl _)).eqTrans hsub_eq
        rw [zt_toZ_sign_congr hd2,
          zt_toZ_ofNat_congr (congrMul (staircase_congr_local hQ2 hd2)
            (congrMul (qBinom_congr_local hQ2 hm2 (.eqRefl _)) (qBinom_congr_local hQ2 (.eqRefl _) (.eqRefl _)))),
          ZB.toZ_val_congr f (.eqRefl _) hx2]
        dsimp only [Δt, Syn.shift]
        ring
      have horth := (subspace_mobius_orthogonality_right hq (le_of_lt hklt)).andE₂.impE hklt
      rw [hpre0, _root_.zero_add, htail]
      dsimp only [Δk, S, Syn.shift] at horth ⊢
      rw [ZT.toZ_eq horth, zt_toZ_ofNat_zero]
      ring
    · -- k = m picks out the single term j = m
      rw [ZT.toZ_eq (ZB3.cols_val K m (succ m) p)]
      refine (ZB.toZ_sum_point K.colBody (le_refl (succ m)) ?_).trans ?_
      · ipra_enter [hj, hne] using [ZT.subst_eq, ZB.subst_val, subst_pairT, ZT.subst_ofNat, PTm.subst_zero]
        apply ZT.derive
        have hjlt : _ ⊢[PRAAx] lt (var 0) (Syn.shift m) := Order.lt_of_le_of_ne (Order.le_of_lt_succ hj) hne
        dsimp only [Syn.shift] at hjlt
        rw [ZT.toZ_eq (ZB3.colBody_val K _ _ _), zt_toZ_ofNat_zero]
        rw [hK_val, ZT.toZ_mul, ZT.toZ_mul]
        have hq0 := qBinom_gt_zero (fstT (Syn.subst (fun i => var i.succ) p)) hjlt
        rw [zt_toZ_ofNat_congr (congrMul (.eqRefl _) (congrMul (.eqRefl _) hq0)),
          zt_toZ_ofNat_congr (congrMul (.eqRefl _) (mul_zero _)),
          zt_toZ_ofNat_congr (mul_zero _), zt_toZ_ofNat_zero]
        ring
      · rw [ZT.toZ_eq (ZB3.colBody_val K m m p)]
        rw [hK_val, ZT.toZ_mul, ZT.toZ_mul]
        have hQ2 := fst_pair (Γ := Γ) Q (pairT m x)
        have hm2 := (congrFst (snd_pair (Γ := Γ) Q (pairT m x))).eqTrans (fst_pair _ _)
        have hx2 := (congrSnd (snd_pair (Γ := Γ) Q (pairT m x))).eqTrans (snd_pair _ _)
        have hd0 := (congrMonus hm2 (.eqRefl m)).eqTrans (monus_self m)
        rw [zt_toZ_sign_congr hd0, sign_zero,
          zt_toZ_ofNat_congr (congrMul (staircase_congr_local hQ2 hd0)
            (congrMul (qBinom_congr_local hQ2 hm2 (.eqRefl m)) (qBinom_congr_local hQ2 (.eqRefl m) (.eqRefl m)))),
          zt_toZ_ofNat_congr (congrMul (staircase_zero_local _)
            (congrMul (qBinom_self hq m) (qBinom_self hq m))),
          zt_toZ_ofNat_congr (congrMul (.eqRefl _) (Common.mul_one_right one)),
          zt_toZ_ofNat_congr (Common.mul_one_right one),
          zt_toZ_ofNat_one, ZB.toZ_val_congr f (.eqRefl m) hx2]
        ring
  apply ZT.derive
  rw [hrow_eq, ZB3.toZ_fubini K (succ m) (succ m) p, hcol_eq]

private def backwardRelAll (f g : ZB) (Q m x : PTm n) : Fm PTm n :=
  Fm.all (lt (var 0) (Syn.shift (succ m)) ⟶
    ZT.eq (f.val (var 0) (Syn.shift x)) (qMobiusTransform g (Syn.shift Q) (var 0) (Syn.shift x)))

private theorem subst_backwardRelAll {k : ℕ} (σ : Fin n → PTm k) (f g : ZB) (Q m x : PTm n) :
    (backwardRelAll f g Q m x).subst σ =
      backwardRelAll f g (Syn.subst σ Q) (Syn.subst σ m) (Syn.subst σ x) := by
  simp only [backwardRelAll, Fm.subst_all, Fm.subst_imp, ZT.subst_eq, subst_lt,
    PTm.subst_succ, ZB.subst_val, subst_qMobiusTransform,
    Syn.subst_var, Syn.up_zero, Syn.subst_up_shift]

private theorem backwardRelAll_at {f g : ZB} {Q m x k : PTm n}
    (h : Γ ⊢[PRAAx] backwardRelAll f g Q m x) (hk : Γ ⊢[PRAAx] le k m) :
    Γ ⊢[PRAAx] ZT.eq (f.val k x) (qMobiusTransform g Q k x) := by
  have h1 : Γ ⊢[PRAAx] lt k (succ m) ⟶ ZT.eq (f.val k x) (qMobiusTransform g Q k x) := by
    simpa only [Fm.subst_imp, subst_lt, PTm.subst_succ, ZT.subst_eq, ZB.subst_val,
      subst_qMobiusTransform, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using h.allE k
  exact h1.impE (Order.lt_succ_of_le hk)

/-- **Backward subspace-Möbius inversion**: if
`f(k, x) = ∑_{j ≤ k} (-1)^{k ∸ j} Q^{C(k ∸ j, 2)} [k choose j]_Q g(j, x)` for all `k ≤ m`,
then `∑_{k ≤ m} [m choose k]_Q f(k, x) = g(m, x)`. -/
theorem subspace_mobius_inversion_backward (f g : ZB) {Q m x : PTm n}
    (hq : Γ ⊢[PRAAx] le two Q)
    (hf : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (succ m)) ⟶
      ZT.eq (f.val (var 0) (Syn.shift x)) (qMobiusTransform g (Syn.shift Q) (var 0) (Syn.shift x)))) :
    Γ ⊢[PRAAx] ZT.eq (qBinomTransform f Q m x) (g.val m x) := by
  change Γ ⊢[PRAAx] backwardRelAll f g Q m x at hf
  -- Double sum kernel over k = var 0, j = var 1, param = pairT Q (pairT m x) = var 2
  let K : ZB3 :=
    let Q' := fstT (var 2)
    let m' := fstT (sndT (var 2))
    let x' := sndT (sndT (var 2))
    let k := var 0
    let j := var 1
    let d := monus k j
    let v := sign d * ZT.ofNat (staircase Q' d * (qBinom Q' m' k * qBinom Q' k j)) * g.val j x'
    ⟨v.pos, v.neg⟩
  let p := pairT Q (pairT m x)
  have hK_val : ∀ {r₁ : ℕ} (k j p' : PTm r₁),
      K.val k j p' =
        sign (monus k j) *
          ZT.ofNat (staircase (fstT p') (monus k j) *
            (qBinom (fstT p') (fstT (sndT p')) k * qBinom (fstT p') k j)) *
          g.val j (sndT (sndT p')) := by
    intro r₁ k j p'
    rw [ZB3.val]
    dsimp only [K]
    change (sign (monus (var 0) (var 1)) *
      ZT.ofNat (staircase (fstT (var 2)) (monus (var 0) (var 1)) *
        (qBinom (fstT (var 2)) (fstT (sndT (var 2))) (var 0) * qBinom (fstT (var 2)) (var 0) (var 1))) *
      g.val (var 1) (sndT (sndT (var 2)))).subst ![k, j, p'] = _
    simp only [ZT.subst_mul, ZT.subst_ofNat, subst_sign, PTm.subst_mul, PTm.subst_monus,
      subst_staircase, subst_qBinom, ZB.subst_val, subst_fstT, subst_sndT,
      Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
  have hrow_eq : ZT.toZ Γ (qBinomTransform f Q m x) =
      ZT.toZ Γ (K.rows.sum (succ m) (pairT (succ m) p)) := by
    refine ZB.toZ_sum_congr (qBinomTransformBody f) K.rows p (pairT (succ m) p) (succ m) ?_
    ipra_enter [hk] with [hf] using [ZT.subst_eq, ZB.subst_val, subst_pairT,
      PTm.subst_succ, subst_backwardRelAll]
    let S {r : ℕ} (v : PTm r) : PTm (r + 1) := Syn.shift v
    apply ZT.derive
    have hkle : _ ⊢[PRAAx] le (var 0) (S m) := Order.le_of_lt_succ hk
    have hp_eq : S p = pairT (S Q) (pairT (S m) (S x)) := by
      dsimp only [S, p]; rw [Syn.shift, subst_pairT, subst_pairT]; rfl
    change ZT.toZ _ ((qBinomTransformBody f).val (var 0) (S p)) =
      ZT.toZ _ (K.rows.val (var 0) (pairT (succ (S m)) (S p)))
    rw [hp_eq, qBinomTransformBody_at]
    have hgf : ZT.toZ _ (f.val (var 0) (S x)) = ZT.toZ _ (qMobiusTransform g (S Q) (var 0) (S x)) :=
      ZT.toZ_eq (backwardRelAll_at hf hkle)
    rw [hgf, ← hp_eq, ZT.toZ_eq (ZB3.rows_val K (var 0) (succ (S m)) (S p))]
    let Δk := lt (var 0) (succ (Syn.subst (fun i => var i.succ) m)) :: List.map Fm.shift Γ
    have hcoeff : ZT.toZ Δk (ZT.ofNat (qBinom (S Q) (S m) (var 0))) *
        ZT.toZ Δk (qMobiusTransform g (S Q) (var 0) (S x)) =
      ZT.toZ Δk (K.rowBody.sum (succ (var 0)) (pairT (var 0) (S p))) := by
      have hsc := ZB.toZ_sum_scale (Γ := Δk) K.rowBody (qMobiusTransformBody g)
        (ZT.ofNat (qBinom (S Q) (S m) (var 0)))
        (succ (var 0)) (pairT (var 0) (S p)) (pairT (S Q) (pairT (var 0) (S x))) ?_
      · simpa only [qMobiusTransform] using hsc.symm
      · ipra_enter [_hj] using [ZT.subst_eq, ZT.subst_mul, ZB.subst_val, subst_pairT,
          subst_sign, ZT.subst_ofNat, subst_staircase, subst_qBinom, PTm.subst_mul, PTm.subst_monus]
        let S2 {r : ℕ} (v : PTm r) : PTm (r + 1) := Syn.shift v
        apply ZT.derive
        rw [ZT.toZ_eq (ZB3.rowBody_val K (var 1) (var 0) (Syn.subst (fun i => var i.succ) (S p))),
          ZT.toZ_mul, qMobiusTransformBody_at]
        rw [hK_val, ZT.toZ_mul, ZT.toZ_mul]
        let Δkj := lt (var 0) (succ (var 1)) :: List.map Fm.shift Δk
        have hp2_eq : Syn.subst (fun i => var i.succ) (S p) =
            pairT (S2 (S Q)) (pairT (S2 (S m)) (S2 (S x))) := by
          dsimp only [S2, S, p, Syn.shift]; simp only [subst_pairT]
        rw [hp2_eq]
        have hQ2 : Δkj ⊢[PRAAx] fstT (pairT (S2 (S Q)) (pairT (S2 (S m)) (S2 (S x)))) ≐ S2 (S Q) :=
          fst_pair _ _
        have hm2 : Δkj ⊢[PRAAx] fstT (sndT (pairT (S2 (S Q)) (pairT (S2 (S m)) (S2 (S x))))) ≐ S2 (S m) :=
          (congrFst (snd_pair _ _)).eqTrans (fst_pair _ _)
        have hx2 : Δkj ⊢[PRAAx] sndT (sndT (pairT (S2 (S Q)) (pairT (S2 (S m)) (S2 (S x))))) ≐ S2 (S x) :=
          (congrSnd (snd_pair _ _)).eqTrans (snd_pair _ _)
        rw [zt_toZ_ofNat_congr (congrMul (staircase_congr_local hQ2 (.eqRefl _))
            (congrMul (qBinom_congr_local hQ2 hm2 (.eqRefl _)) (qBinom_congr_local hQ2 (.eqRefl _) (.eqRefl _))))]
        dsimp only
        rw [zt_toZ_ofNat_mul, zt_toZ_ofNat_mul, zt_toZ_ofNat_mul,
          ZB.toZ_val_congr g (.eqRefl _) hx2]
        dsimp only [Δkj, S2, Syn.shift]
        ring
    rw [hcoeff]
    have hrem : _ ⊢[PRAAx] succ (S m) ≐ succ (var 0) + monus (succ (S m)) (succ (var 0)) :=
      eq_add_of_le (Order.succ_le_succ hkle)
    rw [ZB.toZ_sum_bound_congr K.rowBody hrem _, ZB.toZ_sum_split]
    have htail0 : ZT.toZ Δk ((ZB.offZB K.rowBody).sum (monus (succ (S m)) (succ (var 0)))
        (pairT (succ (var 0)) (pairT (var 0) (S p)))) = 0 := by
      refine ZB.toZ_sum_zero_of_all _ _ _ ?_
      ipra_enter [_ht] using [ZT.subst_eq, ZB.subst_val, ZT.subst_ofNat, PTm.subst_zero]
      apply ZT.derive
      rw [ZT.toZ_eq (ZB.offZB_val _ _ _ _), ZT.toZ_eq (ZB3.rowBody_val K _ _ _)]
      have hgt : lt (var 0) (monus (succ (Syn.subst (fun i => var i.succ) (S m))) (succ (var 1))) :: List.map Fm.shift Δk ⊢[PRAAx]
          lt (var 1) (succ (var 1) + var 0) :=
        le_add_right (succ (var 1)) (var 0)
      rw [hK_val, ZT.toZ_mul, ZT.toZ_mul, zt_toZ_ofNat_zero]
      have hq0 := qBinom_gt_zero (fstT (Syn.subst (fun i => var i.succ) (S p))) hgt
      rw [zt_toZ_ofNat_congr (congrMul (.eqRefl _) (congrMul (.eqRefl _) hq0)),
        zt_toZ_ofNat_congr (congrMul (.eqRefl _) (mul_zero _)),
        zt_toZ_ofNat_congr (mul_zero _), zt_toZ_ofNat_zero]
      ring
    rw [htail0, _root_.add_zero]
  have hcol_eq : ZT.toZ Γ (K.cols.sum (succ m) (pairT (succ m) p)) = ZT.toZ Γ (g.val m x) := by
    refine (ZB.toZ_sum_point K.cols (le_refl (succ m)) ?_).trans ?_
    · -- Every j < m has zero column sum by left orthogonality
      ipra_enter [hj, hne] with [hq] using [ZT.subst_eq, ZB.subst_val, subst_pairT,
        PTm.subst_succ, ZT.subst_ofNat, PTm.subst_zero]
      let S {r : ℕ} (v : PTm r) : PTm (r + 1) := Syn.shift v
      apply ZT.derive
      let Δj : List (Fm PTm (n + 1)) :=
        neg (var 0 ≐ Syn.subst (fun i => var i.succ) m) ::
          lt (var 0) (succ (Syn.subst (fun i => var i.succ) m)) :: List.map Fm.shift Γ
      have hjlt : Δj ⊢[PRAAx] lt (var 0) (S m) := Order.lt_of_le_of_ne (Order.le_of_lt_succ hj) hne
      change ZT.toZ Δj (K.cols.val (var 0) (pairT (succ (S m)) (S p))) = ZT.toZ Δj (ZT.ofNat zero)
      rw [ZT.toZ_eq (ZB3.cols_val K (var 0) (succ (S m)) (S p)), zt_toZ_ofNat_zero]
      have hsplit := ZB.toZ_sum_split (Γ := Δj) K.colBody (var 0) (succ (monus (S m) (var 0))) (pairT (var 0) (S p))
      have hadd := (congrSucc (eq_add_of_le (le_of_lt hjlt))).eqTrans (add_succ _ _).eqSymm
      rw [ZB.toZ_sum_bound_congr K.colBody hadd _, hsplit]
      have hpre0 : ZT.toZ Δj (K.colBody.sum (var 0) (pairT (var 0) (S p))) = 0 := by
        refine ZB.toZ_sum_zero_of_all _ _ _ ?_
        ipra_enter [hk] using [ZT.subst_eq, ZB.subst_val, ZT.subst_ofNat, PTm.subst_zero]
        apply ZT.derive
        rw [ZT.toZ_eq (ZB3.colBody_val K _ _ _)]
        have hq0 := qBinom_gt_zero (fstT (Syn.subst (fun i => var i.succ) (S p))) hk
        rw [hK_val, ZT.toZ_mul, ZT.toZ_mul, zt_toZ_ofNat_zero]
        rw [zt_toZ_ofNat_congr (congrMul (.eqRefl _) (congrMul (.eqRefl _) hq0)),
          zt_toZ_ofNat_congr (congrMul (.eqRefl _) (mul_zero _)),
          zt_toZ_ofNat_congr (mul_zero _), zt_toZ_ofNat_zero]
        ring
      have htail : ZT.toZ Δj ((ZB.offZB K.colBody).sum (succ (monus (S m) (var 0)))
          (pairT (var 0) (pairT (var 0) (S p)))) =
          ZT.toZ Δj (g.val (var 0) (S x)) *
            ZT.toZ Δj (mobiusOrthLeftBody.sum (succ (monus (S m) (var 0))) (pairT (S Q) (pairT (S m) (var 0)))) := by
        refine ZB.toZ_sum_scale (ZB.offZB K.colBody) mobiusOrthLeftBody (g.val (var 0) (S x))
          (succ (monus (S m) (var 0))) (pairT (var 0) (pairT (var 0) (S p)))
          (pairT (S Q) (pairT (S m) (var 0))) ?_
        ipra_enter [_ht] using [ZT.subst_eq, ZT.subst_mul, ZB.subst_val, subst_pairT, PTm.subst_monus]
        let Δt : List (Fm PTm (n + 1 + 1)) :=
          lt (var 0) (succ (monus (Syn.subst (fun i => var i.succ) (S m)) (var 1))) :: List.map Fm.shift Δj
        apply ZT.derive
        rw [ZT.toZ_eq (ZB.offZB_val _ _ _ _), ZT.toZ_eq (ZB3.colBody_val K _ _ _), ZT.toZ_mul,
          mobiusOrthLeftBody_at]
        rw [hK_val, ZT.toZ_mul, ZT.toZ_mul]
        have hp_eq2 : Syn.subst (fun i => var i.succ) (S p) =
            pairT (Syn.shift (S Q)) (pairT (Syn.shift (S m)) (Syn.shift (S x))) := by
          simp only [p, S, Syn.shift, subst_pairT]
        rw [hp_eq2]
        have hQ2 : Δt ⊢[PRAAx] fstT (pairT (Syn.shift (S Q)) (pairT (Syn.shift (S m)) (Syn.shift (S x)))) ≐ Syn.shift (S Q) :=
          fst_pair (Γ := Δt) (Syn.shift (S Q)) (pairT (Syn.shift (S m)) (Syn.shift (S x)))
        have hm2 : Δt ⊢[PRAAx] fstT (sndT (pairT (Syn.shift (S Q)) (pairT (Syn.shift (S m)) (Syn.shift (S x))))) ≐ Syn.shift (S m) :=
          (congrFst (snd_pair (Γ := Δt) (Syn.shift (S Q)) (pairT (Syn.shift (S m)) (Syn.shift (S x))))).eqTrans (fst_pair _ _)
        have hx2 : Δt ⊢[PRAAx] sndT (sndT (pairT (Syn.shift (S Q)) (pairT (Syn.shift (S m)) (Syn.shift (S x))))) ≐ Syn.shift (S x) :=
          (congrSnd (snd_pair (Γ := Δt) (Syn.shift (S Q)) (pairT (Syn.shift (S m)) (Syn.shift (S x))))).eqTrans (snd_pair _ _)
        have hd2 := add_monus' (Γ := Δt) (var 0) (var 1)
        rw [zt_toZ_sign_congr hd2,
          zt_toZ_ofNat_congr (congrMul (staircase_congr_local hQ2 hd2)
            (congrMul (qBinom_congr_local hQ2 hm2 (.eqRefl _)) (qBinom_congr_local hQ2 (.eqRefl _) (.eqRefl _)))),
          ZB.toZ_val_congr g (.eqRefl _) hx2]
        dsimp only [Δt, Syn.shift]
        ring
      have horth := (subspace_mobius_orthogonality_left hq (le_of_lt hjlt)).andE₂.impE hjlt
      rw [hpre0, _root_.zero_add, htail]
      dsimp only [Δj, S, Syn.shift] at horth ⊢
      rw [ZT.toZ_eq horth, zt_toZ_ofNat_zero]
      ring
    · -- j = m picks out the single term k = m
      rw [ZT.toZ_eq (ZB3.cols_val K m (succ m) p)]
      refine (ZB.toZ_sum_point K.colBody (le_refl (succ m)) ?_).trans ?_
      · ipra_enter [hk, hne] using [ZT.subst_eq, ZB.subst_val, subst_pairT, ZT.subst_ofNat, PTm.subst_zero]
        apply ZT.derive
        have hklt : _ ⊢[PRAAx] lt (var 0) (Syn.shift m) := Order.lt_of_le_of_ne (Order.le_of_lt_succ hk) hne
        dsimp only [Syn.shift] at hklt
        rw [ZT.toZ_eq (ZB3.colBody_val K _ _ _), zt_toZ_ofNat_zero]
        rw [hK_val, ZT.toZ_mul, ZT.toZ_mul]
        have hq0 := qBinom_gt_zero (fstT (Syn.subst (fun i => var i.succ) p)) hklt
        rw [zt_toZ_ofNat_congr (congrMul (.eqRefl _) (congrMul (.eqRefl _) hq0)),
          zt_toZ_ofNat_congr (congrMul (.eqRefl _) (mul_zero _)),
          zt_toZ_ofNat_congr (mul_zero _), zt_toZ_ofNat_zero]
        ring
      · rw [ZT.toZ_eq (ZB3.colBody_val K m m p)]
        rw [hK_val, ZT.toZ_mul, ZT.toZ_mul]
        have hQ2 := fst_pair (Γ := Γ) Q (pairT m x)
        have hm2 := (congrFst (snd_pair (Γ := Γ) Q (pairT m x))).eqTrans (fst_pair _ _)
        have hx2 := (congrSnd (snd_pair (Γ := Γ) Q (pairT m x))).eqTrans (snd_pair _ _)
        have hd0 : Γ ⊢[PRAAx] monus m m ≐ zero := monus_self m
        rw [zt_toZ_sign_congr hd0, sign_zero,
          zt_toZ_ofNat_congr (congrMul (staircase_congr_local hQ2 hd0)
            (congrMul (qBinom_congr_local hQ2 hm2 (.eqRefl m)) (qBinom_congr_local hQ2 (.eqRefl m) (.eqRefl m)))),
          zt_toZ_ofNat_congr (congrMul (staircase_zero_local _)
            (congrMul (qBinom_self hq m) (qBinom_self hq m))),
          zt_toZ_ofNat_congr (congrMul (.eqRefl _) (Common.mul_one_right one)),
          zt_toZ_ofNat_congr (Common.mul_one_right one),
          zt_toZ_ofNat_one, ZB.toZ_val_congr g (.eqRefl m) hx2]
        ring
  apply ZT.derive
  rw [hrow_eq, ZB3.toZ_fubini K (succ m) (succ m) p, hcol_eq]

/-- Summand for the `q`-Vandermonde identity:
`Q^{(a ∸ j)(k ∸ j)} · [a choose j]_Q · [b choose k ∸ j]_Q`. -/
def qVandBody : PTm 2 :=
  let Q := fstT (fstT (var 1))
  let a := sndT (fstT (var 1))
  let b := fstT (sndT (var 1))
  let k := sndT (sndT (var 1))
  let j := var 0
  pw Q (monus a j * monus k j) * qBinom Q a j * qBinom Q b (monus k j)

/-- Sum `∑_{j ≤ k} Q^{(a ∸ j)(k ∸ j)} [a choose j]_Q [b choose k ∸ j]_Q`. -/
def qVandSum (Q a b k : PTm n) : PTm n :=
  ap2 (sumF qVandBody) (succ k) (pairT (pairT Q a) (pairT b k))

@[simp] theorem subst_qVandSum {r : ℕ} (σ : Fin n → PTm r) (Q a b k : PTm n) :
    Syn.subst σ (qVandSum Q a b k) =
      qVandSum (Syn.subst σ Q) (Syn.subst σ a) (Syn.subst σ b) (Syn.subst σ k) := by
  simp only [qVandSum, subst_ap2, PTm.subst_succ, subst_pairT]

private theorem qVandBody_at (Q a b k j : PTm n) :
    Γ ⊢[PRAAx] inst2 qVandBody j (pairT (pairT Q a) (pairT b k)) ≐
      pw Q (monus a j * monus k j) * qBinom Q a j * qBinom Q b (monus k j) := by
  let p := pairT (pairT Q a) (pairT b k)
  have hQ : Γ ⊢[PRAAx] fstT (fstT p) ≐ Q := (congrFst (fst_pair _ _)).eqTrans (fst_pair _ _)
  have ha : Γ ⊢[PRAAx] sndT (fstT p) ≐ a := (congrSnd (fst_pair _ _)).eqTrans (snd_pair _ _)
  have hb : Γ ⊢[PRAAx] fstT (sndT p) ≐ b := (congrFst (snd_pair _ _)).eqTrans (fst_pair _ _)
  have hk : Γ ⊢[PRAAx] sndT (sndT p) ≐ k := (congrSnd (snd_pair _ _)).eqTrans (snd_pair _ _)
  change Γ ⊢[PRAAx] Syn.subst ![j, p] qVandBody ≐ _
  simp only [qVandBody, PTm.subst_mul, PTm.subst_monus, subst_pw_local, subst_qBinom,
    subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact congrMul (congrMul (congrAp2 powF (congrMul (congrMonus ha (.eqRefl j)) (congrMonus hk (.eqRefl j))) hQ)
      (qBinom_congr_local hQ ha (.eqRefl j)))
    (qBinom_congr_local hQ hb (congrMonus hk (.eqRefl j)))

private def qVandBounded (Q a b R : PTm n) : Fm PTm n :=
  Fm.all (lt (var 0) (Syn.shift (succ R)) ⟶
    qBinom (Syn.shift Q) (Syn.shift a + Syn.shift b) (var 0) ≐
      qVandSum (Syn.shift Q) (Syn.shift a) (Syn.shift b) (var 0))

private theorem subst_qVandBounded {r : ℕ} (σ : Fin n → PTm r) (Q a b R : PTm n) :
    (qVandBounded Q a b R).subst σ =
      qVandBounded (Syn.subst σ Q) (Syn.subst σ a) (Syn.subst σ b) (Syn.subst σ R) := by
  simp only [qVandBounded, Fm.subst_all, Fm.subst_imp, Fm.subst_eq, subst_lt, PTm.subst_succ,
    subst_qBinom, PTm.subst_add, subst_qVandSum, Syn.subst_var, Syn.up_zero, Syn.subst_up_shift]

private theorem qVandBounded_at {Q a b R k : PTm n}
    (h : Γ ⊢[PRAAx] qVandBounded Q a b R) (hk : Γ ⊢[PRAAx] le k R) :
    Γ ⊢[PRAAx] qBinom Q (a + b) k ≐ qVandSum Q a b k := by
  have h1 : Γ ⊢[PRAAx] lt k (succ R) ⟶ qBinom Q (a + b) k ≐ qVandSum Q a b k := by
    simpa only [Fm.subst_imp, Fm.subst_eq, subst_lt, PTm.subst_succ, subst_qBinom,
      PTm.subst_add, subst_qVandSum, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using h.allE k
  exact h1.impE (Order.lt_succ_of_le hk)

/-- **`q`-Vandermonde identity**: for `Q ≥ 2` and all `a, b, k`,
`[a + b choose k]_Q = ∑_{j ≤ k} Q^{(a ∸ j)(k ∸ j)} [a choose j]_Q [b choose k ∸ j]_Q`. -/
theorem qVandermonde {Q : PTm n} (hq : Γ ⊢[PRAAx] le two Q) (a b k : PTm n) :
    Γ ⊢[PRAAx] qBinom Q (a + b) k ≐ qVandSum Q a b k := by
  have hbound : ∀ (R : PTm n), Γ ⊢[PRAAx] qVandBounded Q a b R := by
    intro R
    ipra_binduct_upto b using [subst_qVandBounded]
    · unfold qVandBounded
      ipra_enter [_hk] with [hq] using [subst_qBinom, PTm.subst_add, PTm.subst_zero, subst_qVandSum]
      let S {r : ℕ} (v : PTm r) : PTm (r + 1) := Syn.shift v
      let Δ := lt (var 0) (succ (S R)) :: List.map Fm.shift Γ
      have hL : Δ ⊢[PRAAx] qBinom (S Q) (S a + zero) (var 0) ≐ qBinom (S Q) (S a) (var 0) :=
        qBinom_congr_local (.eqRefl _) (add_zero _) (.eqRefl _)
      have hpt : Δ ⊢[PRAAx] qVandSum (S Q) (S a) zero (var 0) ≐ qBinom (S Q) (S a) (var 0) := by
        rw [qVandSum]
        refine (sum_succ _ (var 0) _).eqTrans ?_
        have hpre : Δ ⊢[PRAAx] ap2 (sumF qVandBody) (var 0) (pairT (pairT (S Q) (S a)) (pairT zero (var 0))) ≐ zero := by
          refine sum_zero_of_bounded _ _ _ (.allI (.impI ?_))
          have hp_eq : Syn.shift (pairT (pairT (S Q) (S a)) (pairT zero (var 0))) =
              pairT (pairT (Syn.shift (S Q)) (Syn.shift (S a))) (pairT zero (Syn.shift (var 0))) := by
            simp only [Syn.shift, subst_pairT, PTm.subst_zero]
          rw [hp_eq]
          refine (qVandBody_at _ _ _ _ _).eqTrans ?_
          let Δ2 := lt (var 0) (Syn.shift (var 0 : PTm (n + 1))) :: List.map Fm.shift Δ
          have hpos : Δ2 ⊢[PRAAx] le one (monus (Syn.shift (var 0 : PTm (n + 1))) (var 0 : PTm (n + 2))) :=
            Common.one_le_monus_of_lt (var 0 : PTm (n + 2)) (Syn.shift (var 0 : PTm (n + 1))) Prf.hyp0
          exact congrMul (.eqRefl _) (qBinom_gt_zero _ hpos) |>.eqTrans (mul_zero _)
        have hlast := qVandBody_at (Γ := Δ) (S Q) (S a) zero (var 0) (var 0)
        have hlast' := hlast.eqTrans
          ((congrMul (congrMul
            ((congrAp2 powF ((congrMul (.eqRefl _) (monus_self (var 0))).eqTrans (mul_zero _)) (.eqRefl _)).eqTrans (pw_zero _))
            (.eqRefl _))
            ((qBinom_congr_local (.eqRefl _) (.eqRefl _) (monus_self (var 0))).eqTrans (qBinom_zero_right hq zero))).eqTrans
            ((congrMul (one_mul _) (.eqRefl _)).eqTrans (Common.mul_one_right _)))
        exact (congrAdd hpre hlast').eqTrans (zero_add _)
      exact hL.eqTrans hpt.eqSymm
    · ipra_step [ih, _hb] with [hq] using [subst_qVandBounded]
      ipra_scope b' sh Δ0 shifting [Q]
      unfold qVandBounded
      ipra_enter [hkR] with [hq, ih] using [subst_qBinom, PTm.subst_add, PTm.subst_succ, subst_qVandSum]
      let S {r : ℕ} (v : PTm r) : PTm (r + 1) := Syn.shift v
      have hbranch : ∀ {Δs : List (Fm PTm (n + 2))},
          (Δs ⊢[PRAAx] lt (var 0) (succ (S (sh R)))) →
          (Δs ⊢[PRAAx] le two (S Q')) →
          (Δs ⊢[PRAAx] qVandBounded (S Q') (S (sh a)) (S b') (S (sh R))) →
          (Δs ⊢[PRAAx] qBinom (S Q') (S (sh a) + succ (S b')) (var 0) ≐
            qVandSum (S Q') (S (sh a)) (succ (S b')) (var 0)) := by
        intro Δs hkR hq ih
        refine .orE (zero_or_succ (var 0)) ?_ ?_
        · have hk0 : (var 0 ≐ zero) :: Δs ⊢[PRAAx] var 0 ≐ zero := Prf.hyp0
          have hL := (qBinom_congr_local (.eqRefl (S Q')) (.eqRefl (S (sh a) + succ (S b'))) hk0).eqTrans
            (qBinom_zero_right hq.wk (S (sh a) + succ (S b')))
          have hR : (var 0 ≐ zero) :: Δs ⊢[PRAAx] qVandSum (S Q') (S (sh a)) (succ (S b')) (var 0) ≐ one := by
            have hc := congrAp2 (sumF qVandBody) (congrSucc hk0)
              (congrPairT (.eqRefl (pairT (S Q') (S (sh a)))) (congrPairT (.eqRefl (succ (S b'))) hk0))
            refine hc.eqTrans ((sum_succ _ zero _).eqTrans ?_)
            have hz := sum_zero (Γ := (var 0 ≐ zero) :: Δs) qVandBody (pairT (pairT (S Q') (S (sh a))) (pairT (succ (S b')) zero))
            have h0 : (var 0 ≐ zero) :: Δs ⊢[PRAAx]
                inst2 qVandBody zero (pairT (pairT (S Q') (S (sh a))) (pairT (succ (S b')) zero)) ≐ one :=
              (qVandBody_at (S Q') (S (sh a)) (succ (S b')) zero zero).eqTrans
                ((congrMul (congrMul
                  ((congrAp2 powF ((congrMul (.eqRefl _) (monus_zero zero)).eqTrans (mul_zero _)) (.eqRefl _)).eqTrans (pw_zero _))
                  (qBinom_zero_right hq.wk (S (sh a))))
                  ((qBinom_congr_local (.eqRefl (S Q')) (.eqRefl (succ (S b'))) (monus_zero zero)).eqTrans (qBinom_zero_right hq.wk (succ (S b'))))).eqTrans
                  ((congrMul (one_mul _) (.eqRefl _)).eqTrans (Common.mul_one_right _)))
            exact (congrAdd hz h0).eqTrans (zero_add _)
          exact hL.eqTrans hR.eqSymm
        · let k' : PTm (n + 2) := pred (var 0)
          have hks : (var 0 ≐ succ k') :: Δs ⊢[PRAAx] var 0 ≐ succ k' := Prf.hyp0
          have hL : (var 0 ≐ succ k') :: Δs ⊢[PRAAx]
              qBinom (S Q') (S (sh a) + succ (S b')) (var 0) ≐
                qBinom (S Q') (S (sh a) + S b') (succ k') +
                  pw (S Q') (monus (S (sh a) + S b') k') * qBinom (S Q') (S (sh a) + S b') k' :=
            (qBinom_congr_local (.eqRefl _) (add_succ _ _) hks).eqTrans
              (qBinom_recurrence hq.wk (S (sh a) + S b') k')
          have hk'_le : (var 0 ≐ succ k') :: Δs ⊢[PRAAx] le (succ k') (S (sh R)) :=
            le_congr hks (.eqRefl _) (Order.le_of_lt_succ hkR.wk)
          have hih1 := qVandBounded_at (k := succ k') ih.wk hk'_le
          have hih2 := qVandBounded_at (k := k') ih.wk (le_trans (le_succ_self k') hk'_le)
          have hL' := hL.eqTrans (congrAdd hih1 (congrMul (.eqRefl _) hih2))
          have hsum_add : (var 0 ≐ succ k') :: Δs ⊢[PRAAx]
              qVandSum (S Q') (S (sh a)) (S b') (succ k') +
                pw (S Q') (monus (S (sh a) + S b') k') * qVandSum (S Q') (S (sh a)) (S b') k' ≐
              qVandSum (S Q') (S (sh a)) (succ (S b')) (succ k') := by
            let Δk' : List (Fm PTm (n + 2)) := (var 0 ≐ succ k') :: Δs
            let p1 := pairT (pairT (S Q') (S (sh a))) (pairT (S b') (succ k'))
            let p2 := pairT (pairT (S Q') (S (sh a))) (pairT (S b') k')
            let p3 := pairT (pairT (S Q') (S (sh a))) (pairT (succ (S b')) (succ k'))
            rw [qVandSum, qVandSum, qVandSum]
            have htop : Δk' ⊢[PRAAx]
                ap2 (sumF qVandBody) (succ (succ k')) p1 ≐
                  ap2 (sumF qVandBody) (succ k') p1 + inst2 qVandBody (succ k') p1 :=
              sum_succ (Γ := Δk') _ _ _
            have htop3 : Δk' ⊢[PRAAx]
                ap2 (sumF qVandBody) (succ (succ k')) p3 ≐
                  ap2 (sumF qVandBody) (succ k') p3 + inst2 qVandBody (succ k') p3 :=
              sum_succ (Γ := Δk') _ _ _
            have hlast_eq : Δk' ⊢[PRAAx] inst2 qVandBody (succ k') p1 ≐ inst2 qVandBody (succ k') p3 := by
              refine (qVandBody_at _ _ _ _ _).eqTrans ?_
              have h0 := monus_self (Γ := Δk') (succ k')
              exact ((congrMul (.eqRefl _) ((qBinom_congr_local (.eqRefl _) (.eqRefl _) h0).eqTrans
                ((qBinom_zero_right hq.wk _).eqTrans (qBinom_zero_right hq.wk _).eqSymm))).eqTrans
                (congrMul (.eqRefl _) (qBinom_congr_local (.eqRefl _) (.eqRefl _) h0.eqSymm))).eqTrans
                (qVandBody_at _ _ _ _ _).eqSymm
            have hterm_eq : ∀ {r₁ : ℕ} (Δ' : List (Fm PTm r₁)) (Q₁ a₁ b₁ k₁ j : PTm r₁),
                (Δ' ⊢[PRAAx] le two Q₁) → (Δ' ⊢[PRAAx] le j k₁) →
                (Δ' ⊢[PRAAx]
                  pw Q₁ (monus a₁ j * monus (succ k₁) j) * qBinom Q₁ a₁ j * qBinom Q₁ b₁ (monus (succ k₁) j) +
                  pw Q₁ (monus (a₁ + b₁) k₁) *
                    (pw Q₁ (monus a₁ j * monus k₁ j) * qBinom Q₁ a₁ j * qBinom Q₁ b₁ (monus k₁ j)) ≐
                  pw Q₁ (monus a₁ j * monus (succ k₁) j) * qBinom Q₁ a₁ j *
                    qBinom Q₁ (succ b₁) (monus (succ k₁) j)) := by
              intro r₁ Δ' Q₁ a₁ b₁ k₁ j hq₁ hjk
              have hm_succ : Δ' ⊢[PRAAx] monus (succ k₁) j ≐ succ (monus k₁ j) := Common.monus_succ_of_le hjk
              have hrec := qBinom_recurrence hq₁ b₁ (monus k₁ j)
              refine .orE (lt_or_le a₁ j) ?_ ?_
              · let Δa : List (Fm PTm r₁) := lt a₁ j :: Δ'
                have hz : Δa ⊢[PRAAx] qBinom Q₁ a₁ j ≐ zero := qBinom_gt_zero Q₁ Prf.hyp0
                have hz' := congrMul (.eqRefl (pw Q₁ (monus a₁ j * monus (succ k₁) j))) hz
                have hz'' := congrMul (.eqRefl (pw Q₁ (monus a₁ j * monus k₁ j))) hz
                have h0L := congrAdd
                  (congrMul hz' (.eqRefl (qBinom Q₁ b₁ (monus (succ k₁) j))))
                  (congrMul (.eqRefl (pw Q₁ (monus (a₁ + b₁) k₁)))
                    (congrMul hz'' (.eqRefl (qBinom Q₁ b₁ (monus k₁ j)))))
                have h0R := (congrMul hz' (.eqRefl (qBinom Q₁ (succ b₁) (monus (succ k₁) j)))).eqTrans
                  (by ipra_ring : Δa ⊢[PRAAx] _ ≐ zero)
                exact (h0L.eqTrans (by ipra_ring : Δa ⊢[PRAAx] _ ≐ zero)).eqTrans h0R.eqSymm
              · refine .orE (lt_or_le b₁ (monus k₁ j)) ?_ ?_
                · let Δb : List (Fm PTm r₁) := lt b₁ (monus k₁ j) :: le j a₁ :: Δ'
                  have hz : Δb ⊢[PRAAx] qBinom Q₁ b₁ (monus k₁ j) ≐ zero := qBinom_gt_zero Q₁ Prf.hyp0
                  have hgt2 : Δb ⊢[PRAAx] lt b₁ (succ (monus k₁ j)) := le_trans Prf.hyp0 (le_succ_self _)
                  have hz2 : Δb ⊢[PRAAx] qBinom Q₁ b₁ (succ (monus k₁ j)) ≐ zero := qBinom_gt_zero Q₁ hgt2
                  have hz3 : Δb ⊢[PRAAx] lt (succ b₁) (succ (monus k₁ j)) := Order.succ_le_succ Prf.hyp0
                  have hz4 : Δb ⊢[PRAAx] qBinom Q₁ (succ b₁) (succ (monus k₁ j)) ≐ zero := qBinom_gt_zero Q₁ hz3
                  refine (congrAdd (congrMul (.eqRefl _) ((qBinom_congr_local (.eqRefl _) (.eqRefl _) hm_succ.wk.wk).eqTrans hz2))
                    (congrMul (.eqRefl _) (congrMul (.eqRefl _) hz))).eqTrans ?_
                  exact (by ipra_ring : Δb ⊢[PRAAx] _ ≐ zero).eqTrans
                    ((congrMul (.eqRefl _) ((qBinom_congr_local (.eqRefl _) (.eqRefl _) hm_succ.wk.wk).eqTrans hz4)).eqTrans
                      (mul_zero _)).eqSymm
                · let Δab : List (Fm PTm r₁) := le (monus k₁ j) b₁ :: le j a₁ :: Δ'
                  have hja : Δab ⊢[PRAAx] le j a₁ := Prf.hyp (List.Mem.tail _ (List.Mem.head _))
                  have hbj : Δab ⊢[PRAAx] le (monus k₁ j) b₁ := Prf.hyp0
                  have hexp : Δab ⊢[PRAAx]
                      monus (a₁ + b₁) k₁ + monus a₁ j * monus k₁ j ≐
                        monus a₁ j * monus (succ k₁) j + monus b₁ (monus k₁ j) := by
                    have h5_eq : Δab ⊢[PRAAx] a₁ + b₁ ≐ k₁ + (monus a₁ j + monus b₁ (monus k₁ j)) := by
                      apply zt_ofNat_inj; apply ZT.derive
                      simp only [ZT.toZ_ofNat, LeanProofs.IPRA.Q.mk_add, map_add]
                      have hjk_ab : Δab ⊢[PRAAx] le j k₁ := hjk.wk.wk
                      have e1 := natEq (eq_add_of_le hjk_ab)
                      have e2 := natEq (eq_add_of_le hja)
                      have e3 := natEq (eq_add_of_le hbj)
                      simp only [LeanProofs.IPRA.Q.mk_add, map_add] at e1 e2 e3
                      linear_combination e2 + e3 - e1
                    have h7 := Common.monus_of_eq h5_eq
                    apply zt_ofNat_inj; apply ZT.derive
                    simp only [ZT.toZ_ofNat, LeanProofs.IPRA.Q.mk_add, LeanProofs.IPRA.Q.mk_mul,
                      map_add, map_mul]
                    have e7 := natEq h7
                    have hm_ab : Δab ⊢[PRAAx] monus (succ k₁) j ≐ succ (monus k₁ j) := hm_succ.wk.wk
                    have e4 := natEq hm_ab
                    simp only [LeanProofs.IPRA.Q.mk_add, LeanProofs.IPRA.Q.mk_succ, map_add, map_one] at e7 e4
                    linear_combination e7 - Groth.ι (LeanProofs.IPRA.Q.mk _ (monus a₁ j)) * e4
                  have hpw : Δab ⊢[PRAAx]
                      pw Q₁ (monus (a₁ + b₁) k₁) * pw Q₁ (monus a₁ j * monus k₁ j) ≐
                        pw Q₁ (monus a₁ j * monus (succ k₁) j) * pw Q₁ (monus b₁ (monus k₁ j)) :=
                    (pw_add Q₁ _ _).eqSymm.eqTrans
                      ((congrAp2 powF hexp (.eqRefl Q₁)).eqTrans (pw_add Q₁ _ _))
                  have hm_ab : Δab ⊢[PRAAx] monus (succ k₁) j ≐ succ (monus k₁ j) := hm_succ.wk.wk
                  have hrec_ab : Δab ⊢[PRAAx] qBinom Q₁ (succ b₁) (succ (monus k₁ j)) ≐
                      qBinom Q₁ b₁ (succ (monus k₁ j)) + pw Q₁ (monus b₁ (monus k₁ j)) * qBinom Q₁ b₁ (monus k₁ j) :=
                    hrec.wk.wk
                  have hrec' := (qBinom_congr_local (.eqRefl Q₁) (.eqRefl (succ b₁)) hm_ab).eqTrans hrec_ab
                  exact
                    (congrAdd (congrMul (.eqRefl _) (qBinom_congr_local (.eqRefl _) (.eqRefl _) hm_succ.wk.wk))
                      ((by ipra_ring : Δab ⊢[PRAAx] _ ≐
                        (pw Q₁ (monus (a₁ + b₁) k₁) * pw Q₁ (monus a₁ j * monus k₁ j)) *
                          qBinom Q₁ a₁ j * qBinom Q₁ b₁ (monus k₁ j)).eqTrans
                        (congrMul (congrMul hpw (.eqRefl _)) (.eqRefl _)))).eqTrans
                      ((by ipra_ring : Δab ⊢[PRAAx] _ ≐
                        pw Q₁ (monus a₁ j * monus (succ k₁) j) * qBinom Q₁ a₁ j *
                          (qBinom Q₁ b₁ (succ (monus k₁ j)) + pw Q₁ (monus b₁ (monus k₁ j)) * qBinom Q₁ b₁ (monus k₁ j))).eqTrans
                        (congrMul (.eqRefl _) hrec'.eqSymm))
            have hmerge : Δk' ⊢[PRAAx]
                ap2 (sumF qVandBody) (succ k') p1 +
                  pw (S Q') (monus (S (sh a) + S b') k') * ap2 (sumF qVandBody) (succ k') p2 ≐
                ap2 (sumF qVandBody) (succ k') p3 := by
              apply zt_ofNat_inj; apply ZT.derive
              let C := pw (S Q') (monus (S (sh a) + S b') k')
              let s1 : ZB := ⟨inst2 qVandBody (var 0) (fstT (var 1)), zero⟩
              let s2 : ZB := ⟨fstT (sndT (var 1)) * inst2 qVandBody (var 0) (sndT (sndT (var 1))), zero⟩
              let pM := pairT p1 (pairT C p2)
              have hs1 : ZT.toZ Δk' (s1.sum (succ k') pM) = ZT.toZ Δk' (ZT.ofNat (ap2 (sumF qVandBody) (succ k') p1)) := by
                rw [ZT.toZ_ofNat, ← ZB.toZ_sum_ofNat qVandBody (succ k') p1]
                refine ZB.toZ_sum_congr s1 (ZB.ofNat qVandBody) pM p1 (succ k') ?_
                ipra_enter [_hj] using [ZT.subst_eq, ZB.subst_val, subst_pairT]
                apply ZT.derive
                simp only [s1, ZB.val, ZB.ofNat, inst2, PTm.subst_zero]
                change ZT.toZ _ (ZT.ofNat (Syn.subst ![var 0, Syn.shift pM] (inst2 qVandBody (var 0) (fstT (var 1))))) =
                  ZT.toZ _ (ZT.ofNat (Syn.subst ![var 0, Syn.shift p1] qVandBody))
                simp only [subst_inst2, subst_fstT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, Syn.shift, pM, subst_pairT]
                exact zt_toZ_ofNat_congr (congrInst2 qVandBody (.eqRefl _) (fst_pair _ _))
              have hs2 : ZT.toZ Δk' (s2.sum (succ k') pM) =
                  ZT.toZ Δk' (ZT.ofNat C) * ZT.toZ Δk' (ZT.ofNat (ap2 (sumF qVandBody) (succ k') p2)) := by
                rw [ZT.toZ_ofNat (ap2 (sumF qVandBody) (succ k') p2), ← ZB.toZ_sum_ofNat qVandBody (succ k') p2]
                refine ZB.toZ_sum_scale s2 (ZB.ofNat qVandBody) (ZT.ofNat C) (succ k') pM p2 ?_
                ipra_enter [_hj] using [ZT.subst_eq, ZT.subst_mul, ZT.subst_ofNat, ZB.subst_val, subst_pairT]
                apply ZT.derive
                rw [ZT.toZ_mul]
                simp only [s2, ZB.val, ZB.ofNat, inst2, PTm.subst_zero]
                change ZT.toZ _ (ZT.ofNat (Syn.subst ![var 0, Syn.shift pM] (fstT (sndT (var 1)) * inst2 qVandBody (var 0) (sndT (sndT (var 1)))))) =
                  ZT.toZ _ (ZT.ofNat (Syn.shift C)) * ZT.toZ _ (ZT.ofNat (Syn.subst ![var 0, Syn.shift p2] qVandBody))
                simp only [PTm.subst_mul, subst_inst2, subst_fstT, subst_sndT, Syn.subst_var,
                  Matrix.cons_val_zero, Matrix.cons_val_one, zt_toZ_ofNat_mul, Syn.shift, pM, subst_pairT]
                rw [zt_toZ_ofNat_congr ((congrFst (snd_pair _ _)).eqTrans (fst_pair _ _)),
                  zt_toZ_ofNat_congr (congrInst2 qVandBody (.eqRefl _) ((congrSnd (snd_pair _ _)).eqTrans (snd_pair _ _)))]
                rfl
              rw [zt_toZ_ofNat_add, zt_toZ_ofNat_mul, ← hs1, ← hs2, ← ZB.toZ_sum_add,
                ZT.toZ_ofNat, ← ZB.toZ_sum_ofNat qVandBody (succ k') p3]
              refine ZB.toZ_sum_congr (s1 + s2) (ZB.ofNat qVandBody) pM p3 (succ k') ?_
              ipra_enter [hj] with [hq.wk] using [ZT.subst_eq, ZB.subst_val, subst_pairT]
              apply ZT.derive
              let Δj' : List (Fm PTm (n + 3)) :=
                lt (var 0) (succ (Syn.subst (fun i => var i.succ) k')) :: List.map Fm.shift Δk'
              have hjk : Δj' ⊢[PRAAx] le (var 0) (Syn.shift k') := Order.le_of_lt_succ hj
              rw [ZB.toZ_val_add]
              have h1t : ZT.toZ Δj' (s1.val (var 0) (Syn.shift pM)) =
                  ZT.toZ Δj' (ZT.ofNat (pw (Syn.shift (S Q')) (monus (Syn.shift (S (sh a))) (var 0) * monus (succ (Syn.shift k')) (var 0)) *
                    qBinom (Syn.shift (S Q')) (Syn.shift (S (sh a))) (var 0) *
                    qBinom (Syn.shift (S Q')) (Syn.shift (S b')) (monus (succ (Syn.shift k')) (var 0)))) := by
                simp only [s1, ZB.val, inst2, PTm.subst_zero]
                change ZT.toZ _ (ZT.ofNat (Syn.subst ![var 0, Syn.shift pM] (inst2 qVandBody (var 0) (fstT (var 1))))) = _
                simp only [subst_inst2, subst_fstT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, pM, subst_pairT, Syn.shift]
                exact zt_toZ_ofNat_congr ((congrInst2 qVandBody (.eqRefl _) (fst_pair _ _)).eqTrans
                  (by simp only [p1, subst_pairT, PTm.subst_succ]; exact qVandBody_at _ _ _ _ _))
              have h2t : ZT.toZ Δj' (s2.val (var 0) (Syn.shift pM)) =
                  ZT.toZ Δj' (ZT.ofNat (pw (Syn.shift (S Q')) (monus (Syn.shift (S (sh a)) + Syn.shift (S b')) (Syn.shift k')) *
                    (pw (Syn.shift (S Q')) (monus (Syn.shift (S (sh a))) (var 0) * monus (Syn.shift k') (var 0)) *
                      qBinom (Syn.shift (S Q')) (Syn.shift (S (sh a))) (var 0) *
                      qBinom (Syn.shift (S Q')) (Syn.shift (S b')) (monus (Syn.shift k') (var 0))))) := by
                simp only [s2, ZB.val, inst2, PTm.subst_zero]
                change ZT.toZ _ (ZT.ofNat (Syn.subst ![var 0, Syn.shift pM] (fstT (sndT (var 1)) * inst2 qVandBody (var 0) (sndT (sndT (var 1)))))) = _
                simp only [PTm.subst_mul, subst_inst2, subst_fstT, subst_sndT, Syn.subst_var,
                  Matrix.cons_val_zero, Matrix.cons_val_one, pM, subst_pairT, Syn.shift]
                exact zt_toZ_ofNat_congr (congrMul
                  ((congrFst (snd_pair _ _)).eqTrans (by simp only [C, subst_pw_local, PTm.subst_monus, PTm.subst_add]; exact fst_pair _ _))
                  ((congrInst2 qVandBody (.eqRefl _) ((congrSnd (snd_pair _ _)).eqTrans (snd_pair _ _))).eqTrans
                    (by simp only [p2, subst_pairT]; exact qVandBody_at _ _ _ _ _)))
              have h3t : ZT.toZ Δj' ((ZB.ofNat qVandBody).val (var 0) (Syn.shift p3)) =
                  ZT.toZ Δj' (ZT.ofNat (pw (Syn.shift (S Q')) (monus (Syn.shift (S (sh a))) (var 0) * monus (succ (Syn.shift k')) (var 0)) *
                    qBinom (Syn.shift (S Q')) (Syn.shift (S (sh a))) (var 0) *
                    qBinom (Syn.shift (S Q')) (succ (Syn.shift (S b'))) (monus (succ (Syn.shift k')) (var 0)))) := by
                simp only [ZB.val, ZB.ofNat, inst2, PTm.subst_zero]
                change ZT.toZ Δj' (ZT.ofNat (inst2 qVandBody (var 0) (Syn.shift p3))) = _
                simp only [p3, Syn.shift, subst_pairT, PTm.subst_succ]
                exact zt_toZ_ofNat_congr (qVandBody_at _ _ _ _ _)
              dsimp only [Δj', Syn.shift] at h1t h2t h3t hjk ⊢
              rw [h1t, h2t, h3t, ← zt_toZ_ofNat_add]
              exact zt_toZ_ofNat_congr (hterm_eq _ _ _ _ _ _ hq.wk hjk)
            exact (congrAdd htop (.eqRefl _)).eqTrans
              ((by ipra_ring : _ ⊢[PRAAx] _ ≐
                (ap2 (sumF qVandBody) (succ k') p1 +
                  pw (S Q') (monus (S (sh a) + S b') k') * ap2 (sumF qVandBody) (succ k') p2) +
                inst2 qVandBody (succ k') p1).eqTrans
                ((congrAdd hmerge hlast_eq).eqTrans htop3.eqSymm))
          exact hL'.eqTrans (hsum_add.eqTrans
            (congrAp2 (sumF qVandBody) (congrSucc hks.eqSymm)
              (congrPairT (.eqRefl _) (congrPairT (.eqRefl _) hks.eqSymm))))
      rw [subst_qVandBounded] at ih
      exact hbranch hkR hq ih
  exact qVandBounded_at (hbound k) (le_refl k)

/-! ## Section 4 — Primary-weight derivative identity and cleared primary-norm identity -/

/-- The primary weight `a_b = (-1)^{b - 1} · ∏_{i = 1}^{b - 1} (Q^i - 1)`. -/
def primaryWeight (Q b : PTm n) : ZT n :=
  sign (pred b) * ZT.ofNat (qFactorial Q (pred b))

@[simp] theorem subst_primaryWeight {k : ℕ} (σ : Fin n → PTm k) (Q b : PTm n) :
    (primaryWeight Q b).subst σ = primaryWeight (Syn.subst σ Q) (Syn.subst σ b) := by
  simp only [primaryWeight, ZT.subst_mul, ZT.subst_ofNat, subst_sign, PTm.subst_pred, subst_qFactorial]

/-- `a_1 = 1`. -/
theorem primaryWeight_one (Q : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (primaryWeight Q one) (ZT.ofNat one) := by
  apply ZT.derive
  simp only [primaryWeight, ZT.toZ_mul]
  rw [zt_toZ_sign_congr (pred_succ zero), sign_zero,
    zt_toZ_ofNat_congr (by ipra_congr (qFactorial (var 0) (var 1) : PTm 2) with [.eqRefl Q, pred_succ zero] using [subst_qFactorial] :
      Γ ⊢[PRAAx] qFactorial Q (pred one) ≐ qFactorial Q zero),
    zt_toZ_ofNat_congr (qFactorial_zero Q), zt_toZ_ofNat_one]
  ring

/-- `a_{b + 1} = a_b · (1 - Q^b)` for `Q ≥ 1` and `b ≥ 1`. -/
theorem primaryWeight_succ {Q b : PTm n}
    (hQ : Γ ⊢[PRAAx] le one Q) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] ZT.eq (primaryWeight Q (succ b))
      (primaryWeight Q b * (ZT.ofNat one - ZT.ofNat (pw Q b))) := by
  have hb_eq : Γ ⊢[PRAAx] b ≐ succ (pred b) := pos_of_one_le hb
  apply ZT.derive
  rw [ZT.toZ_mul, ZT.toZ_sub]
  simp only [primaryWeight, ZT.toZ_mul]
  have hs := (pred_succ b).eqTrans hb_eq
  rw [zt_toZ_sign_congr hs, sign_succ,
    zt_toZ_ofNat_congr (by ipra_congr (qFactorial (var 0) (var 1) : PTm 2) with [.eqRefl Q, hs] using [subst_qFactorial] :
      Γ ⊢[PRAAx] qFactorial Q (pred (succ b)) ≐ qFactorial Q (succ (pred b))),
    zt_toZ_ofNat_congr (qFactorial_succ Q (pred b)), zt_toZ_ofNat_mul,
    zt_toZ_ofNat_congr (congrMonus (congrAp2 powF hb_eq.eqSymm (.eqRefl Q)) (.eqRefl one))]
  have h1le : Γ ⊢[PRAAx] le one (pw Q b) := pw_one_le hQ b
  have hmon : ZT.toZ Γ (ZT.ofNat (monus (pw Q b) one)) =
      ZT.toZ Γ (ZT.ofNat (pw Q b)) - ZT.toZ Γ (ZT.ofNat one) := by
    have he := eq_add_of_le h1le
    have h := zt_toZ_ofNat_congr he
    rw [zt_toZ_ofNat_add] at h
    linear_combination -h
  rw [hmon, zt_toZ_ofNat_one]
  ring

/-- `a_b = ∏_{i < b - 1} (1 - Q^{i + 1})` for `Q ≥ 1` and `b ≥ 1`. -/
theorem primaryWeight_eq_qPochhammer {Q b : PTm n}
    (hQ : Γ ⊢[PRAAx] le one Q) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] ZT.eq (primaryWeight Q b) (qPochhammer Q (ZT.ofNat one) (ZT.ofNat Q) (pred b)) := by
  have hb_eq : Γ ⊢[PRAAx] b ≐ succ (pred b) := pos_of_one_le hb
  have hall : ∀ (k : PTm n), Γ ⊢[PRAAx]
      ZT.eq (primaryWeight Q (succ k)) (qPochhammer Q (ZT.ofNat one) (ZT.ofNat Q) k) := by
    intro k
    ipra_induct k using [ZT.subst_eq, subst_primaryWeight, subst_qPochhammer,
      ZT.subst_ofNat, subst_one_local, PTm.subst_succ]
    · apply ZT.derive
      rw [ZT.toZ_eq (primaryWeight_one Q), ZT.toZ_eq (qPochhammer_zero Q _ _)]
    · ipra_step [ih] with [hQ] using [ZT.subst_eq, subst_primaryWeight, subst_qPochhammer,
        ZT.subst_ofNat, subst_one_local, PTm.subst_succ]
      ipra_scope j sh Δ
      apply ZT.derive
      have h1 : LeanProofs.IPRA.InductTactics.ztShift (ZT.ofNat (one : PTm n)) = ZT.ofNat one := by
        simp only [LeanProofs.IPRA.InductTactics.ztShift, ZT.subst_ofNat, subst_one_local]
      have hQs : LeanProofs.IPRA.InductTactics.ztShift (ZT.ofNat Q) = ZT.ofNat (sh Q) := by
        simp only [LeanProofs.IPRA.InductTactics.ztShift, ZT.subst_ofNat]; rfl
      have h1_z : ZT.toZ Δ (LeanProofs.IPRA.InductTactics.ztShift (ZT.ofNat (one : PTm n))) = ZT.toZ Δ (ZT.ofNat one) :=
        congrArg (ZT.toZ Δ) h1
      have hQs_z : ZT.toZ Δ (LeanProofs.IPRA.InductTactics.ztShift (ZT.ofNat Q)) = ZT.toZ Δ (ZT.ofNat (sh Q)) :=
        congrArg (ZT.toZ Δ) hQs
      have hih : ZT.toZ Δ (primaryWeight (sh Q) (succ j)) =
          ZT.toZ Δ (qPochhammer (sh Q) (LeanProofs.IPRA.InductTactics.ztShift (ZT.ofNat one))
            (LeanProofs.IPRA.InductTactics.ztShift (ZT.ofNat Q)) j) := ZT.toZ_eq ih
      have hQ' : Δ ⊢[PRAAx] le one (sh Q) := hQ
      change ZT.toZ Δ (primaryWeight (sh Q) (succ (succ j))) =
        ZT.toZ Δ (qPochhammer (sh Q) (LeanProofs.IPRA.InductTactics.ztShift (ZT.ofNat one))
          (LeanProofs.IPRA.InductTactics.ztShift (ZT.ofNat Q)) (succ j))
      rw [ZT.toZ_eq (primaryWeight_succ hQ' (Common.one_le_succ j)),
        ZT.toZ_mul, ZT.toZ_sub, hih,
        ZT.toZ_eq (qPochhammer_succ (sh Q) (LeanProofs.IPRA.InductTactics.ztShift (ZT.ofNat one))
          (LeanProofs.IPRA.InductTactics.ztShift (ZT.ofNat Q)) j),
        ZT.toZ_mul, ZT.toZ_sub, ZT.toZ_mul, h1_z, hQs_z,
        zt_toZ_ofNat_congr (pw_succ (sh Q) j), zt_toZ_ofNat_mul]
  apply ZT.derive
  have h1 : Γ ⊢[PRAAx] ZT.eq (primaryWeight Q b) (primaryWeight Q (succ (pred b))) := by
    apply ZT.derive
    simp only [primaryWeight, ZT.toZ_mul]
    have hp := congrPred hb_eq
    rw [zt_toZ_sign_congr hp,
      zt_toZ_ofNat_congr (by ipra_congr (qFactorial (var 0) (var 1) : PTm 2) with [.eqRefl Q, hp] using [subst_qFactorial])]
  rw [ZT.toZ_eq h1, ZT.toZ_eq (hall (pred b))]

/-- Signed body for the derivative-at-`1` subspace sum:
`(-1)^{j - 1} · j · Q^{j(j-1)/2} · [b choose j]_Q` (vanishing at `j = 0`). -/
def primaryWeightSubspaceBody : ZB :=
  let Q := fstT (var 1)
  let b := sndT (var 1)
  let j := var 0
  let v := (-sign j) * ZT.ofNat (j * staircase Q j * qBinom Q b j)
  ⟨v.pos, v.neg⟩

/-- Subspace sum `∑_{j = 1}^b (-1)^{j - 1} j Q^{j(j-1)/2} [b choose j]_Q`. -/
def primaryWeightSubspaceSum (Q b : PTm n) : ZT n :=
  primaryWeightSubspaceBody.sum (succ b) (pairT Q b)

@[simp] theorem subst_primaryWeightSubspaceSum {k : ℕ} (σ : Fin n → PTm k) (Q b : PTm n) :
    (primaryWeightSubspaceSum Q b).subst σ =
      primaryWeightSubspaceSum (Syn.subst σ Q) (Syn.subst σ b) := by
  simp only [primaryWeightSubspaceSum, ZB.subst_sum, PTm.subst_succ, subst_pairT]

private theorem primaryWeightSubspaceBody_at (Q b j : PTm n) :
    ZT.toZ Γ (primaryWeightSubspaceBody.val j (pairT Q b)) =
      (-ZT.toZ Γ (sign j)) * ZT.toZ Γ (ZT.ofNat (j * staircase Q j * qBinom Q b j)) := by
  have hQ : Γ ⊢[PRAAx] fstT (pairT Q b) ≐ Q := fst_pair Q b
  have hb : Γ ⊢[PRAAx] sndT (pairT Q b) ≐ b := snd_pair Q b
  have hval : primaryWeightSubspaceBody.val j (pairT Q b) =
      (-sign j) * ZT.ofNat (j * staircase (fstT (pairT Q b)) j *
        qBinom (fstT (pairT Q b)) (sndT (pairT Q b)) j) := by
    show ((-sign (var 0)) * ZT.ofNat (var 0 * staircase (fstT (var 1)) (var 0) *
      qBinom (fstT (var 1)) (sndT (var 1)) (var 0))).subst ![j, pairT Q b] = _
    simp only [ZT.subst_mul, ZT.subst_neg, ZT.subst_ofNat, subst_sign, PTm.subst_mul,
      subst_staircase, subst_qBinom, subst_fstT, subst_sndT,
      Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hval, ZT.toZ_mul, ZT.toZ_neg,
    zt_toZ_ofNat_congr (congrMul (congrMul (.eqRefl j) (staircase_congr_local hQ (.eqRefl j)))
      (qBinom_congr_local hQ hb (.eqRefl j)))]

/-- **Primary-weight subspace-sum identity** (`single_place_packets.md`, line 106):
for `Q ≥ 2` and `b ≥ 1`,
`a_b = ∑_{j = 1}^b (-1)^{j - 1} j Q^{j(j-1)/2} [b choose j]_Q`. -/
theorem primaryWeight_subspace_sum {Q b : PTm n}
    (hq : Γ ⊢[PRAAx] le two Q) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] ZT.eq (primaryWeight Q b) (primaryWeightSubspaceSum Q b) := by
  have hb_eq : Γ ⊢[PRAAx] b ≐ succ (pred b) := pos_of_one_le hb
  have hall : ∀ (k : PTm n), Γ ⊢[PRAAx]
      ZT.eq (primaryWeight Q (succ k)) (primaryWeightSubspaceSum Q (succ k)) := by
    intro k
    ipra_induct k using [ZT.subst_eq, subst_primaryWeight, subst_primaryWeightSubspaceSum, PTm.subst_succ]
    · apply ZT.derive
      rw [ZT.toZ_eq (primaryWeight_one Q), primaryWeightSubspaceSum,
        ZB.toZ_sum_succ primaryWeightSubspaceBody one,
        ZB.toZ_sum_succ primaryWeightSubspaceBody zero,
        ZB.toZ_sum_zero, _root_.zero_add,
        primaryWeightSubspaceBody_at, primaryWeightSubspaceBody_at,
        sign_zero, sign_succ, sign_zero,
        zt_toZ_ofNat_congr (congrMul (zero_mul _) (.eqRefl _)),
        zt_toZ_ofNat_congr (zero_mul _), zt_toZ_ofNat_zero,
        zt_toZ_ofNat_congr (congrMul (congrMul (.eqRefl _) (stair_succ _ zero)) (qBinom_self hq one)),
        zt_toZ_ofNat_congr (congrMul (congrMul (.eqRefl _) ((congrMul (staircase_zero_local _) (pw_zero _)).eqTrans (one_mul _))) (.eqRefl _)),
        zt_toZ_ofNat_congr (congrMul (one_mul one) (.eqRefl _)),
        zt_toZ_ofNat_congr (one_mul one), zt_toZ_ofNat_one]
      ring
    · ipra_step [ih] with [hq] using [ZT.subst_eq, subst_primaryWeight, subst_primaryWeightSubspaceSum, PTm.subst_succ]
      ipra_scope j sh Δ
      let b0 := succ j
      have hQ1 : Δ ⊢[PRAAx] le one (sh Q) := le_trans one_le_two hq
      have hb0 : Δ ⊢[PRAAx] le one b0 := Common.one_le_succ j
      apply ZT.derive
      change ZT.toZ Δ (primaryWeight (sh Q) (succ b0)) =
        ZT.toZ Δ (primaryWeightSubspaceSum (sh Q) (succ b0))
      have hih : ZT.toZ Δ (primaryWeight (sh Q) b0) = ZT.toZ Δ (primaryWeightSubspaceSum (sh Q) b0) :=
        ZT.toZ_eq ih
      rw [ZT.toZ_eq (primaryWeight_succ hQ1 hb0), ZT.toZ_mul, ZT.toZ_sub, hih,
        zt_toZ_ofNat_one]
      have hstep : ZT.toZ Δ (primaryWeightSubspaceSum (sh Q) (succ b0)) =
          ZT.toZ Δ (primaryWeightSubspaceSum (sh Q) b0) -
          ZT.toZ Δ (ZT.ofNat (pw (sh Q) b0)) *
            (ZT.toZ Δ (primaryWeightSubspaceSum (sh Q) b0) -
              ZT.toZ Δ (subspaceMobiusSum (sh Q) b0)) := by
        have hsplit := ZB.toZ_sum_split (Γ := Δ) primaryWeightSubspaceBody one (succ b0) (pairT (sh Q) (succ b0))
        have hadd : Δ ⊢[PRAAx] succ (succ b0) ≐ one + succ b0 := by ipra_ring
        rw [primaryWeightSubspaceSum, ZB.toZ_sum_bound_congr primaryWeightSubspaceBody hadd _, hsplit,
          ZB.toZ_sum_succ primaryWeightSubspaceBody zero, ZB.toZ_sum_zero, _root_.zero_add,
          primaryWeightSubspaceBody_at,
          zt_toZ_ofNat_congr (congrMul (zero_mul _) (.eqRefl _)),
          zt_toZ_ofNat_congr (zero_mul _), zt_toZ_ofNat_zero]
        have hterm_step : ZT.toZ Δ ((ZB.offZB primaryWeightSubspaceBody).sum (succ b0)
            (pairT one (pairT (sh Q) (succ b0)))) =
            ZT.toZ Δ (primaryWeightSubspaceSum (sh Q) b0) -
            ZT.toZ Δ (ZT.ofNat (pw (sh Q) b0)) * ZT.toZ Δ (primaryWeightSubspaceSum (sh Q) b0) +
            ZT.toZ Δ (ZT.ofNat (pw (sh Q) b0)) * ZT.toZ Δ (subspaceMobiusSum (sh Q) b0) := by
          have h1body : ZB := primaryWeightSubspaceBody
          -- Use induction on the prefix bound? Simpler: ZB.toZ_sum_congr with exact pointwise step!
          let s1 : ZB :=
            let Q' := fstT (var 1); let b' := sndT (var 1); let k := var 0
            let v := (-sign (succ k)) * ZT.ofNat (succ k * staircase Q' (succ k) * qBinom Q' b' (succ k))
            ⟨v.pos, v.neg⟩
          let s2 : ZB :=
            let Q' := fstT (var 1); let b' := sndT (var 1); let k := var 0
            let v := (-ZT.ofNat (pw Q' b')) * (primaryWeightSubspaceBody.val k (var 1) - subspaceMobiusBody.val k (var 1))
            ⟨v.pos, v.neg⟩
          have hcongr := ZB.toZ_sum_congr (Γ := Δ) (ZB.offZB primaryWeightSubspaceBody) (s1 + s2)
            (pairT one (pairT (sh Q) (succ b0))) (pairT (sh Q) b0) (succ b0) ?_
          · rw [hcongr, ZB.toZ_sum_add]
            have hs1_eq : ZT.toZ Δ (s1.sum (succ b0) (pairT (sh Q) b0)) =
                ZT.toZ Δ (primaryWeightSubspaceSum (sh Q) b0) := by
              have hsplit1 := ZB.toZ_sum_split (Γ := Δ) primaryWeightSubspaceBody one b0 (pairT (sh Q) b0)
              have hadd1 : Δ ⊢[PRAAx] succ b0 ≐ one + b0 := by ipra_ring
              rw [primaryWeightSubspaceSum, ZB.toZ_sum_bound_congr primaryWeightSubspaceBody hadd1 _,
                hsplit1, ZB.toZ_sum_succ primaryWeightSubspaceBody zero, ZB.toZ_sum_zero, _root_.zero_add,
                primaryWeightSubspaceBody_at,
                zt_toZ_ofNat_congr (congrMul (zero_mul _) (.eqRefl _)),
                zt_toZ_ofNat_congr (zero_mul _), zt_toZ_ofNat_zero]
              rw [ZB.toZ_sum_succ s1 b0]
              have hlast1 : ZT.toZ Δ (s1.val b0 (pairT (sh Q) b0)) = 0 := by
                show ZT.toZ Δ (((-sign (succ (var 0))) *
                  ZT.ofNat (succ (var 0) * staircase (fstT (var 1)) (succ (var 0)) *
                    qBinom (fstT (var 1)) (sndT (var 1)) (succ (var 0)))).subst ![b0, pairT (sh Q) b0]) = 0
                simp only [ZT.subst_mul, ZT.subst_neg, ZT.subst_ofNat, subst_sign, PTm.subst_mul,
                  PTm.subst_succ, subst_staircase, subst_qBinom, subst_fstT, subst_sndT,
                  Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, ZT.toZ_mul, ZT.toZ_neg]
                rw [zt_toZ_ofNat_congr (congrMul (.eqRefl _) ((qBinom_congr_local (fst_pair _ _) (snd_pair _ _) (.eqRefl _)).eqTrans (qBinom_gt_zero _ (le_refl (succ b0))))),
                  zt_toZ_ofNat_congr (mul_zero _), zt_toZ_ofNat_zero]
                ring
              rw [hlast1, _root_.add_zero]
              refine (ZB.toZ_sum_congr s1 (ZB.offZB primaryWeightSubspaceBody)
                (pairT (sh Q) b0) (pairT one (pairT (sh Q) b0)) b0 ?_).trans (by ring)
              ipra_enter [_hk] using [ZT.subst_eq, ZB.subst_val, subst_pairT, subst_one_local]
              apply ZT.derive
              rw [ZT.toZ_eq (ZB.offZB_val _ _ _ _)]
              have h1a : lt (var 0) (Syn.subst (fun i => var i.succ) b0) :: List.map Fm.shift Δ ⊢[PRAAx]
                  succ zero + var 0 ≐ succ (var 0) := by ipra_ring
              rw [ZB.toZ_val_congr primaryWeightSubspaceBody h1a (.eqRefl _),
                primaryWeightSubspaceBody_at]
              show ZT.toZ _ (((-sign (succ (var 0))) *
                ZT.ofNat (succ (var 0) * staircase (fstT (var 1)) (succ (var 0)) *
                  qBinom (fstT (var 1)) (sndT (var 1)) (succ (var 0)))).subst ![var 0, _]) = _
              simp only [ZT.subst_mul, ZT.subst_neg, ZT.subst_ofNat, subst_sign, PTm.subst_mul,
                PTm.subst_succ, subst_staircase, subst_qBinom, subst_fstT, subst_sndT,
                Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, ZT.toZ_mul, ZT.toZ_neg]
              rw [zt_toZ_ofNat_congr (congrMul (congrMul (.eqRefl _) (staircase_congr_local (fst_pair _ _) (.eqRefl _)))
                (qBinom_congr_local (fst_pair _ _) (snd_pair _ _) (.eqRefl _)))]
            have hs2_eq : ZT.toZ Δ (s2.sum (succ b0) (pairT (sh Q) b0)) =
                -(ZT.toZ Δ (ZT.ofNat (pw (sh Q) b0))) *
                  (ZT.toZ Δ (primaryWeightSubspaceSum (sh Q) b0) -
                    ZT.toZ Δ (subspaceMobiusSum (sh Q) b0)) := by
              let negMob : ZB := ⟨subspaceMobiusBody.neg, subspaceMobiusBody.pos⟩
              have hsc := ZB.toZ_sum_scale (Γ := Δ) s2 (primaryWeightSubspaceBody + negMob)
                (-(ZT.ofNat (pw (sh Q) b0))) (succ b0) (pairT (sh Q) b0) (pairT (sh Q) b0) ?_
              · rw [hsc, ZT.toZ_neg, ZB.toZ_sum_add]
                change -(ZT.toZ Δ (ZT.ofNat (pw (sh Q) b0))) *
                  (ZT.toZ Δ (primaryWeightSubspaceSum (sh Q) b0) +
                    ZT.toZ Δ (-(subspaceMobiusSum (sh Q) b0))) = _
                rw [ZT.toZ_neg]
                ring
              · ipra_enter [_hk] using [ZT.subst_eq, ZT.subst_mul, ZB.subst_val, subst_pairT,
                  ZT.subst_neg, ZT.subst_ofNat, subst_pw_local]
                apply ZT.derive
                rw [ZT.toZ_mul, ZB.toZ_val_add]
                show ZT.toZ _ (((-ZT.ofNat (pw (fstT (var 1)) (sndT (var 1)))) *
                  (primaryWeightSubspaceBody.val (var 0) (var 1) - subspaceMobiusBody.val (var 0) (var 1))).subst
                    ![var 0, _]) = _
                simp only [ZT.subst_mul, ZT.subst_sub, ZT.subst_neg, ZT.subst_ofNat,
                  subst_pw_local, ZB.subst_val, subst_fstT, subst_sndT,
                  Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one,
                  ZT.toZ_mul, ZT.toZ_sub, ZT.toZ_neg]
                rw [zt_toZ_ofNat_congr (congrAp2 powF (snd_pair _ _) (fst_pair _ _))]
                change _ = _ * (_ + ZT.toZ _ (-(subspaceMobiusBody.val _ _)))
                rw [ZT.toZ_neg]
                ring
            rw [hs1_eq, hs2_eq]
            ring
          · ipra_enter [hk] with [hq] using [ZT.subst_eq, ZB.subst_val, subst_pairT,
              subst_one_local, PTm.subst_succ]
            apply ZT.derive
            have hkle : _ ⊢[PRAAx] le (var 0) (Syn.shift b0) := Order.le_of_lt_succ hk
            rw [ZT.toZ_eq (ZB.offZB_val _ _ _ _), ZB.toZ_val_add]
            have h1a : lt (var 0) (succ (Syn.subst (fun i => var i.succ) b0)) :: List.map Fm.shift Δ ⊢[PRAAx]
                succ zero + var 0 ≐ succ (var 0) := by ipra_ring
            rw [ZB.toZ_val_congr primaryWeightSubspaceBody h1a (.eqRefl _),
              primaryWeightSubspaceBody_at]
            have hrec := qBinom_recurrence hq (Syn.subst (fun i => var i.succ) b0) (var 0)
            dsimp only [sh, Syn.shift] at hrec ⊢
            rw [zt_toZ_ofNat_congr (congrMul (.eqRefl _) hrec),
              zt_toZ_ofNat_congr (mul_add _ _ _), zt_toZ_ofNat_add]
            let Δk := lt (var 0) (succ (Syn.subst (fun i => var i.succ) b0)) :: List.map Fm.shift Δ
            have hpow_eq : Δk ⊢[PRAAx] pw (Syn.shift (sh Q)) (var 0) * pw (Syn.shift (sh Q)) (monus (Syn.shift b0) (var 0)) ≐
                pw (Syn.shift (sh Q)) (Syn.shift b0) :=
              (pw_add _ _ _).eqSymm.eqTrans (congrAp2 powF (eq_add_of_le hkle).eqSymm (.eqRefl _))
            have hst_eq : Δk ⊢[PRAAx]
                succ (var 0) * staircase (Syn.shift (sh Q)) (succ (var 0)) *
                  (pw (Syn.shift (sh Q)) (monus (Syn.shift b0) (var 0)) * qBinom (Syn.shift (sh Q)) (Syn.shift b0) (var 0)) ≐
                pw (Syn.shift (sh Q)) (Syn.shift b0) *
                  (var 0 * staircase (Syn.shift (sh Q)) (var 0) * qBinom (Syn.shift (sh Q)) (Syn.shift b0) (var 0) +
                   staircase (Syn.shift (sh Q)) (var 0) * qBinom (Syn.shift (sh Q)) (Syn.shift b0) (var 0)) := by
              refine (congrMul (congrMul (.eqRefl _) (stair_succ _ _)) (.eqRefl _)).eqTrans ?_
              refine (by ipra_ring : _ ⊢[PRAAx] _ ≐
                (pw (Syn.shift (sh Q)) (var 0) * pw (Syn.shift (sh Q)) (monus (Syn.shift b0) (var 0))) *
                  (var 0 * staircase (Syn.shift (sh Q)) (var 0) * qBinom (Syn.shift (sh Q)) (Syn.shift b0) (var 0) +
                   staircase (Syn.shift (sh Q)) (var 0) * qBinom (Syn.shift (sh Q)) (Syn.shift b0) (var 0))).eqTrans ?_
              exact congrMul hpow_eq (.eqRefl _)
            dsimp only [sh, Syn.shift] at hst_eq
            have hst_split : Δk ⊢[PRAAx]
                succ (var 0) * staircase (Syn.subst (fun i => var i.succ) (Syn.subst (fun i => var i.succ) Q)) (succ (var 0)) *
                  (pw (Syn.subst (fun i => var i.succ) (Syn.subst (fun i => var i.succ) Q)) (monus (Syn.subst (fun i => var i.succ) b0) (var 0)) *
                    qBinom (Syn.subst (fun i => var i.succ) (Syn.subst (fun i => var i.succ) Q)) (Syn.subst (fun i => var i.succ) b0) (var 0)) ≐
                pw (Syn.subst (fun i => var i.succ) (Syn.subst (fun i => var i.succ) Q)) (Syn.subst (fun i => var i.succ) b0) *
                  (var 0 * staircase (Syn.subst (fun i => var i.succ) (Syn.subst (fun i => var i.succ) Q)) (var 0) *
                    qBinom (Syn.subst (fun i => var i.succ) (Syn.subst (fun i => var i.succ) Q)) (Syn.subst (fun i => var i.succ) b0) (var 0)) +
                pw (Syn.subst (fun i => var i.succ) (Syn.subst (fun i => var i.succ) Q)) (Syn.subst (fun i => var i.succ) b0) *
                  (staircase (Syn.subst (fun i => var i.succ) (Syn.subst (fun i => var i.succ) Q)) (var 0) *
                    qBinom (Syn.subst (fun i => var i.succ) (Syn.subst (fun i => var i.succ) Q)) (Syn.subst (fun i => var i.succ) b0) (var 0)) :=
              hst_eq.eqTrans (mul_add _ _ _)
            have hpw_z : ∀ t, ZT.toZ Δk (ZT.ofNat (pw (Syn.subst (fun i => var i.succ) (Syn.subst (fun i => var i.succ) Q)) (Syn.subst (fun i => var i.succ) b0) * t)) =
                ZT.toZ Δk (ZT.ofNat (pw (Syn.subst (fun i => var i.succ) (Syn.subst (fun i => var i.succ) Q)) (Syn.subst (fun i => var i.succ) b0))) *
                  ZT.toZ Δk (ZT.ofNat t) := fun t => zt_toZ_ofNat_mul _ _
            rw [zt_toZ_ofNat_congr hst_split, zt_toZ_ofNat_add, hpw_z, hpw_z]
            show _ = ZT.toZ _ (((-sign (succ (var 0))) * _).subst _) + ZT.toZ _ (((-ZT.ofNat _) * _).subst _)
            simp only [ZT.subst_mul, ZT.subst_sub, ZT.subst_neg, ZT.subst_ofNat, subst_sign,
              PTm.subst_mul, PTm.subst_succ, subst_staircase, subst_qBinom, subst_pw_local,
              ZB.subst_val, subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one,
              ZT.toZ_mul, ZT.toZ_sub, ZT.toZ_neg]
            rw [primaryWeightSubspaceBody_at, subspaceMobiusBody_at,
              zt_toZ_ofNat_congr (congrMul (congrMul (.eqRefl _) (staircase_congr_local (fst_pair _ _) (.eqRefl _)))
                (qBinom_congr_local (fst_pair _ _) (snd_pair _ _) (.eqRefl _))),
              zt_toZ_ofNat_congr (congrAp2 powF (snd_pair _ _) (fst_pair _ _)),
              sign_succ]
            dsimp only [Δk]
            ring
        rw [hterm_step]
        ring
      have hmob0 := (subspace_mobius_sum (Q := sh Q) (b := b0) hq).andE₂.impE hb0
      rw [hstep, ZT.toZ_eq hmob0, zt_toZ_ofNat_zero]
      ring
  apply ZT.derive
  have hL : Γ ⊢[PRAAx] ZT.eq (primaryWeight Q b) (primaryWeight Q (succ (pred b))) := by
    apply ZT.derive
    simp only [primaryWeight, ZT.toZ_mul]
    have hp := congrPred hb_eq
    rw [zt_toZ_sign_congr hp,
      zt_toZ_ofNat_congr (by ipra_congr (qFactorial (var 0) (var 1) : PTm 2) with [.eqRefl Q, hp] using [subst_qFactorial])]
  have hR : ZT.toZ Γ (primaryWeightSubspaceSum Q b) =
      ZT.toZ Γ (primaryWeightSubspaceSum Q (succ (pred b))) := by
    rw [primaryWeightSubspaceSum, primaryWeightSubspaceSum,
      ZB.toZ_sum_bound_congr primaryWeightSubspaceBody (congrSucc hb_eq)]
    exact ZB.toZ_sum_congr _ _ _ _ _ (by
      ipra_enter [_hj] with [hb_eq] using [ZT.subst_eq, ZB.subst_val, subst_pairT]
      exact ZT.derive (ZB.toZ_val_congr primaryWeightSubspaceBody (.eqRefl _)
        (congrPairT (.eqRefl _) hb_eq)))
  rw [ZT.toZ_eq hL, ZT.toZ_eq (hall (pred b)), ← hR]

/-- **Cleared primary-norm identity** (`single_place_packets.md`, line 112):
for `Q ≥ 2` and `r ≥ 1`,
`(-1)^{r - 1} · r · Q^{r(r-1)/2} · a_r · (Q^r - 1) = r · |GL_r(𝔽_Q)|`. -/
theorem primary_norm_cleared_identity {Q r : PTm n}
    (_hq : Γ ⊢[PRAAx] le two Q) (hr : Γ ⊢[PRAAx] le one r) :
    Γ ⊢[PRAAx] ZT.eq
      (sign (pred r) * ZT.ofNat (r * staircase Q r) * primaryWeight Q r *
        ZT.ofNat (monus (pw Q r) one))
      (ZT.ofNat (r * glOrder Q r)) := by
  apply ZT.derive
  simp only [primaryWeight, glOrder, ZT.toZ_mul]
  have hs := ZT.toZ_eq (sign_sq (Γ := Γ) (pred r))
  rw [ZT.toZ_mul, zt_toZ_ofNat_one] at hs
  rw [zt_toZ_ofNat_congr (show Γ ⊢[PRAAx] r * (staircase Q r * qFactorial Q r) ≐
      r * staircase Q r * (qFactorial Q (pred r) * monus (pw Q r) one) from
    (congrMul (.eqRefl r) (congrMul (.eqRefl (staircase Q r)) (qFactorial_last hr))).eqTrans (by ipra_ring))]
  simp only [zt_toZ_ofNat_mul]
  linear_combination (ZT.toZ Γ (ZT.ofNat r) * ZT.toZ Γ (ZT.ofNat (staircase Q r)) *
    ZT.toZ Γ (ZT.ofNat (qFactorial Q (pred r))) * ZT.toZ Γ (ZT.ofNat (monus (pw Q r) one))) * hs

/-! ## Axiom checks -/

#print axioms sign_add
#print axioms sign_sq
#print axioms zprod_zero
#print axioms zprod_succ
#print axioms zprod_ext
#print axioms zpow_zero
#print axioms zpow_succ
#print axioms qPochhammer_zero
#print axioms qPochhammer_succ
#print axioms cauchy_qBinom_theorem
#print axioms cauchy_qBinom_one
#print axioms qPochhammer_diag_zero
#print axioms subspace_mobius_sum
#print axioms qBinom_subset_identity
#print axioms subspace_mobius_orthogonality_left
#print axioms subspace_mobius_orthogonality_right
#print axioms subspace_mobius_inversion_forward
#print axioms subspace_mobius_inversion_backward
#print axioms qVandermonde
#print axioms primaryWeight_one
#print axioms primaryWeight_succ
#print axioms primaryWeight_eq_qPochhammer
#print axioms primaryWeight_subspace_sum
#print axioms primary_norm_cleared_identity

end LeanProofs.IPRA.Combinatorics.SubspaceMobius
