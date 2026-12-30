import IPRADerivations.Combinatorics.FlagGridSplitting
import IPRADerivations.Combinatorics.SignedReindex
import IPRADerivations.Foundations.SignedSumLemmas
import IPRADerivations.Foundations.BoundedInduction
import IPRADerivations.Core.BlockSum
import IPRADerivations.Core.SumTactics
import IPRADerivations.Core.ProdLemmas

/-! # Multi-orbit Bruhat flag pairing, Levi block factorization, order averaging, and grouped packets in iPRA

Pure `Combinatorics/` module (zero direct `Analysis/`, `AnalyticNumberTheory/`, or `GRH/` imports;
zero transitive `GRH/` imports; zero `sorryAx`; standard Lean axioms only) formalizing the
multi-orbit Bruhat flag pairing, product-box / Levi block factorization, `s!`-order averaging,
Galois unit-action invariance, and orthogonal grouped-packet Gram readout from
`pra/docs/reports/grh_ipra_proof/single_place_packets.md` (§"Squarefree labels by pairs of flags"
& §"Rational arithmetic for the packets", lines 153–218):

1. **Section 1 — Flattened signed product boxes, unipotent factoring, and Levi block factorization** (6 theorems):
   - `flatZB_val`
   - `flatZB_sum_eq_rows`
   - `flatZB_sum_zero_of_row_vanish`
   - `flatZB_sum_const_left`
   - `zb_sum_mul_split`
   - `iterated_product_box_factor`
2. **Section 2 — Orbit-stabilizer cleared pairing & multi-orbit Bruhat collapse** (4 theorems):
   - `orbit_partition_sum_eq`
   - `orbit_stabilizer_cleared_pairing`
   - `flag_pairing_zero_of_all_orbits_vanish`
   - `flag_pairing_unique_matched_orbit`
3. **Section 3 — Order-averaged flag functions (`s!`-averaging) & permutation / unit-action invariance** (4 theorems):
   - `orderAvg_identity_value`
   - `orderAvg_bijection_invariant`
   - `orderAvg_cleared_gram`
   - `packet_unit_action_invariant`
4. **Section 4 — Orthogonal packet linear combinations, exact Gram matrix & grouped identity mass** (4 theorems):
   - `packet_bilinear_gram_expansion`
   - `disjoint_packets_orthogonal`
   - `orthonormal_packet_sq_norm`
   - `grouped_packet_identity_and_norm`
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.Combinatorics.FlagPairingAndOrderAveraging

open_ipra
open LeanProofs.IPRA.Combinatorics.SubspaceMobius
  (zprod subst_zprod zprod_zero zprod_succ)
open LeanProofs.IPRA.Combinatorics.FiniteRetraction
  (embeds subst_embeds signed_sum)
open LeanProofs.IPRA.Combinatorics.FlagGridSplitting
  (bruhat_sum_zero_of_all_vanish bruhat_sum_collapse_to_unique_cell)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Private substitution and integer-bridge helpers -/

private theorem subst_one_local {k r : ℕ} (σ : Fin k → PTm r) :
    Syn.subst σ (one : PTm k) = one := by
  simp only [one, PTm.subst_succ, PTm.subst_zero]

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

private theorem zt_toZ_ofNat_eq {m : ℕ} {Δ : List (Fm PTm m)} {a b : PTm m}
    (h : Δ ⊢[PRAAx] a ≐ b) :
    ZT.toZ Δ (ZT.ofNat a) = ZT.toZ Δ (ZT.ofNat b) := by
  simp only [ZT.ofNat, ZT.toZ, LeanProofs.IPRA.Q.mk_zero, map_zero, sub_zero]
  exact natEq h

private theorem zb_mk_val {m : ℕ} (p q : PTm 2) (i x : PTm m) :
    (⟨p, q⟩ : ZB).val i x = ⟨inst2 p i x, inst2 q i x⟩ := rfl

private theorem zb3_mk_val {m : ℕ} (p q : PTm 3) (i j x : PTm m) :
    (⟨p, q⟩ : ZB3).val i j x = ⟨inst3 p i j x, inst3 q i j x⟩ := rfl

private theorem vec3_two {α : Type*} (a b c : α) :
    (![a, b, c] : Fin 3 → α) 2 = c := rfl

private theorem subst_var_shift_succ {m : ℕ} (t : PTm m) (u : PTm (m + 1)) :
    Syn.subst (Syn.inst u) (Syn.subst (Syn.up (fun i => var i.succ)) (Syn.subst (fun i => var i.succ) t)) =
      Syn.shift t := by
  rw [Syn.subst_subst, Syn.subst_subst]
  simp only [Syn.shift]
  congr 1

private theorem shift_shift_term {m : ℕ} (t : PTm m) :
    Syn.shift (Syn.shift t) = Syn.subst (fun i => var i.succ.succ) t := by
  simp only [Syn.shift, Syn.subst_subst]
  congr 1

private theorem sum_const_one (N x : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF (one : PTm 2)) N x ≐ N := by
  ipra_induct N using [subst_ap2]
  · exact sum_zero (one : PTm 2) x
  · ipra_step [ih] using [subst_ap2]
    ipra_scope k sh Δ shifting [x]
    have h1 : Δ ⊢[PRAAx] inst2 (one : PTm 2) k x' ≐ one := by
      have : inst2 (one : PTm 2) k x' = one := by
        simp only [inst2, one, PTm.subst_succ, PTm.subst_zero]
      rw [this]
      exact .eqRefl one
    have hadd1 : Δ ⊢[PRAAx] k + one ≐ succ k :=
      (add_succ k zero).eqTrans (congrSucc (add_zero k))
    exact (sum_succ (one : PTm 2) k x').eqTrans ((congrAdd ih h1).eqTrans hadd1)

/-! ## Helper signed bodies -/

/-- Pointwise product of two signed bodies sharing index `i` and parameter `pairT x y`. -/
def pairProdZB (f g : ZB) : ZB :=
  ⟨addBody (fstB f.pos * sndB g.pos) (fstB f.neg * sndB g.neg),
   addBody (fstB f.pos * sndB g.neg) (fstB f.neg * sndB g.pos)⟩

theorem pairProdZB_val (f g : ZB) (i x y : PTm n) :
    Γ ⊢[PRAAx] ZT.eq ((pairProdZB f g).val i (pairT x y)) (f.val i x * g.val i y) := by
  have hp : Γ ⊢[PRAAx] inst2 (pairProdZB f g).pos i (pairT x y) ≐
      inst2 f.pos i x * inst2 g.pos i y + inst2 f.neg i x * inst2 g.neg i y := by
    dsimp only [pairProdZB]
    rw [inst2_addBody, SumTactics.inst2_mul, SumTactics.inst2_mul,
      inst2_fstB, inst2_sndB, inst2_fstB, inst2_sndB]
    exact congrAdd
      (congrMul (congrInst2 f.pos (.eqRefl i) (fst_pair x y))
        (congrInst2 g.pos (.eqRefl i) (snd_pair x y)))
      (congrMul (congrInst2 f.neg (.eqRefl i) (fst_pair x y))
        (congrInst2 g.neg (.eqRefl i) (snd_pair x y)))
  have hn : Γ ⊢[PRAAx] inst2 (pairProdZB f g).neg i (pairT x y) ≐
      inst2 f.pos i x * inst2 g.neg i y + inst2 f.neg i x * inst2 g.pos i y := by
    dsimp only [pairProdZB]
    rw [inst2_addBody, SumTactics.inst2_mul, SumTactics.inst2_mul,
      inst2_fstB, inst2_sndB, inst2_fstB, inst2_sndB]
    exact congrAdd
      (congrMul (congrInst2 f.pos (.eqRefl i) (fst_pair x y))
        (congrInst2 g.neg (.eqRefl i) (snd_pair x y)))
      (congrMul (congrInst2 f.neg (.eqRefl i) (fst_pair x y))
        (congrInst2 g.pos (.eqRefl i) (snd_pair x y)))
  exact ZT.eq_of_parts hp hn

/-- Natural-weighted signed body `(i, pairT x y) ↦ w(i, x) * f(i, y)`. -/
def natWeightZB (w : PTm 2) (f : ZB) : ZB :=
  ⟨fstB w * sndB f.pos, fstB w * sndB f.neg⟩

theorem natWeightZB_val (w : PTm 2) (f : ZB) (i x y : PTm n) :
    Γ ⊢[PRAAx] ZT.eq ((natWeightZB w f).val i (pairT x y)) (ZT.ofNat (inst2 w i x) * f.val i y) := by
  have hp : Γ ⊢[PRAAx] inst2 (natWeightZB w f).pos i (pairT x y) ≐
      inst2 w i x * inst2 f.pos i y + zero * inst2 f.neg i y := by
    dsimp only [natWeightZB]
    rw [SumTactics.inst2_mul, inst2_fstB, inst2_sndB]
    refine (congrMul (congrInst2 w (.eqRefl i) (fst_pair x y))
      (congrInst2 f.pos (.eqRefl i) (snd_pair x y))).eqTrans ?_
    exact ((congrAdd (.eqRefl _) (zero_mul _)).eqTrans (add_zero _)).eqSymm
  have hn : Γ ⊢[PRAAx] inst2 (natWeightZB w f).neg i (pairT x y) ≐
      inst2 w i x * inst2 f.neg i y + zero * inst2 f.pos i y := by
    dsimp only [natWeightZB]
    rw [SumTactics.inst2_mul, inst2_fstB, inst2_sndB]
    refine (congrMul (congrInst2 w (.eqRefl i) (fst_pair x y))
      (congrInst2 f.neg (.eqRefl i) (snd_pair x y))).eqTrans ?_
    exact ((congrAdd (.eqRefl _) (zero_mul _)).eqTrans (add_zero _)).eqSymm
  exact ZT.eq_of_parts hp hn

/-- Constant signed body equal to `1` everywhere. -/
def constOneZB : ZB := ZB.ofNat one

theorem constOneZB_val (i x : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (constOneZB.val i x) (ZT.ofNat one) := by
  apply ZT.derive
  have hp : inst2 (one : PTm 2) i x = one := by
    simp only [inst2, one, PTm.subst_succ, PTm.subst_zero]
  have hn : inst2 (zero : PTm 2) i x = zero := by
    simp only [inst2, PTm.subst_zero]
  simp only [constOneZB, ZB.ofNat, ZB.toZ_val, hp, hn]
  simp only [ZT.ofNat, ZT.toZ]

theorem zb_sum_const (b : ZB) (K : ZT n) (N x : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      ZT.eq (b.val (var 0) (Syn.shift x)) (K.subst (fun i => var i.succ)))) :
    Γ ⊢[PRAAx] ZT.eq (b.sum N x) (ZT.ofNat N * K) := by
  have hs := ZB.toZ_sum_scale (Γ := Γ) b constOneZB K N x zero ?_
  · apply ZT.derive
    rw [hs, ZT.toZ_mul]
    have h1 : ZT.toZ Γ (constOneZB.sum N zero) = ZT.toZ Γ (ZT.ofNat N) := by
      rw [constOneZB, ZB.toZ_sum_ofNat, ZT.ofNat, ZT.toZ]
      simp only [LeanProofs.IPRA.Q.mk_zero, map_zero, sub_zero]
      exact natEq (sum_const_one N zero)
    rw [h1]
    ring
  · ipra_enter [hi] using [ZB.subst_val, ZT.subst_mul]
    let S (v : PTm n) := Syn.subst (fun i => var i.succ) v
    let Δ := lt (var 0) (S N) :: Γ.map Fm.shift
    have ho : Δ ⊢[PRAAx] lt (var 0) (S N) ⟶
        ZT.eq (b.val (var 0) (S x)) (K.subst (fun i => var i.succ)) := by
      simpa only [S, Syn.shift, Fm.subst_imp, subst_lt, ZT.subst_eq, ZB.subst_val,
        Syn.subst_var, Syn.inst_zero, subst_var_shift_succ] using h.allOpen.wk
    have hb := ho.impE hi
    have hc := constOneZB_val (Γ := Δ) (var 0) zero
    apply ZT.derive
    rw [ZT.toZ_eq hb, ZT.toZ_mul, ZT.toZ_eq hc, zt_toZ_ofNat_one]
    ring

/-- Outer-product signed body `(u, v, pairT x y) ↦ f(u, x) * g(v, y)`. -/
def prodBoxZB (f g : ZB) : ZB3 :=
  let uVal (p : PTm 2) : PTm 3 := inst2 p (var 0) (fstT (var 2))
  let vVal (q : PTm 2) : PTm 3 := inst2 q (var 1) (sndT (var 2))
  ⟨uVal f.pos * vVal g.pos + uVal f.neg * vVal g.neg,
   uVal f.pos * vVal g.neg + uVal f.neg * vVal g.pos⟩

private theorem prodBox_part_at (p q : PTm 2) (u v x y : PTm n) :
    Γ ⊢[PRAAx] inst3 (inst2 p (var 0) (fstT (var 2)) * inst2 q (var 1) (sndT (var 2)))
      u v (pairT x y) ≐ inst2 p u x * inst2 q v y := by
  change Γ ⊢[PRAAx] Syn.subst ![u, v, pairT x y]
    (inst2 p (var 0) (fstT (var 2)) * inst2 q (var 1) (sndT (var 2))) ≐ _
  simp only [PTm.subst_mul, subst_inst2, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, vec3_two]
  exact congrMul (congrInst2 p (.eqRefl u) (fst_pair x y))
    (congrInst2 q (.eqRefl v) (snd_pair x y))

theorem prodBoxZB_val (f g : ZB) (u v x y : PTm n) :
    Γ ⊢[PRAAx] ZT.eq ((prodBoxZB f g).val u v (pairT x y)) (f.val u x * g.val v y) := by
  have part (p₁ q₁ p₂ q₂ : PTm 2) :
      Γ ⊢[PRAAx] inst3 (inst2 p₁ (var 0) (fstT (var 2)) * inst2 q₁ (var 1) (sndT (var 2)) +
        inst2 p₂ (var 0) (fstT (var 2)) * inst2 q₂ (var 1) (sndT (var 2))) u v (pairT x y) ≐
        inst2 p₁ u x * inst2 q₁ v y + inst2 p₂ u x * inst2 q₂ v y := by
    have e : inst3 (inst2 p₁ (var 0) (fstT (var 2)) * inst2 q₁ (var 1) (sndT (var 2)) +
        inst2 p₂ (var 0) (fstT (var 2)) * inst2 q₂ (var 1) (sndT (var 2))) u v (pairT x y) =
      inst3 (inst2 p₁ (var 0) (fstT (var 2)) * inst2 q₁ (var 1) (sndT (var 2))) u v (pairT x y) +
      inst3 (inst2 p₂ (var 0) (fstT (var 2)) * inst2 q₂ (var 1) (sndT (var 2))) u v (pairT x y) := by
      simp only [inst3, PTm.subst_add]
    rw [e]
    exact congrAdd (prodBox_part_at p₁ q₁ u v x y) (prodBox_part_at p₂ q₂ u v x y)
  exact ZT.eq_of_parts (part f.pos g.pos f.neg g.neg) (part f.pos g.neg f.neg g.pos)

/-! ## Section 1: Flattened signed product boxes, unipotent factoring, and Levi block factorization -/

/-- Flatten a two-index signed body `a(u, v, x)` along `(k, pairT V x) ↦ a(k / V, k % V, x)`. -/
def flatZB (a : ZB3) : ZB :=
  ⟨BlockSum.flatB a.pos, BlockSum.flatB a.neg⟩

/-- Evaluation of `flatZB a` at flat index `k` and modulus `V`. -/
theorem flatZB_val (a : ZB3) (k V x : PTm n) :
    Γ ⊢[PRAAx] ZT.eq ((flatZB a).val k (pairT V x)) (a.val (quo k V) (rem k V) x) :=
  ZT.eq_of_parts (BlockSum.flat_at a.pos k V x) (BlockSum.flat_at a.neg k V x)

/-- Flattening a signed double sum on `U * V` (`1 ≤ V`) agrees with summing the rows. -/
theorem flatZB_sum_eq_rows (a : ZB3) {U V x : PTm n} (hV : Γ ⊢[PRAAx] le one V) :
    Γ ⊢[PRAAx] ZT.eq ((flatZB a).sum (U * V) (pairT V x)) (a.rows.sum U (pairT V x)) := by
  have hVp := Common.pos_of_one_le hV
  exact ZT.eq_of_parts (BlockSum.flatten a.pos hVp) (BlockSum.flatten a.neg hVp)

/-- Named predicate: every row sum `∑_{v < V} a(u, v, x)` for `u < U` vanishes. -/
def isRowSumZero (a : ZB3) (U V x : PTm n) : Fm PTm n :=
  Fm.all (lt (var 0) (Syn.shift U) ⟶
    ZT.eq (a.rowBody.sum (Syn.shift V) (pairT (var 0) (Syn.shift x))) (ZT.ofNat zero))

theorem subst_isRowSumZero {k r : ℕ} (σ : Fin k → PTm r) (a : ZB3) (U V x : PTm k) :
    (isRowSumZero a U V x).subst σ =
      isRowSumZero a (Syn.subst σ U) (Syn.subst σ V) (Syn.subst σ x) := by
  simp only [isRowSumZero, Fm.subst_all, Fm.subst_imp, subst_lt, ZT.subst_eq,
    ZB.subst_sum, subst_pairT, ZT.subst_ofNat, Syn.subst_var, Syn.up_zero,
    PTm.subst_zero, Syn.shift, Syn.subst_subst]
  rfl

theorem isRowSumZero_at {a : ZB3} {U V x u : PTm n}
    (h : Γ ⊢[PRAAx] isRowSumZero a U V x) (hu : Γ ⊢[PRAAx] lt u U) :
    Γ ⊢[PRAAx] ZT.eq (a.rowBody.sum V (pairT u x)) (ZT.ofNat zero) := by
  have h0 : Γ ⊢[PRAAx] lt u U ⟶ ZT.eq (a.rowBody.sum V (pairT u x)) (ZT.ofNat zero) := by
    simpa only [isRowSumZero, Fm.subst_imp, subst_lt, ZT.subst_eq, ZB.subst_sum,
      subst_pairT, ZT.subst_ofNat, Syn.subst_var, Syn.inst_zero, PTm.subst_zero,
      Syn.subst_inst_shift] using Prf.allE u h
  exact h0.impE hu

/-- Strict-block annihilation on a product box: if every row sum vanishes, the flat sum is `0`. -/
theorem flatZB_sum_zero_of_row_vanish (a : ZB3) {U V x : PTm n}
    (hV : Γ ⊢[PRAAx] le one V) (hrow : Γ ⊢[PRAAx] isRowSumZero a U V x) :
    Γ ⊢[PRAAx] ZT.eq ((flatZB a).sum (U * V) (pairT V x)) (ZT.ofNat zero) := by
  have hflat := flatZB_sum_eq_rows a (U := U) (x := x) hV
  apply ZT.derive
  rw [ZT.toZ_eq hflat, zt_toZ_ofNat_zero]
  refine ZB.toZ_sum_zero_of_all a.rows U (pairT V x) ?_
  ipra_enter [hu] with [hrow] using [ZB.subst_val, subst_pairT, subst_isRowSumZero]
  let S (v : PTm n) := Syn.subst (fun i => var i.succ) v
  let Δ := lt (var 0) (S U) :: Γ.map Fm.shift
  have hrv := a.rows_val (Γ := Δ) (var 0) (S V) (S x)
  have hz := isRowSumZero_at hrow hu
  apply ZT.derive
  rw [ZT.toZ_eq hrv, ZT.toZ_eq hz]

private theorem subst_up_shift_fun {k r : ℕ} (σ : Fin k → PTm r) :
    (fun i => Syn.up σ i.succ) = (fun i => Syn.subst (fun j => var j.succ) (σ i)) := rfl

private theorem subst_up2_shift2_fun {k r : ℕ} (σ : Fin k → PTm r) :
    (fun i => Syn.up (Syn.up σ) i.succ.succ) =
      (fun i => Syn.subst (fun j => var j.succ.succ) (σ i)) := by
  funext i
  simp only [Syn.up, Fin.cases_succ, Syn.shift, Syn.subst_subst]
  rfl

private theorem subst_up2_one {k r : ℕ} (σ : Fin k → PTm r) :
    Syn.up (Syn.up σ) (1 : Fin (k + 2)) = (var 1 : PTm (r + 2)) := rfl

private theorem up_inst_one {m : ℕ} (u : PTm m) :
    Syn.up (Syn.inst u) (1 : Fin (m + 2)) = Syn.shift u := rfl

private theorem subst_up_inst_shift2' {m : ℕ} (u t : PTm m) :
    Syn.subst (fun i => Syn.up (Syn.inst u) i.succ.succ) t =
      Syn.subst (fun i => var i.succ) t := by
  congr 1

private theorem subst_inst_var_succ {m : ℕ} (u t : PTm m) :
    Syn.subst (fun i => Syn.inst u i.succ) t = t := by
  simp only [Syn.inst_succ, Syn.subst_id]

/-- Named predicate: `a(u, v, x) = b(v, y)` independently of `u < U` for all `v < V`. -/
def isLeftIndep (a : ZB3) (b : ZB) (U V x y : PTm n) : Fm PTm n :=
  Fm.all (lt (var 0) (Syn.shift U) ⟶
    Fm.all (lt (var 0) (Syn.shift (Syn.shift V)) ⟶
      ZT.eq (a.val (var 1) (var 0) (Syn.shift (Syn.shift x)))
        (b.val (var 0) (Syn.shift (Syn.shift y)))))

theorem subst_isLeftIndep {k r : ℕ} (σ : Fin k → PTm r) (a : ZB3) (b : ZB) (U V x y : PTm k) :
    (isLeftIndep a b U V x y).subst σ =
      isLeftIndep a b (Syn.subst σ U) (Syn.subst σ V) (Syn.subst σ x) (Syn.subst σ y) := by
  simp only [isLeftIndep, Fm.subst_all, Fm.subst_imp, subst_lt, ZT.subst_eq,
    ZB.val, ZB3.val, ZT.subst, subst_inst2, subst_inst3, Syn.subst_var, Syn.up_zero,
    subst_up2_one, Syn.shift, Syn.subst_subst, subst_up_shift_fun, subst_up2_shift2_fun]

theorem isLeftIndep_at {a : ZB3} {b : ZB} {U V x y u v : PTm n}
    (h : Γ ⊢[PRAAx] isLeftIndep a b U V x y) (hu : Γ ⊢[PRAAx] lt u U) (hv : Γ ⊢[PRAAx] lt v V) :
    Γ ⊢[PRAAx] ZT.eq (a.val u v x) (b.val v y) := by
  have h1 : Γ ⊢[PRAAx] lt u U ⟶
      Fm.all (lt (var 0) (Syn.subst (fun i => var i.succ) V) ⟶
        ZT.eq (a.val (Syn.subst (fun i => var i.succ) u) (var 0) (Syn.subst (fun i => var i.succ) x))
          (b.val (var 0) (Syn.subst (fun i => var i.succ) y))) := by
    have e := Prf.allE u h
    simp only [Fm.subst_imp, Fm.subst_all, subst_lt, ZT.subst_eq,
      ZB.val, ZB3.val, ZT.subst, subst_inst2, subst_inst3, Syn.subst_var, Syn.up_zero,
      up_inst_one, Syn.inst_zero, Syn.shift, Syn.subst_subst, subst_inst_var_succ,
      subst_up_inst_shift2'] at e
    exact e
  have h2 := h1.impE hu
  have h3 : Γ ⊢[PRAAx] lt v V ⟶ ZT.eq (a.val u v x) (b.val v y) := by
    have e := Prf.allE v h2
    simp only [Fm.subst_imp, subst_lt, ZT.subst_eq, ZB.val, ZB3.val, ZT.subst,
      subst_inst2, subst_inst3, Syn.subst_var, Syn.inst_zero, Syn.subst_subst,
      subst_inst_var_succ] at e
    exact e
  exact h3.impE hv

/-- Unipotent / fiber-constant factoring: if `a(u, v, x) = b(v, y)` for all `u < U, v < V`,
the flat sum over `U * V` equals `U * ∑_{v < V} b(v, y)`. -/
theorem flatZB_sum_const_left (a : ZB3) (b : ZB) {U V x y : PTm n}
    (hV : Γ ⊢[PRAAx] le one V) (hind : Γ ⊢[PRAAx] isLeftIndep a b U V x y) :
    Γ ⊢[PRAAx] ZT.eq ((flatZB a).sum (U * V) (pairT V x)) (ZT.ofNat U * b.sum V y) := by
  have hflat := flatZB_sum_eq_rows a (U := U) (x := x) hV
  have hconst := zb_sum_const (Γ := Γ) a.rows (b.sum V y) U (pairT V x) ?_
  · apply ZT.derive
    rw [ZT.toZ_eq hflat, ZT.toZ_eq hconst]
  · ipra_enter [hu] with [hind] using [ZB.subst_val, subst_pairT, ZB.subst_sum, subst_isLeftIndep]
    let S (v : PTm n) := Syn.subst (fun i => var i.succ) v
    let Δ := lt (var 0) (S U) :: Γ.map Fm.shift
    have hrv := a.rows_val (Γ := Δ) (var 0) (S V) (S x)
    have hsc : ZT.toZ Δ (a.rowBody.sum (S V) (pairT (var 0) (S x))) =
        ZT.toZ Δ (b.sum (S V) (S y)) := by
      refine ZB.toZ_sum_congr a.rowBody b (pairT (var 0) (S x)) (S y) (S V) ?_
      ipra_enter [hv] with [hu, hind] using [ZB.subst_val, subst_pairT, subst_isLeftIndep]
      let S2 (v : PTm (n + 1)) := Syn.subst (fun i => var i.succ) v
      let Δ2 := lt (var 0) (S2 (S V)) :: Δ.map Fm.shift
      have hrb := a.rowBody_val (Γ := Δ2) (var 1) (var 0) (S2 (S x))
      have hi := isLeftIndep_at hind hu hv
      apply ZT.derive
      rw [ZT.toZ_eq hrb, ZT.toZ_eq hi]
    apply ZT.derive
    rw [ZT.toZ_eq hrv, hsc]

/-- Product factorization on a flattened rectangle:
`∑_{k < U * V} f(k / V, x) * g(k % V, y) = (∑_{u < U} f(u, x)) * (∑_{v < V} g(v, y))`. -/
theorem zb_sum_mul_split (f g : ZB) {U V x y : PTm n} (hV : Γ ⊢[PRAAx] le one V) :
    Γ ⊢[PRAAx] ZT.eq ((flatZB (prodBoxZB f g)).sum (U * V) (pairT V (pairT x y)))
      (f.sum U x * g.sum V y) := by
  have hflat := flatZB_sum_eq_rows (prodBoxZB f g) (U := U) (x := pairT x y) hV
  have hscale := ZB.toZ_sum_scale (Γ := Γ) (prodBoxZB f g).rows f (g.sum V y) U
    (pairT V (pairT x y)) x ?_
  · apply ZT.derive
    rw [ZT.toZ_eq hflat, hscale, ZT.toZ_mul]
    ring
  · ipra_enter [hu] using [ZB.subst_val, subst_pairT, ZT.subst_mul, ZB.subst_sum]
    let S (v : PTm n) := Syn.subst (fun i => var i.succ) v
    let Δ := lt (var 0) (S U) :: Γ.map Fm.shift
    have hrv := (prodBoxZB f g).rows_val (Γ := Δ) (var 0) (S V) (pairT (S x) (S y))
    have hin := ZB.toZ_sum_scale (Γ := Δ) (prodBoxZB f g).rowBody g (f.val (var 0) (S x))
      (S V) (pairT (var 0) (pairT (S x) (S y))) (S y) ?_
    · apply ZT.derive
      rw [ZT.toZ_eq hrv, hin]
      simp only [S]
      rw [ZT.toZ_mul]
      ring
    · ipra_enter [_hv] using [ZB.subst_val, subst_pairT, ZT.subst_mul]
      let S2 (v : PTm (n + 1)) := Syn.subst (fun i => var i.succ) v
      let Δ2 := lt (var 0) (S2 (S V)) :: Δ.map Fm.shift
      have hrb := (prodBoxZB f g).rowBody_val (Γ := Δ2)
        (var 1) (var 0) (pairT (S2 (S x)) (S2 (S y)))
      have hp := prodBoxZB_val (Γ := Δ2) f g
        (var 1) (var 0) (S2 (S x)) (S2 (S y))
      apply ZT.derive
      rw [ZT.toZ_eq hrb, ZT.toZ_eq hp]

/-- Signed block-sum body `(r, pairT z y) ↦ ∑_{v < M(r, z)} F(r, v, y)`. -/
def blockSumZB (F : ZB3) (M : PTm 2) : ZB :=
  ⟨ap2 (sumF (rowB F.pos)) (inst2 M (var 0) (fstT (var 1))) (pairT (var 0) (sndT (var 1))),
   ap2 (sumF (rowB F.neg)) (inst2 M (var 0) (fstT (var 1))) (pairT (var 0) (sndT (var 1)))⟩

theorem blockSumZB_val (F : ZB3) (M : PTm 2) (r z y : PTm n) :
    Γ ⊢[PRAAx] ZT.eq ((blockSumZB F M).val r (pairT z y))
      (F.rowBody.sum (inst2 M r z) (pairT r y)) := by
  have part (p : PTm 3) :
      Γ ⊢[PRAAx] inst2 (ap2 (sumF (rowB p)) (inst2 M (var 0) (fstT (var 1)))
        (pairT (var 0) (sndT (var 1)))) r (pairT z y) ≐
        ap2 (sumF (rowB p)) (inst2 M r z) (pairT r y) := by
    change Γ ⊢[PRAAx] Syn.subst ![r, pairT z y]
      (ap2 (sumF (rowB p)) (inst2 M (var 0) (fstT (var 1)))
        (pairT (var 0) (sndT (var 1)))) ≐ _
    simp only [subst_ap2, subst_inst2, subst_pairT, subst_fstT, subst_sndT,
      Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact congrAp2 (sumF (rowB p)) (congrInst2 M (.eqRefl r) (fst_pair z y))
      (congrPairT (.eqRefl r) (snd_pair z y))
  exact ZT.eq_of_parts (part F.pos) (part F.neg)

/-- Helper body fixing row index `r` inside a `ZB3` as a `ZB` with parameter `pairT r x`. -/
def sliceRowZB (S : ZB3) : ZB := S.rowBody

/-- Named predicate: block-wise product recursion for an iterated product box over `s` blocks. -/
def isBlockProdStep (S F : ZB3) (M : PTm 2) (s z x y : PTm n) : Fm PTm n :=
  Fm.all (lt (var 0) (Syn.shift s) ⟶
    le one (inst2 M (var 0) (Syn.shift z)) ⋏
      Fm.all (lt (var 0)
        (ap2 (prodF M) (var 1) (Syn.shift (Syn.shift z)) *
          inst2 M (var 1) (Syn.shift (Syn.shift z))) ⟶
        ZT.eq (S.val (succ (var 1)) (var 0) (Syn.shift (Syn.shift x)))
          (S.val (var 1) (quo (var 0) (inst2 M (var 1) (Syn.shift (Syn.shift z))))
            (Syn.shift (Syn.shift x)) *
           F.val (var 1) (rem (var 0) (inst2 M (var 1) (Syn.shift (Syn.shift z))))
            (Syn.shift (Syn.shift y)))))

theorem subst_isBlockProdStep {k r : ℕ} (σ : Fin k → PTm r)
    (S F : ZB3) (M : PTm 2) (s z x y : PTm k) :
    (isBlockProdStep S F M s z x y).subst σ =
      isBlockProdStep S F M (Syn.subst σ s) (Syn.subst σ z) (Syn.subst σ x) (Syn.subst σ y) := by
  simp only [isBlockProdStep, Fm.subst_all, Fm.subst_imp, Fm.subst_and, subst_lt, subst_le,
    ZT.subst_eq, ZT.subst_mul, subst_ap2, subst_inst2, PTm.subst_mul, PTm.subst_succ,
    PTm.subst_zero, quo, rem, subst_up2_one,
    Syn.subst_var, Syn.up_zero, Syn.shift, Syn.subst_subst, subst_up_shift_fun, subst_up2_shift2_fun]
  simp only [ZB3.val, ZT.subst, subst_inst3, subst_ap2, subst_inst2, PTm.subst_succ,
    Syn.subst_var, Syn.up_zero, subst_up2_one, Syn.subst_subst, subst_up2_shift2_fun]

theorem isBlockProdStep_pos {S F : ZB3} {M : PTm 2} {s z x y r : PTm n}
    (h : Γ ⊢[PRAAx] isBlockProdStep S F M s z x y) (hr : Γ ⊢[PRAAx] lt r s) :
    Γ ⊢[PRAAx] le one (inst2 M r z) := by
  have h1 : Γ ⊢[PRAAx] lt r s ⟶ le one (inst2 M r z) ⋏
      Fm.all (lt (var 0) (ap2 (prodF M) (Syn.subst (fun i => var i.succ) r) (Syn.subst (fun i => var i.succ) z) *
        inst2 M (Syn.subst (fun i => var i.succ) r) (Syn.subst (fun i => var i.succ) z)) ⟶
        ZT.eq (S.val (succ (Syn.subst (fun i => var i.succ) r)) (var 0) (Syn.subst (fun i => var i.succ) x))
          (S.val (Syn.subst (fun i => var i.succ) r)
            (quo (var 0) (inst2 M (Syn.subst (fun i => var i.succ) r) (Syn.subst (fun i => var i.succ) z)))
            (Syn.subst (fun i => var i.succ) x) *
           F.val (Syn.subst (fun i => var i.succ) r)
            (rem (var 0) (inst2 M (Syn.subst (fun i => var i.succ) r) (Syn.subst (fun i => var i.succ) z)))
            (Syn.subst (fun i => var i.succ) y))) := by
    have e := Prf.allE r h
    simp only [Fm.subst_imp, Fm.subst_and, Fm.subst_all, subst_lt, subst_le,
      ZT.subst_eq, ZT.subst_mul, subst_ap2, subst_inst2, PTm.subst_mul, PTm.subst_succ,
      PTm.subst_zero, quo, rem, up_inst_one,
      Syn.subst_var, Syn.up_zero, Syn.inst_zero, Syn.shift, Syn.subst_subst,
      subst_inst_var_succ, subst_up_inst_shift2'] at e
    simp only [ZB3.val, ZT.subst, subst_inst3, subst_ap2, subst_inst2, PTm.subst_succ,
      Syn.subst_var, Syn.up_zero, up_inst_one, Syn.shift, Syn.subst_subst,
      subst_up_inst_shift2'] at e
    exact e
  exact (h1.impE hr).andE₁

theorem isBlockProdStep_eq {S F : ZB3} {M : PTm 2} {s z x y r w : PTm n}
    (h : Γ ⊢[PRAAx] isBlockProdStep S F M s z x y) (hr : Γ ⊢[PRAAx] lt r s)
    (hw : Γ ⊢[PRAAx] lt w (ap2 (prodF M) r z * inst2 M r z)) :
    Γ ⊢[PRAAx] ZT.eq (S.val (succ r) w x)
      (S.val r (quo w (inst2 M r z)) x * F.val r (rem w (inst2 M r z)) y) := by
  have h1 : Γ ⊢[PRAAx] lt r s ⟶ le one (inst2 M r z) ⋏
      Fm.all (lt (var 0) (ap2 (prodF M) (Syn.subst (fun i => var i.succ) r) (Syn.subst (fun i => var i.succ) z) *
        inst2 M (Syn.subst (fun i => var i.succ) r) (Syn.subst (fun i => var i.succ) z)) ⟶
        ZT.eq (S.val (succ (Syn.subst (fun i => var i.succ) r)) (var 0) (Syn.subst (fun i => var i.succ) x))
          (S.val (Syn.subst (fun i => var i.succ) r)
            (quo (var 0) (inst2 M (Syn.subst (fun i => var i.succ) r) (Syn.subst (fun i => var i.succ) z)))
            (Syn.subst (fun i => var i.succ) x) *
           F.val (Syn.subst (fun i => var i.succ) r)
            (rem (var 0) (inst2 M (Syn.subst (fun i => var i.succ) r) (Syn.subst (fun i => var i.succ) z)))
            (Syn.subst (fun i => var i.succ) y))) := by
    have e := Prf.allE r h
    simp only [Fm.subst_imp, Fm.subst_and, Fm.subst_all, subst_lt, subst_le,
      ZT.subst_eq, ZT.subst_mul, subst_ap2, subst_inst2, PTm.subst_mul, PTm.subst_succ,
      PTm.subst_zero, quo, rem, up_inst_one,
      Syn.subst_var, Syn.up_zero, Syn.inst_zero, Syn.shift, Syn.subst_subst,
      subst_inst_var_succ, subst_up_inst_shift2'] at e
    simp only [ZB3.val, ZT.subst, subst_inst3, subst_ap2, subst_inst2, PTm.subst_succ,
      Syn.subst_var, Syn.up_zero, up_inst_one, Syn.shift, Syn.subst_subst,
      subst_up_inst_shift2'] at e
    exact e
  have h2 := (h1.impE hr).andE₂
  have h3 : Γ ⊢[PRAAx] lt w (ap2 (prodF M) r z * inst2 M r z) ⟶
      ZT.eq (S.val (succ r) w x)
        (S.val r (quo w (inst2 M r z)) x * F.val r (rem w (inst2 M r z)) y) := by
    have e := Prf.allE w h2
    simp only [Fm.subst_imp, subst_lt, ZT.subst_eq, ZT.subst_mul, subst_ap2, subst_inst2,
      PTm.subst_mul, quo, rem,
      Syn.subst_var, Syn.inst_zero, Syn.subst_subst, subst_inst_var_succ] at e
    simp only [ZB3.val, ZT.subst, subst_inst3, subst_ap2, subst_inst2, PTm.subst_succ,
      Syn.subst_var, Syn.inst_zero, Syn.subst_subst, subst_inst_var_succ] at e
    exact e
  exact h3.impE hw

/-- **Levi / block-product box factorization**: summing an iterated block-multiplicative signed
body `S` over `∏_{r < s} M(r, z)` factors into `∏_{r < s} ∑_{v < M(r, z)} F(r, v, y)`. -/
theorem iterated_product_box_factor (S F : ZB3) (M : PTm 2) {s z x y : PTm n}
    (h0 : Γ ⊢[PRAAx] ZT.eq (S.val zero zero x) (ZT.ofNat one))
    (hstep : Γ ⊢[PRAAx] isBlockProdStep S F M s z x y) :
    Γ ⊢[PRAAx] ZT.eq (S.rowBody.sum (ap2 (prodF M) s z) (pairT s x))
      (zprod (blockSumZB F M) s (pairT z y)) := by
  have hall : ∀ (k : PTm n), Γ ⊢[PRAAx] le k s ⟶
      ZT.eq (S.rowBody.sum (ap2 (prodF M) k z) (pairT k x))
        (zprod (blockSumZB F M) k (pairT z y)) := by
    intro k
    ipra_induct k using [Fm.subst_imp, subst_le, ZT.subst_eq, ZB.subst_sum, subst_ap2,
      subst_pairT, subst_zprod]
    · refine .impI ?_
      let Δ0 := le zero s :: Γ
      have hp0 : Δ0 ⊢[PRAAx] ap2 (prodF M) zero z ≐ one := prod_zero M z
      have hrb := S.rowBody_val (Γ := Δ0) zero zero x
      have hz0 := zprod_zero (Γ := Δ0) (blockSumZB F M) (pairT z y)
      apply ZT.derive
      have hsz : ZT.toZ Δ0 (S.rowBody.sum (ap2 (prodF M) zero z) (pairT zero x)) =
          ZT.toZ Δ0 (S.rowBody.sum one (pairT zero x)) :=
        ZB.toZ_sum_bound_congr S.rowBody hp0 (pairT zero x)
      rw [hsz, ZB.toZ_sum_succ, ZB.toZ_sum_zero, _root_.zero_add,
        ZT.toZ_eq hrb, ZT.toZ_eq h0.wk, ZT.toZ_eq hz0]
    · ipra_step [ih] with [hstep]
        using [Fm.subst_imp, subst_le, ZT.subst_eq, ZB.subst_sum, subst_ap2,
          subst_pairT, subst_zprod, subst_isBlockProdStep]
      refine .impI ?_
      let s' : PTm (n + 1) := Syn.subst (fun i => var i.succ) s
      let z' : PTm (n + 1) := Syn.subst (fun i => var i.succ) z
      let x' : PTm (n + 1) := Syn.subst (fun i => var i.succ) x
      let y' : PTm (n + 1) := Syn.subst (fun i => var i.succ) y
      let r : PTm (n + 1) := var 0
      let Δ := le (succ r) s' ::
        (le r s' ⟶ ZT.eq (S.rowBody.sum (ap2 (prodF M) r z') (pairT r x'))
          (zprod (blockSumZB F M) r (pairT z' y'))) ::
        List.map Fm.shift Γ
      have hlt : Δ ⊢[PRAAx] lt r s' := Prf.hyp0
      have hle : Δ ⊢[PRAAx] le r s' := le_trans (le_succ_self r) hlt
      have hih : Δ ⊢[PRAAx] ZT.eq (S.rowBody.sum (ap2 (prodF M) r z') (pairT r x'))
          (zprod (blockSumZB F M) r (pairT z' y')) := ih.wk.impE hle
      have hstepΔ : Δ ⊢[PRAAx] isBlockProdStep S F M s' z' x' y' := hstep.wk
      have hposM : Δ ⊢[PRAAx] le one (inst2 M r z') := isBlockProdStep_pos hstepΔ hlt
      have hPsucc : Δ ⊢[PRAAx] ap2 (prodF M) (succ r) z' ≐
          ap2 (prodF M) r z' * inst2 M r z' := prod_succ M r z'
      let U := ap2 (prodF M) r z'
      let V := inst2 M r z'
      have hcongr : ZT.toZ Δ (S.rowBody.sum (U * V) (pairT (succ r) x')) =
          ZT.toZ Δ ((flatZB (prodBoxZB S.rowBody F.rowBody)).sum (U * V)
            (pairT V (pairT (pairT r x') (pairT r y')))) := by
        refine ZB.toZ_sum_congr S.rowBody (flatZB (prodBoxZB S.rowBody F.rowBody))
          (pairT (succ r) x') (pairT V (pairT (pairT r x') (pairT r y'))) (U * V) ?_
        ipra_enter [hw] with [hstepΔ, hlt]
          using [subst_isBlockProdStep, subst_lt, subst_pairT, subst_ap2, subst_inst2, PTm.subst_mul,
            PTm.subst_succ, ZB.subst_val]
        let S2 (t : PTm (n + 1)) := Syn.subst (fun i => var i.succ) t
        let Δ2 := lt (var 0) (Syn.subst (fun i => var i.succ) U * Syn.subst (fun i => var i.succ) V) :: Δ.map Fm.shift
        have hstep_eq := isBlockProdStep_eq hstepΔ hlt (by
          simpa only [U, V, subst_ap2, subst_inst2] using hw)
        have hrbS := S.rowBody_val (Γ := Δ2) (succ (S2 r)) (var 0) (S2 x')
        have hfl := flatZB_val (Γ := Δ2) (prodBoxZB S.rowBody F.rowBody) (var 0)
          (S2 V) (pairT (pairT (S2 r) (S2 x')) (pairT (S2 r) (S2 y')))
        have hpb := prodBoxZB_val (Γ := Δ2) S.rowBody F.rowBody
          (quo (var 0) (S2 V)) (rem (var 0) (S2 V))
          (pairT (S2 r) (S2 x')) (pairT (S2 r) (S2 y'))
        have hrbS0 := S.rowBody_val (Γ := Δ2) (S2 r) (quo (var 0) (S2 V)) (S2 x')
        have hrbF0 := F.rowBody_val (Γ := Δ2) (S2 r) (rem (var 0) (S2 V)) (S2 y')
        apply ZT.derive
        rw [ZT.toZ_eq hrbS, ZT.toZ_eq hstep_eq, ZT.toZ_mul,
          ZT.toZ_eq hfl, ZT.toZ_eq hpb, ZT.toZ_mul,
          ZT.toZ_eq hrbS0, ZT.toZ_eq hrbF0]
        simp only [V, S2, Δ2, subst_inst2]
      have hsplit := zb_sum_mul_split (Γ := Δ) S.rowBody F.rowBody
        (U := U) (V := V) (x := pairT r x') (y := pairT r y') hposM
      have hbs := blockSumZB_val (Γ := Δ) F M r z' y'
      have hzp := zprod_succ (Γ := Δ) (blockSumZB F M) r (pairT z' y')
      apply ZT.derive
      have hbd : ZT.toZ Δ (S.rowBody.sum (ap2 (prodF M) (succ r) z') (pairT (succ r) x')) =
          ZT.toZ Δ (S.rowBody.sum (U * V) (pairT (succ r) x')) :=
        ZB.toZ_sum_bound_congr S.rowBody hPsucc (pairT (succ r) x')
      rw [hbd, hcongr, ZT.toZ_eq hsplit, ZT.toZ_mul, ZT.toZ_eq hih,
        ZT.toZ_eq hzp, ZT.toZ_mul, ZT.toZ_eq hbs]
  exact (hall s).impE (le_refl s)

/-! ## Section 2: Orbit-stabilizer cleared pairing & multi-orbit Bruhat collapse -/

/-- Number of indices `t < N` whose orbit map `orbOf(t, x)` equals `k`. -/
def orbitFiberCount (orbOf : PTm 2) (N k x : PTm n) : PTm n :=
  ap2 (sumF (eqb (inst2 orbOf (var 0) (sndT (var 1))) (fstT (var 1)))) N (pairT k x)

theorem subst_orbitFiberCount {k r : ℕ} (σ : Fin k → PTm r) (orbOf : PTm 2) (N j x : PTm k) :
    Syn.subst σ (orbitFiberCount orbOf N j x) =
      orbitFiberCount orbOf (Syn.subst σ N) (Syn.subst σ j) (Syn.subst σ x) := by
  simp only [orbitFiberCount, subst_ap2, subst_pairT]

/-- Named predicate: `orbOf` partitions `[0, N)` into `K` orbits with sizes `O(k, x)`,
and `pairVal(t, z)` depends only on the orbit `orbOf(t, x)` via `W`. -/
def isOrbitPartition (orbOf O : PTm 2) (W pairVal : ZB) (N K x y z : PTm n) : Fm PTm n :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    lt (inst2 orbOf (var 0) (Syn.shift x)) (Syn.shift K) ⋏
      ZT.eq (pairVal.val (var 0) (Syn.shift z))
        (W.val (inst2 orbOf (var 0) (Syn.shift x)) (Syn.shift y))) ⋏
  Fm.all (lt (var 0) (Syn.shift K) ⟶
    orbitFiberCount orbOf (Syn.shift N) (var 0) (Syn.shift x) ≐
      inst2 O (var 0) (Syn.shift x))

theorem subst_isOrbitPartition {k r : ℕ} (σ : Fin k → PTm r)
    (orbOf O : PTm 2) (W pairVal : ZB) (N K x y z : PTm k) :
    (isOrbitPartition orbOf O W pairVal N K x y z).subst σ =
      isOrbitPartition orbOf O W pairVal (Syn.subst σ N) (Syn.subst σ K)
        (Syn.subst σ x) (Syn.subst σ y) (Syn.subst σ z) := by
  simp only [isOrbitPartition, Fm.subst_and, Fm.subst_all, Fm.subst_imp, Fm.subst_eq,
    subst_lt, subst_inst2, subst_orbitFiberCount, ZT.subst_eq, ZB.subst_val,
    Syn.subst_var, Syn.up_zero, Syn.shift, Syn.subst_subst]
  rfl

theorem isOrbitPartition_lt {orbOf O : PTm 2} {W pairVal : ZB} {N K x y z t : PTm n}
    (h : Γ ⊢[PRAAx] isOrbitPartition orbOf O W pairVal N K x y z) (ht : Γ ⊢[PRAAx] lt t N) :
    Γ ⊢[PRAAx] lt (inst2 orbOf t x) K := by
  have h1 : Γ ⊢[PRAAx] lt t N ⟶ lt (inst2 orbOf t x) K ⋏
      ZT.eq (pairVal.val t z) (W.val (inst2 orbOf t x) y) := by
    simpa only [Fm.subst_imp, Fm.subst_and, subst_lt, subst_inst2, ZT.subst_eq, ZB.subst_val,
      Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using Prf.allE t h.andE₁
  exact (h1.impE ht).andE₁

theorem isOrbitPartition_val {orbOf O : PTm 2} {W pairVal : ZB} {N K x y z t : PTm n}
    (h : Γ ⊢[PRAAx] isOrbitPartition orbOf O W pairVal N K x y z) (ht : Γ ⊢[PRAAx] lt t N) :
    Γ ⊢[PRAAx] ZT.eq (pairVal.val t z) (W.val (inst2 orbOf t x) y) := by
  have h1 : Γ ⊢[PRAAx] lt t N ⟶ lt (inst2 orbOf t x) K ⋏
      ZT.eq (pairVal.val t z) (W.val (inst2 orbOf t x) y) := by
    simpa only [Fm.subst_imp, Fm.subst_and, subst_lt, subst_inst2, ZT.subst_eq, ZB.subst_val,
      Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using Prf.allE t h.andE₁
  exact (h1.impE ht).andE₂

theorem isOrbitPartition_count {orbOf O : PTm 2} {W pairVal : ZB} {N K x y z k : PTm n}
    (h : Γ ⊢[PRAAx] isOrbitPartition orbOf O W pairVal N K x y z) (hk : Γ ⊢[PRAAx] lt k K) :
    Γ ⊢[PRAAx] orbitFiberCount orbOf N k x ≐ inst2 O k x := by
  have h1 : Γ ⊢[PRAAx] lt k K ⟶ orbitFiberCount orbOf N k x ≐ inst2 O k x := by
    simpa only [Fm.subst_imp, Fm.subst_eq, subst_lt, subst_orbitFiberCount, subst_inst2,
      Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using Prf.allE k h.andE₂
  exact h1.impE hk

/-- Named predicate: cleared orbit-stabilizer identity `O(k) * S(k) = m` and
`D * W(k) = S(k) * A(k)` on every orbit `k < K`. -/
def isOrbitStabCleared (O S : PTm 2) (W A : ZB) (D m K x y z : PTm n) : Fm PTm n :=
  Fm.all (lt (var 0) (Syn.shift K) ⟶
    (inst2 O (var 0) (Syn.shift x) * inst2 S (var 0) (Syn.shift x) ≐ Syn.shift m) ⋏
    ZT.eq (ZT.ofNat (Syn.shift D) * W.val (var 0) (Syn.shift y))
      (ZT.ofNat (inst2 S (var 0) (Syn.shift x)) * A.val (var 0) (Syn.shift z)))

theorem subst_isOrbitStabCleared {k r : ℕ} (σ : Fin k → PTm r)
    (O S : PTm 2) (W A : ZB) (D m K x y z : PTm k) :
    (isOrbitStabCleared O S W A D m K x y z).subst σ =
      isOrbitStabCleared O S W A (Syn.subst σ D) (Syn.subst σ m) (Syn.subst σ K)
        (Syn.subst σ x) (Syn.subst σ y) (Syn.subst σ z) := by
  simp only [isOrbitStabCleared, Fm.subst_all, Fm.subst_imp, Fm.subst_and, Fm.subst_eq,
    subst_lt, subst_inst2, PTm.subst_mul, ZT.subst_eq, ZT.subst_mul, ZT.subst_ofNat,
    ZB.subst_val, Syn.subst_var, Syn.up_zero, Syn.shift, Syn.subst_subst]
  rfl

theorem isOrbitStabCleared_at {O S : PTm 2} {W A : ZB} {D m K x y z k : PTm n}
    (h : Γ ⊢[PRAAx] isOrbitStabCleared O S W A D m K x y z) (hk : Γ ⊢[PRAAx] lt k K) :
    Γ ⊢[PRAAx] (inst2 O k x * inst2 S k x ≐ m) ⋏
      ZT.eq (ZT.ofNat D * W.val k y) (ZT.ofNat (inst2 S k x) * A.val k z) := by
  have h1 : Γ ⊢[PRAAx] lt k K ⟶
      (inst2 O k x * inst2 S k x ≐ m) ⋏
      ZT.eq (ZT.ofNat D * W.val k y) (ZT.ofNat (inst2 S k x) * A.val k z) := by
    simpa only [isOrbitStabCleared, Fm.subst_imp, Fm.subst_and, Fm.subst_eq,
      subst_lt, subst_inst2, PTm.subst_mul, ZT.subst_eq, ZT.subst_mul, ZT.subst_ofNat,
      ZB.subst_val, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using Prf.allE k h
  exact h1.impE hk

/-- Indicator-masked body `(t, k, pairT x z) ↦ eqb (orbOf(t, x)) k * pairVal(t, z)`. -/
private def orbitMaskZB3 (orbOf : PTm 2) (pairVal : ZB) : ZB3 :=
  let ind : PTm 3 := eqb (inst2 orbOf (var 0) (fstT (var 2))) (var 1)
  ⟨ind * inst2 pairVal.pos (var 0) (sndT (var 2)),
   ind * inst2 pairVal.neg (var 0) (sndT (var 2))⟩

private theorem orbitMaskZB3_val (orbOf : PTm 2) (pairVal : ZB) (t k x z : PTm n) :
    Γ ⊢[PRAAx] ZT.eq ((orbitMaskZB3 orbOf pairVal).val t k (pairT x z))
      (ZT.ofNat (eqb (inst2 orbOf t x) k) * pairVal.val t z) := by
  have part (p : PTm 2) :
      Γ ⊢[PRAAx] inst3 (eqb (inst2 orbOf (var 0) (fstT (var 2))) (var 1) *
        inst2 p (var 0) (sndT (var 2))) t k (pairT x z) ≐
        eqb (inst2 orbOf t x) k * inst2 p t z + zero * zero := by
    change Γ ⊢[PRAAx] Syn.subst ![t, k, pairT x z]
      (eqb (inst2 orbOf (var 0) (fstT (var 2))) (var 1) *
        inst2 p (var 0) (sndT (var 2))) ≐ _
    simp only [PTm.subst_mul, subst_eqb, subst_inst2, subst_fstT, subst_sndT,
      Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, vec3_two]
    refine (congrMul (Common.congrEqb (congrInst2 orbOf (.eqRefl t) (fst_pair x z)) (.eqRefl k))
      (congrInst2 p (.eqRefl t) (snd_pair x z))).eqTrans ?_
    exact ((congrAdd (.eqRefl _) (zero_mul zero)).eqTrans (add_zero _)).eqSymm
  have hp : Γ ⊢[PRAAx] ((orbitMaskZB3 orbOf pairVal).val t k (pairT x z)).pos ≐
      eqb (inst2 orbOf t x) k * inst2 pairVal.pos t z + zero * inst2 pairVal.neg t z :=
    (part pairVal.pos).eqTrans
      (congrAdd (.eqRefl _) ((zero_mul zero).eqTrans (zero_mul _).eqSymm))
  have hn : Γ ⊢[PRAAx] ((orbitMaskZB3 orbOf pairVal).val t k (pairT x z)).neg ≐
      eqb (inst2 orbOf t x) k * inst2 pairVal.neg t z + zero * inst2 pairVal.pos t z :=
    (part pairVal.neg).eqTrans
      (congrAdd (.eqRefl _) ((zero_mul zero).eqTrans (zero_mul _).eqSymm))
  exact ZT.eq_of_parts hp hn

/-- Group a sum over `[0, N)` by orbit fibers `O(k, x)`. -/
theorem orbit_partition_sum_eq (orbOf O : PTm 2) (W pairVal : ZB) {N K x y z : PTm n}
    (hpart : Γ ⊢[PRAAx] isOrbitPartition orbOf O W pairVal N K x y z) :
    Γ ⊢[PRAAx] ZT.eq (pairVal.sum N z) ((natWeightZB O W).sum K (pairT x y)) := by
  let a := orbitMaskZB3 orbOf pairVal
  have hfub := ZB3.toZ_fubini (Γ := Γ) a N K (pairT x z)
  have hL : ZT.toZ Γ (a.rows.sum N (pairT K (pairT x z))) = ZT.toZ Γ (pairVal.sum N z) := by
    refine ZB.toZ_sum_congr a.rows pairVal (pairT K (pairT x z)) z N ?_
    ipra_enter [ht] with [hpart] using [ZB.subst_val, subst_pairT, subst_isOrbitPartition]
    let S (v : PTm n) := Syn.subst (fun i => var i.succ) v
    let Δ := lt (var 0) (S N) :: Γ.map Fm.shift
    have hrv := a.rows_val (Γ := Δ) (var 0) (S K) (pairT (S x) (S z))
    have hltK := isOrbitPartition_lt hpart ht
    have hpt : ZT.toZ Δ (a.rowBody.sum (S K) (pairT (var 0) (pairT (S x) (S z)))) =
        ZT.toZ Δ (a.rowBody.val (inst2 orbOf (var 0) (S x))
          (pairT (var 0) (pairT (S x) (S z)))) := by
      refine ZB.toZ_sum_point a.rowBody hltK ?_
      ipra_enter [hk] with [hpart] using [ZB.subst_val, subst_pairT, subst_isOrbitPartition, subst_lt]
      refine .impI ?_
      let S2 (v : PTm (n + 1)) := Syn.subst (fun i => var i.succ) v
      let Δ2 := neg (var 0 ≐ inst2 orbOf (var 1) (S2 (S x))) ::
        lt (var 0) (S2 (S K)) :: Δ.map Fm.shift
      have hne : Δ2 ⊢[PRAAx] neg (inst2 orbOf (var 1) (S2 (S x)) ≐ var 0) :=
        .impI (Prf.hyp0.wk.impE Prf.hyp0.eqSymm)
      have hrb := a.rowBody_val (Γ := Δ2) (var 1) (var 0)
        (pairT (S2 (S x)) (S2 (S z)))
      have hmv := orbitMaskZB3_val (Γ := Δ2) orbOf pairVal (var 1) (var 0)
        (S2 (S x)) (S2 (S z))
      have heq0 : Δ2 ⊢[PRAAx] eqb (inst2 orbOf (var 1) (S2 (S x))) (var 0) ≐ zero :=
        eqb_of_ne hne
      apply ZT.derive
      rw [ZT.toZ_eq hrb, ZT.toZ_eq hmv, ZT.toZ_mul, zt_toZ_ofNat_eq heq0,
        zt_toZ_ofNat_zero]
      ring
    have hrb0 := a.rowBody_val (Γ := Δ) (var 0) (inst2 orbOf (var 0) (S x))
      (pairT (S x) (S z))
    have hmv0 := orbitMaskZB3_val (Γ := Δ) orbOf pairVal (var 0)
      (inst2 orbOf (var 0) (S x)) (S x) (S z)
    have heq1 : Δ ⊢[PRAAx] eqb (inst2 orbOf (var 0) (S x))
        (inst2 orbOf (var 0) (S x)) ≐ one := eqb_of_eq (.eqRefl _)
    apply ZT.derive
    rw [ZT.toZ_eq hrv, hpt, ZT.toZ_eq hrb0, ZT.toZ_eq hmv0, ZT.toZ_mul,
      zt_toZ_ofNat_eq heq1, zt_toZ_ofNat_one]
    ring
  have hR : ZT.toZ Γ (a.cols.sum K (pairT N (pairT x z))) =
      ZT.toZ Γ ((natWeightZB O W).sum K (pairT x y)) := by
    refine ZB.toZ_sum_congr a.cols (natWeightZB O W) (pairT N (pairT x z)) (pairT x y) K ?_
    ipra_enter [hk] with [hpart] using [ZB.subst_val, subst_pairT, subst_isOrbitPartition]
    let S (v : PTm n) := Syn.subst (fun i => var i.succ) v
    let Δ := lt (var 0) (S K) :: Γ.map Fm.shift
    have hcv := a.cols_val (Γ := Δ) (var 0) (S N) (pairT (S x) (S z))
    have hcnt := isOrbitPartition_count hpart hk
    let indBody : ZB := ZB.ofNat (eqb (inst2 orbOf (var 0) (sndT (var 1))) (fstT (var 1)))
    have hsc := ZB.toZ_sum_scale (Γ := Δ) a.colBody indBody (W.val (var 0) (S y)) (S N)
      (pairT (var 0) (pairT (S x) (S z))) (pairT (var 0) (S x)) ?_
    · have hind_val : ZT.toZ Δ (indBody.sum (S N) (pairT (var 0) (S x))) =
          ZT.toZ Δ (ZT.ofNat (inst2 O (var 0) (S x))) := by
        rw [ZB.toZ_sum_ofNat, ZT.ofNat, ZT.toZ]
        simp only [LeanProofs.IPRA.Q.mk_zero, map_zero, sub_zero]
        exact natEq hcnt
      have hnw := natWeightZB_val (Γ := Δ) O W (var 0) (S x) (S y)
      apply ZT.derive
      rw [ZT.toZ_eq hcv, hsc, hind_val, ZT.toZ_eq hnw, ZT.toZ_mul]
      ring
    · ipra_enter [ht] with [hpart] using [ZB.subst_val, subst_pairT, subst_isOrbitPartition, ZT.subst_mul]
      let S2 (v : PTm (n + 1)) := Syn.subst (fun i => var i.succ) v
      let Δ2 := lt (var 0) (S2 (S N)) :: Δ.map Fm.shift
      have hcb := a.colBody_val (Γ := Δ2) (var 0) (var 1)
        (pairT (S2 (S x)) (S2 (S z)))
      have hmv := orbitMaskZB3_val (Γ := Δ2) orbOf pairVal (var 0) (var 1)
        (S2 (S x)) (S2 (S z))
      have hpv := isOrbitPartition_val hpart ht
      have hind_at : Δ2 ⊢[PRAAx]
          inst2 (eqb (inst2 orbOf (var 0) (sndT (var 1))) (fstT (var 1)))
            (var 0) (pairT (var 1) (S2 (S x))) ≐
          eqb (inst2 orbOf (var 0) (S2 (S x))) (var 1) := by
        change Δ2 ⊢[PRAAx] Syn.subst ![var 0, pairT (var 1) (S2 (S x))]
          (eqb (inst2 orbOf (var 0) (sndT (var 1))) (fstT (var 1))) ≐ _
        simp only [subst_eqb, subst_inst2, subst_fstT, subst_sndT,
          Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
        exact Common.congrEqb (congrInst2 orbOf (.eqRefl (var 0)) (snd_pair _ _)) (fst_pair _ _)
      have hmv_w : Δ2 ⊢[PRAAx] ZT.eq
          (ZT.ofNat (eqb (inst2 orbOf (var 0) (S2 (S x))) (var 1)) *
            W.val (inst2 orbOf (var 0) (S2 (S x))) (S2 (S y)))
          (ZT.ofNat (eqb (inst2 orbOf (var 0) (S2 (S x))) (var 1)) *
            W.val (var 1) (S2 (S y))) := by
        refine .orE (Common.eqb_zero_or_one (inst2 orbOf (var 0) (S2 (S x))) (var 1)) ?_ ?_
        · apply ZT.derive
          rw [ZT.toZ_mul, ZT.toZ_mul, zt_toZ_ofNat_eq Prf.hyp0, zt_toZ_ofNat_zero]
          ring
        · have heq : _ ⊢[PRAAx] inst2 orbOf (var 0) (S2 (S x)) ≐ var 1 :=
            Common.eq_of_eqb (Prf.hyp0 (Γ := Δ2))
          have hweq : _ ⊢[PRAAx] ZT.eq (W.val (inst2 orbOf (var 0) (S2 (S x))) (S2 (S y)))
              (W.val (var 1) (S2 (S y))) :=
            ZT.eq_of_parts (congrInst2 W.pos heq (.eqRefl _)) (congrInst2 W.neg heq (.eqRefl _))
          apply ZT.derive
          rw [ZT.toZ_mul, ZT.toZ_mul, ZT.toZ_eq hweq]
      have hind_zt : Δ2 ⊢[PRAAx] ZT.eq (indBody.val (var 0) (pairT (var 1) (S2 (S x))))
          (ZT.ofNat (eqb (inst2 orbOf (var 0) (S2 (S x))) (var 1))) :=
        ZT.eq_of_parts hind_at
          (by simp only [indBody, ZB.ofNat, ZB.val, ZT.ofNat, inst2, PTm.subst_zero]; exact .eqRefl zero)
      apply ZT.derive
      rw [ZT.toZ_eq hcb, ZT.toZ_eq hmv, ZT.toZ_mul, ZT.toZ_eq hpv, ← ZT.toZ_mul, ZT.toZ_eq hmv_w,
        ZT.toZ_mul, ZT.toZ_mul, ZT.toZ_eq hind_zt]
      ring
  apply ZT.derive
  rw [← hL, hfub, hR]

/-- Orbit-stabilizer cleared pairing: `D * ∑_k O(k) W(k) = m * ∑_k A(k)`. -/
theorem orbit_stabilizer_cleared_pairing (O S : PTm 2) (W A : ZB) {D m K x y z : PTm n}
    (hstab : Γ ⊢[PRAAx] isOrbitStabCleared O S W A D m K x y z) :
    Γ ⊢[PRAAx] ZT.eq (ZT.ofNat D * (natWeightZB O W).sum K (pairT x y))
      (ZT.ofNat m * A.sum K z) := by
  let scaled : ZB := ZB.scaleZB (natWeightZB O W)
  let param := pairT (pairT D zero) (pairT x y)
  have hL : ZT.toZ Γ (scaled.sum K param) =
      ZT.toZ Γ (ZT.ofNat D) * ZT.toZ Γ ((natWeightZB O W).sum K (pairT x y)) :=
    ZB.toZ_sum_scaleZB (natWeightZB O W) (ZT.ofNat D) K (pairT x y)
  have hR : ZT.toZ Γ (scaled.sum K param) =
      ZT.toZ Γ (ZT.ofNat m) * ZT.toZ Γ (A.sum K z) := by
    refine ZB.toZ_sum_scale (Γ := Γ) scaled A (ZT.ofNat m) K param z ?_
    ipra_enter [hk] with [hstab] using [ZB.subst_val, subst_pairT, ZT.subst_mul, ZT.subst_ofNat,
      subst_isOrbitStabCleared]
    let S' (v : PTm n) := Syn.subst (fun i => var i.succ) v
    let Δ := lt (var 0) (S' K) :: Γ.map Fm.shift
    have hs_at := isOrbitStabCleared_at hstab hk
    have hsp : S' param = pairT (pairT (S' D) zero) (pairT (S' x) (S' y)) := by
      simp only [param, S', subst_pairT, PTm.subst_zero]
    have hD_eq : Δ ⊢[PRAAx] ZT.eq (scaled.val (var 0) (S' param))
        (ZT.ofNat (S' D) * (natWeightZB O W).val (var 0) (pairT (S' x) (S' y))) := by
      rw [hsp]
      have ha : Δ ⊢[PRAAx] fstT (fstT (pairT (pairT (S' D) zero) (pairT (S' x) (S' y)))) ≐ S' D :=
        (congrFst (fst_pair (pairT (S' D) zero) (pairT (S' x) (S' y)))).eqTrans (fst_pair _ _)
      have hb : Δ ⊢[PRAAx] sndT (fstT (pairT (pairT (S' D) zero) (pairT (S' x) (S' y)))) ≐ zero :=
        (congrSnd (fst_pair (pairT (S' D) zero) (pairT (S' x) (S' y)))).eqTrans (snd_pair _ _)
      have hy : Δ ⊢[PRAAx] sndT (pairT (pairT (S' D) zero) (pairT (S' x) (S' y))) ≐ pairT (S' x) (S' y) :=
        snd_pair _ _
      dsimp only [scaled, ZB.scaleZB]
      refine ZT.eq_of_parts ?_ ?_
      · change Δ ⊢[PRAAx] inst2 (addBody (fstT (fstT (var 1)) * sndB (natWeightZB O W).pos)
            (sndT (fstT (var 1)) * sndB (natWeightZB O W).neg)) (var 0)
            (pairT (pairT (S' D) zero) (pairT (S' x) (S' y))) ≐
          S' D * inst2 (natWeightZB O W).pos (var 0) (pairT (S' x) (S' y)) +
            zero * inst2 (natWeightZB O W).neg (var 0) (pairT (S' x) (S' y))
        rw [inst2_addBody, SumTactics.inst2_mul, SumTactics.inst2_mul, inst2_sndB, inst2_sndB]
        have ea : inst2 (fstT (fstT (var 1))) (var 0) (pairT (pairT (S' D) zero) (pairT (S' x) (S' y))) =
            fstT (fstT (pairT (pairT (S' D) zero) (pairT (S' x) (S' y)))) := by simp [inst2]
        have eb : inst2 (sndT (fstT (var 1))) (var 0) (pairT (pairT (S' D) zero) (pairT (S' x) (S' y))) =
            sndT (fstT (pairT (pairT (S' D) zero) (pairT (S' x) (S' y)))) := by simp [inst2]
        rw [ea, eb]
        exact congrAdd (congrMul ha (congrInst2 _ (.eqRefl _) hy)) (congrMul hb (congrInst2 _ (.eqRefl _) hy))
      · change Δ ⊢[PRAAx] inst2 (addBody (fstT (fstT (var 1)) * sndB (natWeightZB O W).neg)
            (sndT (fstT (var 1)) * sndB (natWeightZB O W).pos)) (var 0)
            (pairT (pairT (S' D) zero) (pairT (S' x) (S' y))) ≐
          S' D * inst2 (natWeightZB O W).neg (var 0) (pairT (S' x) (S' y)) +
            zero * inst2 (natWeightZB O W).pos (var 0) (pairT (S' x) (S' y))
        rw [inst2_addBody, SumTactics.inst2_mul, SumTactics.inst2_mul, inst2_sndB, inst2_sndB]
        have ea : inst2 (fstT (fstT (var 1))) (var 0) (pairT (pairT (S' D) zero) (pairT (S' x) (S' y))) =
            fstT (fstT (pairT (pairT (S' D) zero) (pairT (S' x) (S' y)))) := by simp [inst2]
        have eb : inst2 (sndT (fstT (var 1))) (var 0) (pairT (pairT (S' D) zero) (pairT (S' x) (S' y))) =
            sndT (fstT (pairT (pairT (S' D) zero) (pairT (S' x) (S' y)))) := by simp [inst2]
        rw [ea, eb]
        exact congrAdd (congrMul ha (congrInst2 _ (.eqRefl _) hy)) (congrMul hb (congrInst2 _ (.eqRefl _) hy))
    have hnw := natWeightZB_val (Γ := Δ) O W (var 0) (S' x) (S' y)
    apply ZT.derive
    rw [ZT.toZ_eq hD_eq, ZT.toZ_mul, ZT.toZ_eq hnw, ZT.toZ_mul,
      show ZT.toZ Δ (ZT.ofNat (S' D)) *
          (ZT.toZ Δ (ZT.ofNat (inst2 O (var 0) (S' x))) * ZT.toZ Δ (W.val (var 0) (S' y))) =
        ZT.toZ Δ (ZT.ofNat (inst2 O (var 0) (S' x))) *
          (ZT.toZ Δ (ZT.ofNat (S' D)) * ZT.toZ Δ (W.val (var 0) (S' y))) by ring,
      ← ZT.toZ_mul, ZT.toZ_eq hs_at.andE₂, ZT.toZ_mul,
      ← _root_.mul_assoc, ← zt_toZ_ofNat_mul, zt_toZ_ofNat_eq hs_at.andE₁]
    simp only [ZT.toZ_mul]
  apply ZT.derive
  rw [ZT.toZ_mul, ← hL, hR, ZT.toZ_mul]

/-- If every orbit contribution vanishes, the full pairing sum vanishes. -/
theorem flag_pairing_zero_of_all_orbits_vanish (orbOf O : PTm 2) (W pairVal : ZB)
    {N K x y z : PTm n}
    (hpart : Γ ⊢[PRAAx] isOrbitPartition orbOf O W pairVal N K x y z)
    (hvan : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift K) ⟶
      ZT.eq (W.val (var 0) (Syn.shift y)) (ZT.ofNat zero))) :
    Γ ⊢[PRAAx] ZT.eq (pairVal.sum N z) (ZT.ofNat zero) := by
  have horb := orbit_partition_sum_eq orbOf O W pairVal hpart
  apply ZT.derive
  rw [ZT.toZ_eq horb, zt_toZ_ofNat_zero]
  refine ZB.toZ_sum_zero_of_all (natWeightZB O W) K (pairT x y) ?_
  ipra_enter [hk] with [hvan] using [ZB.subst_val, subst_pairT]
  let S (v : PTm n) := Syn.subst (fun i => var i.succ) v
  let Δ := lt (var 0) (S K) :: Γ.map Fm.shift
  have hnw := natWeightZB_val (Γ := Δ) O W (var 0) (S x) (S y)
  have hw0 : Δ ⊢[PRAAx] ZT.eq (W.val (var 0) (S y)) (ZT.ofNat zero) := by
    have h0 : Δ ⊢[PRAAx] lt (var 0) (S K) ⟶ ZT.eq (W.val (var 0) (S y)) (ZT.ofNat zero) := by
      have e := Prf.allE (var 0) hvan
      simp only [Fm.subst_imp, subst_lt, ZT.subst_eq,
        ZB.subst_val, ZT.subst_ofNat, PTm.subst_zero, Syn.subst_var, Syn.inst_zero,
        Syn.subst_subst] at e
      exact e
    exact h0.impE hk
  apply ZT.derive
  rw [ZT.toZ_eq hnw, ZT.toZ_mul, ZT.toZ_eq hw0, zt_toZ_ofNat_zero]
  ring

/-- **Unique matched-orbit collapse**: if all orbits `k ≠ k₀` vanish and the unique matched
orbit carries cleared value `A(k₀) = D` (`1 ≤ D`), the full pairing sum equals `m`. -/
theorem flag_pairing_unique_matched_orbit (orbOf O S : PTm 2) (W A : ZB) (pairVal : ZB)
    (P₁ P₂ P₃ : Fm PTm (n + 1)) {D m N K k₀ x y z : PTm n}
    (hpart : Γ ⊢[PRAAx] isOrbitPartition orbOf O W pairVal N K x y z)
    (hstab : Γ ⊢[PRAAx] isOrbitStabCleared O S W A D m K x y z)
    (hD : Γ ⊢[PRAAx] le one D)
    (hk₀ : Γ ⊢[PRAAx] lt k₀ K)
    (hcov : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift K) ⟶
      neg (var 0 ≐ Syn.shift k₀) ⟶ (P₁ ⋎ P₂ ⋎ P₃)))
    (hz₁ : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift K) ⟶ P₁ ⟶
      ZT.eq (A.val (var 0) (Syn.shift z)) (ZT.ofNat zero)))
    (hz₂ : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift K) ⟶ P₂ ⟶
      ZT.eq (A.val (var 0) (Syn.shift z)) (ZT.ofNat zero)))
    (hz₃ : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift K) ⟶ P₃ ⟶
      ZT.eq (A.val (var 0) (Syn.shift z)) (ZT.ofNat zero)))
    (hmatch : Γ ⊢[PRAAx] ZT.eq (A.val k₀ z) (ZT.ofNat D)) :
    Γ ⊢[PRAAx] ZT.eq (pairVal.sum N z) (ZT.ofNat m) := by
  have horb := orbit_partition_sum_eq orbOf O W pairVal hpart
  have hclr := orbit_stabilizer_cleared_pairing O S W A hstab
  have hcol := bruhat_sum_collapse_to_unique_cell A P₁ P₂ P₃ hk₀ hcov hz₁ hz₂ hz₃
  refine ZT.cancel_pos (Common.pos_of_one_le hD) ?_
  apply ZT.derive
  rw [ZT.toZ_mul, ZT.toZ_eq horb, ← ZT.toZ_mul, ZT.toZ_eq hclr, ZT.toZ_mul,
    ZT.toZ_eq hcol, ZT.toZ_eq hmatch, ZT.toZ_mul]
  ring

/-! ## Section 3: Order-averaged flag functions (`s!`-averaging) & permutation / unit-action invariance -/

/-- Order-averaged flag function `(g, pairT B x) ↦ ∑_{π < B} Ξ(π, g, x)`. -/
def orderAvgZB (Ξ : ZB3) : ZB := Ξ.cols

/-- Unnormalized signed inner product `∑_{g < m} f(g, x) * g_fn(g, y)`. -/
def innerProd (f g : ZB) (m x y : PTm n) : ZT n :=
  (pairProdZB f g).sum m (pairT x y)

/-- Weighted family term `(c, g, pairT xw x) ↦ w(c, xw) * Φ(c, g, x)`. -/
def weightedFamilyTermZB3 (w : ZB) (Φ : ZB3) : ZB3 :=
  let wp (p : PTm 2) (q : PTm 3) : PTm 3 :=
    inst2 p (var 0) (fstT (var 2)) * inst3 q (var 0) (var 1) (sndT (var 2))
  ⟨wp w.pos Φ.pos + wp w.neg Φ.neg, wp w.pos Φ.neg + wp w.neg Φ.pos⟩

private theorem weightedTerm_part_at (w : PTm 2) (Φ : PTm 3) (c g xw x : PTm n) :
    Γ ⊢[PRAAx] inst3 (inst2 w (var 0) (fstT (var 2)) * inst3 Φ (var 0) (var 1) (sndT (var 2)))
      c g (pairT xw x) ≐ inst2 w c xw * inst3 Φ c g x := by
  change Γ ⊢[PRAAx] Syn.subst ![c, g, pairT xw x]
    (inst2 w (var 0) (fstT (var 2)) * inst3 Φ (var 0) (var 1) (sndT (var 2))) ≐ _
  simp only [PTm.subst_mul, subst_inst2, subst_inst3, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, vec3_two]
  exact congrMul (congrInst2 w (.eqRefl c) (fst_pair xw x))
    (congrInst3 Φ (.eqRefl c) (.eqRefl g) (snd_pair xw x))

theorem weightedFamilyTermZB3_val (w : ZB) (Φ : ZB3) (c g xw x : PTm n) :
    Γ ⊢[PRAAx] ZT.eq ((weightedFamilyTermZB3 w Φ).val c g (pairT xw x))
      (w.val c xw * Φ.val c g x) := by
  have part (p₁ p₂ : PTm 2) (q₁ q₂ : PTm 3) :
      Γ ⊢[PRAAx] inst3 (inst2 p₁ (var 0) (fstT (var 2)) * inst3 q₁ (var 0) (var 1) (sndT (var 2)) +
        inst2 p₂ (var 0) (fstT (var 2)) * inst3 q₂ (var 0) (var 1) (sndT (var 2)))
        c g (pairT xw x) ≐ inst2 p₁ c xw * inst3 q₁ c g x + inst2 p₂ c xw * inst3 q₂ c g x := by
    have e : inst3 (inst2 p₁ (var 0) (fstT (var 2)) * inst3 q₁ (var 0) (var 1) (sndT (var 2)) +
        inst2 p₂ (var 0) (fstT (var 2)) * inst3 q₂ (var 0) (var 1) (sndT (var 2)))
        c g (pairT xw x) =
      inst3 (inst2 p₁ (var 0) (fstT (var 2)) * inst3 q₁ (var 0) (var 1) (sndT (var 2))) c g (pairT xw x) +
      inst3 (inst2 p₂ (var 0) (fstT (var 2)) * inst3 q₂ (var 0) (var 1) (sndT (var 2))) c g (pairT xw x) := by
      simp only [inst3, PTm.subst_add]
    rw [e]
    exact congrAdd (weightedTerm_part_at p₁ q₁ c g xw x) (weightedTerm_part_at p₂ q₂ c g xw x)
  exact ZT.eq_of_parts (part w.pos w.neg Φ.pos Φ.neg) (part w.pos w.neg Φ.neg Φ.pos)

/-- Weighted packet linear combination `(g, pairT K (pairT xw x)) ↦ ∑_{c < K} w(c, xw) * Φ(c, g, x)`. -/
def weightedFamilyZB (w : ZB) (Φ : ZB3) : ZB :=
  (weightedFamilyTermZB3 w Φ).cols

/-- Named predicate: `Ξ(π, g, x) = C` for all orderings `π < B`. -/
def isOrderConstAt (Ξ : ZB3) (B g x : PTm n) (C : ZT n) : Fm PTm n :=
  Fm.all (lt (var 0) (Syn.shift B) ⟶
    ZT.eq (Ξ.val (var 0) (Syn.shift g) (Syn.shift x)) (C.subst (fun i => var i.succ)))

/-- Named predicate: `⟨Ξ₁(π), Ξ₂(σ)⟩ = Δ` for all pairs of orderings `π < B₁, σ < B₂`. -/
def isOrderPairConst (Ξ₁ Ξ₂ : ZB3) (B₁ B₂ m x₁ x₂ : PTm n) (Δ : ZT n) : Fm PTm n :=
  Fm.all (lt (var 0) (Syn.shift B₁) ⟶
    Fm.all (lt (var 0) (Syn.shift (Syn.shift B₂)) ⟶
      ZT.eq (innerProd Ξ₁.rowBody Ξ₂.rowBody (Syn.shift (Syn.shift m))
        (pairT (var 1) (Syn.shift (Syn.shift x₁)))
        (pairT (var 0) (Syn.shift (Syn.shift x₂))))
        (Δ.subst (fun i => var i.succ.succ))))

/-- Named predicate: `Ξ₁(π, g, x₁) = Ξ₂(p(π, z), g, x₂)` for all `π < B`. -/
def isPermEquivAt (Ξ₁ Ξ₂ : ZB3) (p : PTm 2) (B g x₁ x₂ z : PTm n) : Fm PTm n :=
  Fm.all (lt (var 0) (Syn.shift B) ⟶
    ZT.eq (Ξ₁.val (var 0) (Syn.shift g) (Syn.shift x₁))
      (Ξ₂.val (inst2 p (var 0) (Syn.shift z)) (Syn.shift g) (Syn.shift x₂)))

/-- Named predicate: weight and family equivariance under permutation `p` of `[0, K)`. -/
def isWeightedPermEquiv (w : ZB) (Φ₁ Φ₂ : ZB3) (p : PTm 2) (K g xw x₁ x₂ z : PTm n) : Fm PTm n :=
  Fm.all (lt (var 0) (Syn.shift K) ⟶
    ZT.eq (w.val (var 0) (Syn.shift xw)) (w.val (inst2 p (var 0) (Syn.shift z)) (Syn.shift xw)) ⋏
    ZT.eq (Φ₁.val (var 0) (Syn.shift g) (Syn.shift x₁))
      (Φ₂.val (inst2 p (var 0) (Syn.shift z)) (Syn.shift g) (Syn.shift x₂)))

/-- If every ordering gives the same identity value `C`, the order-averaged sum equals `B * C`. -/
theorem orderAvg_identity_value (Ξ : ZB3) {B e x : PTm n} {C : ZT n}
    (hconst : Γ ⊢[PRAAx] isOrderConstAt Ξ B e x C) :
    Γ ⊢[PRAAx] ZT.eq ((orderAvgZB Ξ).val e (pairT B x)) (ZT.ofNat B * C) := by
  have hcv := Ξ.cols_val (Γ := Γ) e B x
  have hsum := zb_sum_const (Γ := Γ) Ξ.colBody C B (pairT e x) ?_
  · apply ZT.derive
    dsimp only [orderAvgZB]
    rw [ZT.toZ_eq hcv, ZT.toZ_eq hsum]
  · ipra_enter [hπ] with [hconst] using [ZB.subst_val, subst_pairT]
    let S (v : PTm n) := Syn.subst (fun i => var i.succ) v
    let Δ := lt (var 0) (S B) :: Γ.map Fm.shift
    have hcb := Ξ.colBody_val (Γ := Δ) (var 0) (S e) (S x)
    have hc : Δ ⊢[PRAAx] ZT.eq (Ξ.val (var 0) (S e) (S x)) (C.subst (fun i => var i.succ)) := by
      have h0 : Δ ⊢[PRAAx] lt (var 0) (S B) ⟶
          ZT.eq (Ξ.val (var 0) (S e) (S x)) (C.subst (fun i => var i.succ)) := by
        have e0 := Prf.allE (var 0) hconst
        simp only [Syn.shift, Fm.subst_imp,
          subst_lt, ZT.subst_eq, ZB3.val, ZT.subst, subst_inst3, Syn.subst_var,
          Syn.subst_subst] at e0
        exact e0
      exact h0.impE hπ
    apply ZT.derive
    rw [ZT.toZ_eq hcb, ZT.toZ_eq hc]

/-- Order-averaged flag functions are invariant under any permutation `p` of the orderings. -/
theorem orderAvg_bijection_invariant (Ξ₁ Ξ₂ : ZB3) (p q : PTm 2) {B g x₁ x₂ z : PTm n}
    (hbij : Γ ⊢[PRAAx] embeds p q B B z)
    (heq : Γ ⊢[PRAAx] isPermEquivAt Ξ₁ Ξ₂ p B g x₁ x₂ z) :
    Γ ⊢[PRAAx] ZT.eq ((orderAvgZB Ξ₁).val g (pairT B x₁))
      ((orderAvgZB Ξ₂).val g (pairT B x₂)) := by
  have hc₁ := Ξ₁.cols_val (Γ := Γ) g B x₁
  have hc₂ := Ξ₂.cols_val (Γ := Γ) g B x₂
  have hrs := signed_sum (f := Ξ₁.colBody) (g := Ξ₂.colBody)
    (x := pairT g x₁) (y := pairT g x₂) hbij ?_
  · apply ZT.derive
    dsimp only [orderAvgZB]
    rw [ZT.toZ_eq hc₁, ZT.toZ_eq hc₂, ZT.toZ_eq hrs]
  · ipra_enter [hπ] with [heq] using [ZB.subst_val, subst_pairT, subst_inst2]
    let S (v : PTm n) := Syn.subst (fun i => var i.succ) v
    let Δ := lt (var 0) (S B) :: Γ.map Fm.shift
    have hb₁ := Ξ₁.colBody_val (Γ := Δ) (var 0) (S g) (S x₁)
    have hb₂ := Ξ₂.colBody_val (Γ := Δ) (inst2 p (var 0) (S z)) (S g) (S x₂)
    have hp : Δ ⊢[PRAAx] ZT.eq (Ξ₁.val (var 0) (S g) (S x₁))
        (Ξ₂.val (inst2 p (var 0) (S z)) (S g) (S x₂)) := by
      have h0 : Δ ⊢[PRAAx] lt (var 0) (S B) ⟶
          ZT.eq (Ξ₁.val (var 0) (S g) (S x₁))
            (Ξ₂.val (inst2 p (var 0) (S z)) (S g) (S x₂)) := by
        have e0 := Prf.allE (var 0) heq
        simp only [Syn.shift, Fm.subst_imp,
          subst_lt, ZT.subst_eq, ZB3.val, ZT.subst, subst_inst3, subst_inst2,
          Syn.subst_var, Syn.subst_subst] at e0
        exact e0
      exact h0.impE hπ
    apply ZT.derive
    rw [ZT.toZ_eq hb₁, ZT.toZ_eq hb₂, ZT.toZ_eq hp]

/-- Unit-action / permutation invariance for weighted packet linear combinations. -/
theorem packet_unit_action_invariant (w : ZB) (Φ₁ Φ₂ : ZB3) (p q : PTm 2)
    {K g xw x₁ x₂ z : PTm n}
    (hbij : Γ ⊢[PRAAx] embeds p q K K z)
    (heq : Γ ⊢[PRAAx] isWeightedPermEquiv w Φ₁ Φ₂ p K g xw x₁ x₂ z) :
    Γ ⊢[PRAAx] ZT.eq ((weightedFamilyZB w Φ₁).val g (pairT K (pairT xw x₁)))
      ((weightedFamilyZB w Φ₂).val g (pairT K (pairT xw x₂))) := by
  have hc₁ := (weightedFamilyTermZB3 w Φ₁).cols_val (Γ := Γ) g K (pairT xw x₁)
  have hc₂ := (weightedFamilyTermZB3 w Φ₂).cols_val (Γ := Γ) g K (pairT xw x₂)
  have hrs := signed_sum
    (f := (weightedFamilyTermZB3 w Φ₁).colBody)
    (g := (weightedFamilyTermZB3 w Φ₂).colBody)
    (x := pairT g (pairT xw x₁)) (y := pairT g (pairT xw x₂)) hbij ?_
  · apply ZT.derive
    dsimp only [weightedFamilyZB]
    rw [ZT.toZ_eq hc₁, ZT.toZ_eq hc₂, ZT.toZ_eq hrs]
  · ipra_enter [hc] with [heq] using [ZB.subst_val, subst_pairT, subst_inst2]
    let S (v : PTm n) := Syn.subst (fun i => var i.succ) v
    let Δ := lt (var 0) (S K) :: Γ.map Fm.shift
    have hb₁ := (weightedFamilyTermZB3 w Φ₁).colBody_val (Γ := Δ)
      (var 0) (S g) (pairT (S xw) (S x₁))
    have hb₂ := (weightedFamilyTermZB3 w Φ₂).colBody_val (Γ := Δ)
      (inst2 p (var 0) (S z)) (S g) (pairT (S xw) (S x₂))
    have hw₁ := weightedFamilyTermZB3_val (Γ := Δ) w Φ₁ (var 0) (S g) (S xw) (S x₁)
    have hw₂ := weightedFamilyTermZB3_val (Γ := Δ) w Φ₂
      (inst2 p (var 0) (S z)) (S g) (S xw) (S x₂)
    have hp : Δ ⊢[PRAAx]
        ZT.eq (w.val (var 0) (S xw)) (w.val (inst2 p (var 0) (S z)) (S xw)) ⋏
        ZT.eq (Φ₁.val (var 0) (S g) (S x₁))
          (Φ₂.val (inst2 p (var 0) (S z)) (S g) (S x₂)) := by
      have h0 : Δ ⊢[PRAAx] lt (var 0) (S K) ⟶
          ZT.eq (w.val (var 0) (S xw)) (w.val (inst2 p (var 0) (S z)) (S xw)) ⋏
          ZT.eq (Φ₁.val (var 0) (S g) (S x₁))
            (Φ₂.val (inst2 p (var 0) (S z)) (S g) (S x₂)) := by
        have e0 := Prf.allE (var 0) heq
        simp only [Syn.shift, Fm.subst_imp,
          Fm.subst_and, subst_lt, ZT.subst_eq, ZB.val, ZB3.val, ZT.subst,
          subst_inst3, subst_inst2, Syn.subst_var, Syn.subst_subst] at e0
        exact e0
      exact h0.impE hc
    apply ZT.derive
    rw [ZT.toZ_eq hb₁, ZT.toZ_eq hb₂, ZT.toZ_eq hw₁, ZT.toZ_eq hw₂,
      ZT.toZ_mul, ZT.toZ_mul, ZT.toZ_eq hp.andE₁, ZT.toZ_eq hp.andE₂]

/-! ## Section 4: Orthogonal packet linear combinations, exact Gram matrix & grouped identity mass -/

/-- Exact Gram entry `w₁(j) * w₂(k) * ⟨Φ₁(j), Φ₂(k)⟩_m` packed as a `ZB3`
with parameter `pairT m (pairT (pairT xw₁ x₁) (pairT xw₂ x₂))`. -/
def gramEntryZB3 (w₁ w₂ : ZB) (Φ₁ Φ₂ : ZB3) : ZB3 :=
  let mT : PTm 3 := fstT (var 2)
  let p₁ : PTm 3 := fstT (sndT (var 2))
  let p₂ : PTm 3 := sndT (sndT (var 2))
  let ip := (pairProdZB Φ₁.rowBody Φ₂.rowBody).sum mT
    (pairT (pairT (var 0) (sndT p₁)) (pairT (var 1) (sndT p₂)))
  let v₁ := w₁.val (var 0) (fstT p₁)
  let v₂ := w₂.val (var 1) (fstT p₂)
  let prod := v₁ * v₂ * ip
  ⟨prod.pos, prod.neg⟩

theorem gramEntryZB3_val (w₁ w₂ : ZB) (Φ₁ Φ₂ : ZB3) (j k m xw₁ x₁ xw₂ x₂ : PTm n) :
    Γ ⊢[PRAAx] ZT.eq
      ((gramEntryZB3 w₁ w₂ Φ₁ Φ₂).val j k (pairT m (pairT (pairT xw₁ x₁) (pairT xw₂ x₂))))
      (w₁.val j xw₁ * w₂.val k xw₂ * innerProd Φ₁.rowBody Φ₂.rowBody m (pairT j x₁) (pairT k x₂)) := by
  let P := pairT m (pairT (pairT xw₁ x₁) (pairT xw₂ x₂))
  have hm : Γ ⊢[PRAAx] fstT P ≐ m := fst_pair _ _
  have hp₁ : Γ ⊢[PRAAx] fstT (sndT P) ≐ pairT xw₁ x₁ :=
    (congrFst (snd_pair _ _)).eqTrans (fst_pair _ _)
  have hp₂ : Γ ⊢[PRAAx] sndT (sndT P) ≐ pairT xw₂ x₂ :=
    (congrSnd (snd_pair _ _)).eqTrans (snd_pair _ _)
  have hxw₁ : Γ ⊢[PRAAx] fstT (fstT (sndT P)) ≐ xw₁ :=
    (congrFst hp₁).eqTrans (fst_pair _ _)
  have hx₁ : Γ ⊢[PRAAx] sndT (fstT (sndT P)) ≐ x₁ :=
    (congrSnd hp₁).eqTrans (snd_pair _ _)
  have hxw₂ : Γ ⊢[PRAAx] fstT (sndT (sndT P)) ≐ xw₂ :=
    (congrFst hp₂).eqTrans (fst_pair _ _)
  have hx₂ : Γ ⊢[PRAAx] sndT (sndT (sndT P)) ≐ x₂ :=
    (congrSnd hp₂).eqTrans (snd_pair _ _)
  have heq_w₁ : Γ ⊢[PRAAx] ZT.eq (w₁.val j (fstT (fstT (sndT P)))) (w₁.val j xw₁) :=
    ZT.eq_of_parts (congrInst2 w₁.pos (.eqRefl j) hxw₁) (congrInst2 w₁.neg (.eqRefl j) hxw₁)
  have heq_w₂ : Γ ⊢[PRAAx] ZT.eq (w₂.val k (fstT (sndT (sndT P)))) (w₂.val k xw₂) :=
    ZT.eq_of_parts (congrInst2 w₂.pos (.eqRefl k) hxw₂) (congrInst2 w₂.neg (.eqRefl k) hxw₂)
  have heq_ip : Γ ⊢[PRAAx] ZT.eq
      ((pairProdZB Φ₁.rowBody Φ₂.rowBody).sum (fstT P)
        (pairT (pairT j (sndT (fstT (sndT P)))) (pairT k (sndT (sndT (sndT P))))))
      (innerProd Φ₁.rowBody Φ₂.rowBody m (pairT j x₁) (pairT k x₂)) :=
    ZT.eq_of_parts
      (congrAp2 (sumF (pairProdZB Φ₁.rowBody Φ₂.rowBody).pos) hm
        (congrPairT (congrPairT (.eqRefl j) hx₁) (congrPairT (.eqRefl k) hx₂)))
      (congrAp2 (sumF (pairProdZB Φ₁.rowBody Φ₂.rowBody).neg) hm
        (congrPairT (congrPairT (.eqRefl j) hx₁) (congrPairT (.eqRefl k) hx₂)))
  apply ZT.derive
  have hdef : (gramEntryZB3 w₁ w₂ Φ₁ Φ₂).val j k P =
      (w₁.val j (fstT (fstT (sndT P))) * w₂.val k (fstT (sndT (sndT P)))) *
      (pairProdZB Φ₁.rowBody Φ₂.rowBody).sum (fstT P)
        (pairT (pairT j (sndT (fstT (sndT P)))) (pairT k (sndT (sndT (sndT P))))) := by
    have hmul : ∀ (a b : ZT 3),
        (⟨Syn.subst ![j, k, P] (a * b).pos, Syn.subst ![j, k, P] (a * b).neg⟩ : ZT n) =
          ⟨Syn.subst ![j, k, P] a.pos, Syn.subst ![j, k, P] a.neg⟩ *
          ⟨Syn.subst ![j, k, P] b.pos, Syn.subst ![j, k, P] b.neg⟩ := fun a b =>
      ZT.subst_mul (σ := ![j, k, P]) a b
    dsimp only [gramEntryZB3, ZB3.val, inst3]
    rw [hmul, hmul]
    simp only [ZB.val, ZB.sum, subst_inst2, subst_fstT, subst_sndT, subst_pairT, subst_ap2,
      Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, vec3_two]
  rw [hdef, ZT.toZ_mul, ZT.toZ_mul, ZT.toZ_mul, ZT.toZ_mul,
    ZT.toZ_eq heq_w₁, ZT.toZ_eq heq_w₂, ZT.toZ_eq heq_ip]

/-- Explicit `ZB3` for Stage-1 Fubini exchange of `g < m` and `j < K₁`. -/
private def outerFubiniZB3 (w₁ w₂ : ZB) (Φ₁ Φ₂ : ZB3) : ZB3 :=
  let K₂ : PTm 3 := fstT (var 2)
  let p₁ : PTm 3 := fstT (sndT (var 2))
  let p₂ : PTm 3 := sndT (sndT (var 2))
  let prod := (weightedFamilyTermZB3 w₁ Φ₁).val (var 1) (var 0) p₁ *
    (weightedFamilyZB w₂ Φ₂).val (var 0) (pairT K₂ p₂)
  ⟨prod.pos, prod.neg⟩

private theorem outerFubiniZB3_val (w₁ w₂ : ZB) (Φ₁ Φ₂ : ZB3) (g j K₂ xw₁ x₁ xw₂ x₂ : PTm n) :
    Γ ⊢[PRAAx] ZT.eq
      ((outerFubiniZB3 w₁ w₂ Φ₁ Φ₂).val g j (pairT K₂ (pairT (pairT xw₁ x₁) (pairT xw₂ x₂))))
      (w₁.val j xw₁ * Φ₁.val j g x₁ * (weightedFamilyZB w₂ Φ₂).val g (pairT K₂ (pairT xw₂ x₂))) := by
  let P := pairT K₂ (pairT (pairT xw₁ x₁) (pairT xw₂ x₂))
  have hK₂ : Γ ⊢[PRAAx] fstT P ≐ K₂ := fst_pair _ _
  have hp₁ : Γ ⊢[PRAAx] fstT (sndT P) ≐ pairT xw₁ x₁ :=
    (congrFst (snd_pair _ _)).eqTrans (fst_pair _ _)
  have hp₂ : Γ ⊢[PRAAx] sndT (sndT P) ≐ pairT xw₂ x₂ :=
    (congrSnd (snd_pair _ _)).eqTrans (snd_pair _ _)
  have hdef : (outerFubiniZB3 w₁ w₂ Φ₁ Φ₂).val g j P =
      (weightedFamilyTermZB3 w₁ Φ₁).val j g (fstT (sndT P)) *
      (weightedFamilyZB w₂ Φ₂).val g (pairT (fstT P) (sndT (sndT P))) := by
    have hmul : ∀ (a b : ZT 3),
        (⟨Syn.subst ![g, j, P] (a * b).pos, Syn.subst ![g, j, P] (a * b).neg⟩ : ZT n) =
          ⟨Syn.subst ![g, j, P] a.pos, Syn.subst ![g, j, P] a.neg⟩ *
          ⟨Syn.subst ![g, j, P] b.pos, Syn.subst ![g, j, P] b.neg⟩ := fun a b =>
      ZT.subst_mul (σ := ![g, j, P]) a b
    change (⟨Syn.subst ![g, j, P] (outerFubiniZB3 w₁ w₂ Φ₁ Φ₂).pos,
      Syn.subst ![g, j, P] (outerFubiniZB3 w₁ w₂ Φ₁ Φ₂).neg⟩ : ZT n) = _
    dsimp only [outerFubiniZB3]
    rw [hmul]
    simp only [ZB3.val, ZB.val, subst_inst3, subst_inst2, subst_fstT, subst_sndT, subst_pairT,
      Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, vec3_two]
  have h1 : Γ ⊢[PRAAx] ZT.eq ((weightedFamilyTermZB3 w₁ Φ₁).val j g (fstT (sndT P)))
      ((weightedFamilyTermZB3 w₁ Φ₁).val j g (pairT xw₁ x₁)) :=
    ZT.eq_of_parts (congrInst3 _ (.eqRefl j) (.eqRefl g) hp₁)
      (congrInst3 _ (.eqRefl j) (.eqRefl g) hp₁)
  have h2 : Γ ⊢[PRAAx] ZT.eq
      ((weightedFamilyZB w₂ Φ₂).val g (pairT (fstT P) (sndT (sndT P))))
      ((weightedFamilyZB w₂ Φ₂).val g (pairT K₂ (pairT xw₂ x₂))) :=
    ZT.eq_of_parts
      (congrInst2 _ (.eqRefl g) (congrPairT hK₂ hp₂))
      (congrInst2 _ (.eqRefl g) (congrPairT hK₂ hp₂))
  have hw₁ := weightedFamilyTermZB3_val (Γ := Γ) w₁ Φ₁ j g xw₁ x₁
  apply ZT.derive
  rw [hdef, ZT.toZ_mul, ZT.toZ_eq h1, ZT.toZ_eq hw₁, ZT.toZ_eq h2, ZT.toZ_mul, ZT.toZ_mul, ZT.toZ_mul]

/-- Explicit `ZB3` for Stage-2 Fubini exchange of `g < m` and `k < K₂` (with `j` fixed). -/
private def innerFubiniZB3 (w₂ : ZB) (Φ₁ Φ₂ : ZB3) : ZB3 :=
  let j : PTm 3 := fstT (var 2)
  let x₁ : PTm 3 := fstT (sndT (var 2))
  let p₂ : PTm 3 := sndT (sndT (var 2))
  let prod := Φ₁.val j (var 0) x₁ * (weightedFamilyTermZB3 w₂ Φ₂).val (var 1) (var 0) p₂
  ⟨prod.pos, prod.neg⟩

private theorem innerFubiniZB3_val (w₂ : ZB) (Φ₁ Φ₂ : ZB3) (g k j x₁ xw₂ x₂ : PTm n) :
    Γ ⊢[PRAAx] ZT.eq
      ((innerFubiniZB3 w₂ Φ₁ Φ₂).val g k (pairT j (pairT x₁ (pairT xw₂ x₂))))
      (w₂.val k xw₂ * (Φ₁.val j g x₁ * Φ₂.val k g x₂)) := by
  let P := pairT j (pairT x₁ (pairT xw₂ x₂))
  have hj : Γ ⊢[PRAAx] fstT P ≐ j := fst_pair _ _
  have hx₁ : Γ ⊢[PRAAx] fstT (sndT P) ≐ x₁ := (congrFst (snd_pair _ _)).eqTrans (fst_pair _ _)
  have hp₂ : Γ ⊢[PRAAx] sndT (sndT P) ≐ pairT xw₂ x₂ :=
    (congrSnd (snd_pair _ _)).eqTrans (snd_pair _ _)
  have hdef : (innerFubiniZB3 w₂ Φ₁ Φ₂).val g k P =
      Φ₁.val (fstT P) g (fstT (sndT P)) *
      (weightedFamilyTermZB3 w₂ Φ₂).val k g (sndT (sndT P)) := by
    have hmul : ∀ (a b : ZT 3),
        (⟨Syn.subst ![g, k, P] (a * b).pos, Syn.subst ![g, k, P] (a * b).neg⟩ : ZT n) =
          ⟨Syn.subst ![g, k, P] a.pos, Syn.subst ![g, k, P] a.neg⟩ *
          ⟨Syn.subst ![g, k, P] b.pos, Syn.subst ![g, k, P] b.neg⟩ := fun a b =>
      ZT.subst_mul (σ := ![g, k, P]) a b
    change (⟨Syn.subst ![g, k, P] (innerFubiniZB3 w₂ Φ₁ Φ₂).pos,
      Syn.subst ![g, k, P] (innerFubiniZB3 w₂ Φ₁ Φ₂).neg⟩ : ZT n) = _
    dsimp only [innerFubiniZB3]
    rw [hmul]
    simp only [ZB3.val, subst_inst3, subst_fstT, subst_sndT, Syn.subst_var,
      Matrix.cons_val_zero, Matrix.cons_val_one, vec3_two]
  have h1 : Γ ⊢[PRAAx] ZT.eq (Φ₁.val (fstT P) g (fstT (sndT P))) (Φ₁.val j g x₁) :=
    ZT.eq_of_parts (congrInst3 _ hj (.eqRefl g) hx₁) (congrInst3 _ hj (.eqRefl g) hx₁)
  have h2 : Γ ⊢[PRAAx] ZT.eq ((weightedFamilyTermZB3 w₂ Φ₂).val k g (sndT (sndT P)))
      ((weightedFamilyTermZB3 w₂ Φ₂).val k g (pairT xw₂ x₂)) :=
    ZT.eq_of_parts (congrInst3 _ (.eqRefl k) (.eqRefl g) hp₂)
      (congrInst3 _ (.eqRefl k) (.eqRefl g) hp₂)
  have hw₂ := weightedFamilyTermZB3_val (Γ := Γ) w₂ Φ₂ k g xw₂ x₂
  apply ZT.derive
  rw [hdef, ZT.toZ_mul, ZT.toZ_eq h1, ZT.toZ_eq h2, ZT.toZ_eq hw₂,
    ZT.toZ_mul, ZT.toZ_mul, ZT.toZ_mul]
  ring

/-- **Bilinear Gram expansion**: the inner product of two weighted packet families equals the
double sum of `w₁(j) * w₂(k) * ⟨Φ₁(j), Φ₂(k)⟩_m`. -/
theorem packet_bilinear_gram_expansion (w₁ w₂ : ZB) (Φ₁ Φ₂ : ZB3)
    (K₁ K₂ m xw₁ x₁ xw₂ x₂ : PTm n) :
    Γ ⊢[PRAAx] ZT.eq
      (innerProd (weightedFamilyZB w₁ Φ₁) (weightedFamilyZB w₂ Φ₂) m
        (pairT K₁ (pairT xw₁ x₁)) (pairT K₂ (pairT xw₂ x₂)))
      ((gramEntryZB3 w₁ w₂ Φ₁ Φ₂).rows.sum K₁
        (pairT K₂ (pairT m (pairT (pairT xw₁ x₁) (pairT xw₂ x₂))))) := by
  let A₁ := outerFubiniZB3 w₁ w₂ Φ₁ Φ₂
  let P₁ := pairT K₂ (pairT (pairT xw₁ x₁) (pairT xw₂ x₂))
  have hfub₁ := ZB3.toZ_fubini (Γ := Γ) A₁ m K₁ P₁
  have hL : ZT.toZ Γ (innerProd (weightedFamilyZB w₁ Φ₁) (weightedFamilyZB w₂ Φ₂) m
      (pairT K₁ (pairT xw₁ x₁)) (pairT K₂ (pairT xw₂ x₂))) =
      ZT.toZ Γ (A₁.rows.sum m (pairT K₁ P₁)) := by
    refine ZB.toZ_sum_congr (pairProdZB (weightedFamilyZB w₁ Φ₁) (weightedFamilyZB w₂ Φ₂))
      A₁.rows (pairT (pairT K₁ (pairT xw₁ x₁)) (pairT K₂ (pairT xw₂ x₂))) (pairT K₁ P₁) m ?_
    ipra_enter [_hg] using [ZB.subst_val, subst_pairT]
    let S (v : PTm n) := Syn.subst (fun i => var i.succ) v
    let Δ := lt (var 0) (S m) :: Γ.map Fm.shift
    have hpp := pairProdZB_val (Γ := Δ) (weightedFamilyZB w₁ Φ₁) (weightedFamilyZB w₂ Φ₂)
      (var 0) (pairT (S K₁) (pairT (S xw₁) (S x₁))) (pairT (S K₂) (pairT (S xw₂) (S x₂)))
    have hcv := (weightedFamilyTermZB3 w₁ Φ₁).cols_val (Γ := Δ)
      (var 0) (S K₁) (pairT (S xw₁) (S x₁))
    have hrv := A₁.rows_val (Γ := Δ) (var 0) (S K₁) (S P₁)
    have hsc := ZB.toZ_sum_scale (Γ := Δ) A₁.rowBody (weightedFamilyTermZB3 w₁ Φ₁).colBody
      ((weightedFamilyZB w₂ Φ₂).val (var 0) (pairT (S K₂) (pairT (S xw₂) (S x₂))))
      (S K₁) (pairT (var 0) (S P₁)) (pairT (var 0) (pairT (S xw₁) (S x₁))) ?_
    · apply ZT.derive
      dsimp only [weightedFamilyZB] at hpp hsc ⊢
      rw [ZT.toZ_eq hpp, ZT.toZ_mul, ZT.toZ_eq hcv, ZT.toZ_eq hrv, hsc]
      ring
    · ipra_enter [_hj] using [ZB.subst_val, subst_pairT, ZT.subst_mul]
      let S2 (v : PTm (n + 1)) := Syn.subst (fun i => var i.succ) v
      let Δ2 := lt (var 0) (S2 (S K₁)) :: Δ.map Fm.shift
      have hrb := A₁.rowBody_val (Γ := Δ2) (var 1) (var 0) (S2 (S P₁))
      have ho := outerFubiniZB3_val (Γ := Δ2) w₁ w₂ Φ₁ Φ₂ (var 1) (var 0)
        (S2 (S K₂)) (S2 (S xw₁)) (S2 (S x₁))
        (S2 (S xw₂)) (S2 (S x₂))
      have hcb := (weightedFamilyTermZB3 w₁ Φ₁).colBody_val (Γ := Δ2) (var 0) (var 1)
        (pairT (S2 (S xw₁)) (S2 (S x₁)))
      have hw := weightedFamilyTermZB3_val (Γ := Δ2) w₁ Φ₁ (var 0) (var 1)
        (S2 (S xw₁)) (S2 (S x₁))
      have hP1 : S2 (S P₁) = pairT (S2 (S K₂))
          (pairT (pairT (S2 (S xw₁)) (S2 (S x₁))) (pairT (S2 (S xw₂)) (S2 (S x₂)))) := by
        simp only [P₁, S, S2, subst_pairT]
      apply ZT.derive
      rw [ZT.toZ_eq hrb, hP1]
      dsimp only [A₁]
      rw [ZT.toZ_eq ho, ZT.toZ_mul, ZT.toZ_mul, ZT.toZ_mul, ZT.toZ_eq hcb, ZT.toZ_eq hw, ZT.toZ_mul]
      ring
  have hR : ZT.toZ Γ (A₁.cols.sum K₁ (pairT m P₁)) =
      ZT.toZ Γ ((gramEntryZB3 w₁ w₂ Φ₁ Φ₂).rows.sum K₁
        (pairT K₂ (pairT m (pairT (pairT xw₁ x₁) (pairT xw₂ x₂))))) := by
    refine ZB.toZ_sum_congr A₁.cols (gramEntryZB3 w₁ w₂ Φ₁ Φ₂).rows
      (pairT m P₁) (pairT K₂ (pairT m (pairT (pairT xw₁ x₁) (pairT xw₂ x₂)))) K₁ ?_
    ipra_enter [_hj] using [ZB.subst_val, subst_pairT]
    let S (v : PTm n) := Syn.subst (fun i => var i.succ) v
    let Δ := lt (var 0) (S K₁) :: Γ.map Fm.shift
    let A₂ := innerFubiniZB3 w₂ Φ₁ Φ₂
    let P₂ := pairT (var 0) (pairT (S x₁) (pairT (S xw₂) (S x₂)))
    have hfub₂ := ZB3.toZ_fubini (Γ := Δ) A₂ (S m) (S K₂) P₂
    have hcv₁ := A₁.cols_val (Γ := Δ) (var 0) (S m) (S P₁)
    have hsc₁ := ZB.toZ_sum_scale (Γ := Δ) A₁.colBody A₂.rows (w₁.val (var 0) (S xw₁))
      (S m) (pairT (var 0) (S P₁)) (pairT (S K₂) P₂) ?_
    · have hrvG := (gramEntryZB3 w₁ w₂ Φ₁ Φ₂).rows_val (Γ := Δ) (var 0) (S K₂)
        (pairT (S m) (pairT (pairT (S xw₁) (S x₁)) (pairT (S xw₂) (S x₂))))
      have hscG := ZB.toZ_sum_scale (Γ := Δ) (gramEntryZB3 w₁ w₂ Φ₁ Φ₂).rowBody A₂.cols
        (w₁.val (var 0) (S xw₁)) (S K₂)
        (pairT (var 0) (pairT (S m) (pairT (pairT (S xw₁) (S x₁)) (pairT (S xw₂) (S x₂)))))
        (pairT (S m) P₂) ?_
      · apply ZT.derive
        rw [ZT.toZ_eq hcv₁, hsc₁, hfub₂, ZT.toZ_eq hrvG, hscG]
      · ipra_enter [_hk] using [ZB.subst_val, subst_pairT, ZT.subst_mul]
        let S2 (v : PTm (n + 1)) := Syn.subst (fun i => var i.succ) v
        let Δ2 := lt (var 0) (S2 (S K₂)) :: Δ.map Fm.shift
        have hrbG := (gramEntryZB3 w₁ w₂ Φ₁ Φ₂).rowBody_val (Γ := Δ2) (var 1) (var 0)
          (pairT (S2 (S m)) (pairT (pairT (S2 (S xw₁)) (S2 (S x₁)))
            (pairT (S2 (S xw₂)) (S2 (S x₂)))))
        have hge := gramEntryZB3_val (Γ := Δ2) w₁ w₂ Φ₁ Φ₂ (var 1) (var 0)
          (S2 (S m)) (S2 (S xw₁)) (S2 (S x₁))
          (S2 (S xw₂)) (S2 (S x₂))
        have hcv₂ := A₂.cols_val (Γ := Δ2) (var 0) (S2 (S m)) (S2 P₂)
        have hsc₂ := ZB.toZ_sum_scale (Γ := Δ2) A₂.colBody (pairProdZB Φ₁.rowBody Φ₂.rowBody)
          (w₂.val (var 0) (S2 (S xw₂))) (S2 (S m))
          (pairT (var 0) (S2 P₂))
          (pairT (pairT (var 1) (S2 (S x₁))) (pairT (var 0) (S2 (S x₂)))) ?_
        · apply ZT.derive
          rw [ZT.toZ_eq hrbG, ZT.toZ_eq hge, ZT.toZ_mul, ZT.toZ_mul, ZT.toZ_mul, ZT.toZ_eq hcv₂, hsc₂]
          dsimp only [innerProd]
          ring
        · ipra_enter [_hg] using [ZB.subst_val, subst_pairT, ZT.subst_mul]
          let S3 (v : PTm (n + 1 + 1)) := Syn.subst (fun i => var i.succ) v
          let Δ3 := lt (var 0) (S3 (S2 (S m))) :: Δ2.map Fm.shift
          have hcb₂ := A₂.colBody_val (Γ := Δ3) (var 0) (var 1) (S3 (S2 P₂))
          have hi₂ := innerFubiniZB3_val (Γ := Δ3) w₂ Φ₁ Φ₂ (var 0) (var 1)
            (var 2) (S3 (S2 (S x₁)))
            (S3 (S2 (S xw₂))) (S3 (S2 (S x₂)))
          have hpp := pairProdZB_val (Γ := Δ3) Φ₁.rowBody Φ₂.rowBody (var 0)
            (pairT (var 2) (S3 (S2 (S x₁))))
            (pairT (var 1) (S3 (S2 (S x₂))))
          have hrb₁ := Φ₁.rowBody_val (Γ := Δ3) (var 2) (var 0)
            (S3 (S2 (S x₁)))
          have hrb₂ := Φ₂.rowBody_val (Γ := Δ3) (var 1) (var 0)
            (S3 (S2 (S x₂)))
          have hP2 : S3 (S2 P₂) = pairT (var 2)
              (pairT (S3 (S2 (S x₁))) (pairT (S3 (S2 (S xw₂))) (S3 (S2 (S x₂))))) := by
            simp only [P₂, S, S2, S3, subst_pairT, Syn.subst_var]
            rfl
          apply ZT.derive
          rw [ZT.toZ_eq hcb₂, hP2]
          dsimp only [A₂]
          rw [ZT.toZ_eq hi₂, ZT.toZ_mul, ZT.toZ_mul, ZT.toZ_mul, ZT.toZ_eq hpp, ZT.toZ_mul,
            ZT.toZ_eq hrb₁, ZT.toZ_eq hrb₂]
    · ipra_enter [_hg] using [ZB.subst_val, subst_pairT, ZT.subst_mul]
      let S2 (v : PTm (n + 1)) := Syn.subst (fun i => var i.succ) v
      let Δ2 := lt (var 0) (S2 (S m)) :: Δ.map Fm.shift
      have hcb₁ := A₁.colBody_val (Γ := Δ2) (var 0) (var 1) (S2 (S P₁))
      have ho := outerFubiniZB3_val (Γ := Δ2) w₁ w₂ Φ₁ Φ₂ (var 0) (var 1)
        (S2 (S K₂)) (S2 (S xw₁)) (S2 (S x₁))
        (S2 (S xw₂)) (S2 (S x₂))
      have hrv₂ := A₂.rows_val (Γ := Δ2) (var 0) (S2 (S K₂)) (S2 P₂)
      have hcvW := (weightedFamilyTermZB3 w₂ Φ₂).cols_val (Γ := Δ2) (var 0)
        (S2 (S K₂)) (pairT (S2 (S xw₂)) (S2 (S x₂)))
      have hcongr₂ : ZT.toZ Δ2 (A₂.rowBody.sum (S2 (S K₂)) (pairT (var 0) (S2 P₂))) =
          ZT.toZ Δ2 (Φ₁.val (var 1) (var 0) (S2 (S x₁)) *
            (weightedFamilyTermZB3 w₂ Φ₂).colBody.sum (S2 (S K₂))
              (pairT (var 0) (pairT (S2 (S xw₂)) (S2 (S x₂))))) := by
        have hsc2 := ZB.toZ_sum_scale (Γ := Δ2) A₂.rowBody (weightedFamilyTermZB3 w₂ Φ₂).colBody
          (Φ₁.val (var 1) (var 0) (S2 (S x₁))) (S2 (S K₂))
          (pairT (var 0) (S2 P₂))
          (pairT (var 0) (pairT (S2 (S xw₂)) (S2 (S x₂)))) ?_
        · rw [ZT.toZ_mul, hsc2]
        · ipra_enter [_hk] using [ZB.subst_val, subst_pairT, ZT.subst_mul]
          let S3 (v : PTm (n + 1 + 1)) := Syn.subst (fun i => var i.succ) v
          let Δ3 := lt (var 0) (S3 (S2 (S K₂))) :: Δ2.map Fm.shift
          have hrb₂ := A₂.rowBody_val (Γ := Δ3) (var 1) (var 0) (S3 (S2 P₂))
          have hi₂ := innerFubiniZB3_val (Γ := Δ3) w₂ Φ₁ Φ₂ (var 1) (var 0)
            (var 2) (S3 (S2 (S x₁)))
            (S3 (S2 (S xw₂))) (S3 (S2 (S x₂)))
          have hcbW := (weightedFamilyTermZB3 w₂ Φ₂).colBody_val (Γ := Δ3) (var 0) (var 1)
            (pairT (S3 (S2 (S xw₂))) (S3 (S2 (S x₂))))
          have hw₂ := weightedFamilyTermZB3_val (Γ := Δ3) w₂ Φ₂ (var 0) (var 1)
            (S3 (S2 (S xw₂))) (S3 (S2 (S x₂)))
          have hP2 : S3 (S2 P₂) = pairT (var 2)
              (pairT (S3 (S2 (S x₁))) (pairT (S3 (S2 (S xw₂))) (S3 (S2 (S x₂))))) := by
            simp only [P₂, S, S2, S3, subst_pairT, Syn.subst_var]
            rfl
          have hφ1 : ZT.subst (fun i => var i.succ) (Φ₁.val (var 1) (var 0) (S2 (S x₁))) =
              Φ₁.val (var 2) (var 1) (S3 (S2 (S x₁))) := by
            simp only [ZB3.val, ZT.subst, subst_inst3, Syn.subst_var, S3]
            rfl
          apply ZT.derive
          rw [ZT.toZ_eq hrb₂, hP2]
          dsimp only [A₂]
          rw [ZT.toZ_eq hi₂, ZT.toZ_mul, ZT.toZ_mul, hφ1, ZT.toZ_mul, ZT.toZ_eq hcbW, ZT.toZ_eq hw₂,
            ZT.toZ_mul]
          ring
      have hP1 : S2 (S P₁) = pairT (S2 (S K₂))
          (pairT (pairT (S2 (S xw₁)) (S2 (S x₁))) (pairT (S2 (S xw₂)) (S2 (S x₂)))) := by
        simp only [P₁, S, S2, subst_pairT]
      apply ZT.derive
      dsimp only [weightedFamilyZB] at ho
      rw [ZT.toZ_eq hcb₁, hP1]
      dsimp only [A₁]
      rw [ZT.toZ_eq ho, ZT.toZ_mul, ZT.toZ_mul, ZT.toZ_mul, ZT.toZ_eq hrv₂, hcongr₂,
        ZT.toZ_mul, ZT.toZ_eq hcvW]
      ring
  apply ZT.derive
  rw [hL, hfub₁, hR]

private theorem subst_isOrderPairConst {k r : ℕ} (σ : Fin k → PTm r)
    (Ξ₁ Ξ₂ : ZB3) (B₁ B₂ m x₁ x₂ : PTm k) (Δ : ZT k) :
    (isOrderPairConst Ξ₁ Ξ₂ B₁ B₂ m x₁ x₂ Δ).subst σ =
      isOrderPairConst Ξ₁ Ξ₂ (Syn.subst σ B₁) (Syn.subst σ B₂) (Syn.subst σ m)
        (Syn.subst σ x₁) (Syn.subst σ x₂) (Δ.subst σ) := by
  simp only [isOrderPairConst, innerProd, Fm.subst_all, Fm.subst_imp, subst_lt, ZT.subst_eq,
    ZB.subst_sum, subst_pairT, Syn.subst_var, Syn.up_zero, subst_up2_one,
    Syn.shift, Syn.subst_subst, subst_up_shift_fun, subst_up2_shift2_fun]
  simp only [ZT.subst, Syn.subst_subst, Syn.subst_var, subst_up2_shift2_fun]

private theorem isOrderPairConst_at {Ξ₁ Ξ₂ : ZB3} {B₁ B₂ m x₁ x₂ u v : PTm n} {Δ : ZT n}
    (h : Γ ⊢[PRAAx] isOrderPairConst Ξ₁ Ξ₂ B₁ B₂ m x₁ x₂ Δ)
    (hu : Γ ⊢[PRAAx] lt u B₁) (hv : Γ ⊢[PRAAx] lt v B₂) :
    Γ ⊢[PRAAx] ZT.eq (innerProd Ξ₁.rowBody Ξ₂.rowBody m (pairT u x₁) (pairT v x₂)) Δ := by
  have h1 : Γ ⊢[PRAAx] lt u B₁ ⟶
      Fm.all (lt (var 0) (Syn.subst (fun i => var i.succ) B₂) ⟶
        ZT.eq (innerProd Ξ₁.rowBody Ξ₂.rowBody (Syn.subst (fun i => var i.succ) m)
          (pairT (Syn.subst (fun i => var i.succ) u) (Syn.subst (fun i => var i.succ) x₁))
          (pairT (var 0) (Syn.subst (fun i => var i.succ) x₂)))
          (Δ.subst (fun i => var i.succ))) := by
    have e := Prf.allE u h
    simp only [innerProd, Fm.subst_imp, Fm.subst_all, subst_lt, ZT.subst_eq,
      ZB.subst_sum, subst_pairT, Syn.subst_var, Syn.up_zero, up_inst_one, Syn.inst_zero,
      Syn.shift, Syn.subst_subst, subst_inst_var_succ, subst_up_inst_shift2'] at e
    have hΔ : (Δ.subst (fun i => var i.succ.succ)).subst (Syn.up (Syn.inst u)) =
        Δ.subst (fun i => var i.succ) := by
      simp only [ZT.subst, Syn.subst_subst, Syn.subst_var, subst_up_inst_shift2']
    rw [hΔ] at e
    exact e
  have h2 := h1.impE hu
  have h3 : Γ ⊢[PRAAx] lt v B₂ ⟶
      ZT.eq (innerProd Ξ₁.rowBody Ξ₂.rowBody m (pairT u x₁) (pairT v x₂)) Δ := by
    have e := Prf.allE v h2
    simp only [innerProd, Fm.subst_imp, subst_lt, ZT.subst_eq, ZB.subst_sum, subst_pairT,
      Syn.subst_var, Syn.inst_zero, Syn.subst_subst, subst_inst_var_succ] at e
    have hΔ : (Δ.subst (fun i => var i.succ)).subst (Syn.inst v) = Δ := by
      simp only [ZT.subst, Syn.subst_subst, Syn.subst_var, subst_inst_var_succ]
    rw [hΔ] at e
    exact e
  exact h3.impE hv

/-- **Cleared Gram matrix for order-averaged flags**: if every pair `(π, σ)` gives pairing `Δ`,
the pairing of the `B₁`- and `B₂`-order averages equals `B₁ * B₂ * Δ`. -/
theorem orderAvg_cleared_gram (Ξ₁ Ξ₂ : ZB3) {B₁ B₂ m x₁ x₂ : PTm n} {Δ : ZT n}
    (hpair : Γ ⊢[PRAAx] isOrderPairConst Ξ₁ Ξ₂ B₁ B₂ m x₁ x₂ Δ) :
    Γ ⊢[PRAAx] ZT.eq (innerProd (orderAvgZB Ξ₁) (orderAvgZB Ξ₂) m (pairT B₁ x₁) (pairT B₂ x₂))
      (ZT.ofNat (B₁ * B₂) * Δ) := by
  have heq_f : ∀ {k : ℕ} {Γ' : List (Fm PTm k)} (Ξ : ZB3) (g B x : PTm k),
      Γ' ⊢[PRAAx] ZT.eq ((weightedFamilyZB constOneZB Ξ).val g (pairT B (pairT zero x)))
        ((orderAvgZB Ξ).val g (pairT B x)) := fun {k} {Γ'} Ξ g B x => by
    have hc₁ := (weightedFamilyTermZB3 constOneZB Ξ).cols_val (Γ := Γ') g B (pairT zero x)
    have hc₂ := Ξ.cols_val (Γ := Γ') g B x
    apply ZT.derive
    dsimp only [weightedFamilyZB, orderAvgZB]
    rw [ZT.toZ_eq hc₁, ZT.toZ_eq hc₂]
    refine ZB.toZ_sum_congr (weightedFamilyTermZB3 constOneZB Ξ).colBody Ξ.colBody
      (pairT g (pairT zero x)) (pairT g x) B ?_
    ipra_enter [_hπ] using [ZB.subst_val, subst_pairT]
    let S (v : PTm k) := Syn.subst (fun i => var i.succ) v
    let Δ' := lt (var 0) (S B) :: Γ'.map Fm.shift
    have hb₁ := (weightedFamilyTermZB3 constOneZB Ξ).colBody_val (Γ := Δ')
      (var 0) (S g) (pairT zero (S x))
    have hw := weightedFamilyTermZB3_val (Γ := Δ') constOneZB Ξ (var 0) (S g) zero (S x)
    have h1 := constOneZB_val (Γ := Δ') (var 0) zero
    have hb₂ := Ξ.colBody_val (Γ := Δ') (var 0) (S g) (S x)
    apply ZT.derive
    rw [ZT.toZ_eq hb₁, ZT.toZ_eq hw, ZT.toZ_mul, ZT.toZ_eq h1, zt_toZ_ofNat_one, ZT.toZ_eq hb₂]
    ring
  have hbridge : ZT.toZ Γ (innerProd (orderAvgZB Ξ₁) (orderAvgZB Ξ₂) m (pairT B₁ x₁) (pairT B₂ x₂)) =
      ZT.toZ Γ (innerProd (weightedFamilyZB constOneZB Ξ₁) (weightedFamilyZB constOneZB Ξ₂) m
        (pairT B₁ (pairT zero x₁)) (pairT B₂ (pairT zero x₂))) := by
    refine ZB.toZ_sum_congr (pairProdZB (orderAvgZB Ξ₁) (orderAvgZB Ξ₂))
      (pairProdZB (weightedFamilyZB constOneZB Ξ₁) (weightedFamilyZB constOneZB Ξ₂))
      (pairT (pairT B₁ x₁) (pairT B₂ x₂))
      (pairT (pairT B₁ (pairT zero x₁)) (pairT B₂ (pairT zero x₂))) m ?_
    ipra_enter [_hg] using [ZB.subst_val, subst_pairT]
    let S (v : PTm n) := Syn.subst (fun i => var i.succ) v
    let Δ' := lt (var 0) (S m) :: Γ.map Fm.shift
    have hpp₁ := pairProdZB_val (Γ := Δ') (orderAvgZB Ξ₁) (orderAvgZB Ξ₂) (var 0)
      (pairT (S B₁) (S x₁)) (pairT (S B₂) (S x₂))
    have hpp₂ := pairProdZB_val (Γ := Δ') (weightedFamilyZB constOneZB Ξ₁) (weightedFamilyZB constOneZB Ξ₂)
      (var 0) (pairT (S B₁) (pairT zero (S x₁))) (pairT (S B₂) (pairT zero (S x₂)))
    have hf₁ := heq_f (Γ' := Δ') Ξ₁ (var 0) (S B₁) (S x₁)
    have hf₂ := heq_f (Γ' := Δ') Ξ₂ (var 0) (S B₂) (S x₂)
    apply ZT.derive
    rw [ZT.toZ_eq hpp₁, ZT.toZ_eq hpp₂, ZT.toZ_mul, ZT.toZ_mul, ZT.toZ_eq hf₁, ZT.toZ_eq hf₂]
  have hexp := packet_bilinear_gram_expansion (Γ := Γ) constOneZB constOneZB Ξ₁ Ξ₂ B₁ B₂ m zero x₁ zero x₂
  have houter := zb_sum_const (Γ := Γ) (gramEntryZB3 constOneZB constOneZB Ξ₁ Ξ₂).rows
    (ZT.ofNat B₂ * Δ) B₁ (pairT B₂ (pairT m (pairT (pairT zero x₁) (pairT zero x₂)))) ?_
  · apply ZT.derive
    rw [hbridge, ZT.toZ_eq hexp, ZT.toZ_eq houter, ZT.toZ_mul, ZT.toZ_mul, ZT.toZ_mul,
      zt_toZ_ofNat_mul]
    ring
  · ipra_enter [hπ] with [hpair] using [ZB.subst_val, subst_pairT, ZT.subst_mul, ZT.subst_ofNat,
      subst_isOrderPairConst]
    let S (v : PTm n) := Syn.subst (fun i => var i.succ) v
    let Δ' := lt (var 0) (S B₁) :: Γ.map Fm.shift
    have hrv := (gramEntryZB3 constOneZB constOneZB Ξ₁ Ξ₂).rows_val (Γ := Δ') (var 0) (S B₂)
      (pairT (S m) (pairT (pairT zero (S x₁)) (pairT zero (S x₂))))
    have hinner := zb_sum_const (Γ := Δ') (gramEntryZB3 constOneZB constOneZB Ξ₁ Ξ₂).rowBody
      (Δ.subst (fun i => var i.succ)) (S B₂)
      (pairT (var 0) (pairT (S m) (pairT (pairT zero (S x₁)) (pairT zero (S x₂))))) ?_
    · apply ZT.derive
      rw [ZT.toZ_eq hrv, ZT.toZ_eq hinner]
    · ipra_enter [hσ] with [hπ, hpair] using [ZB.subst_val, subst_pairT, subst_isOrderPairConst]
      let S2 (v : PTm (n + 1)) := Syn.subst (fun i => var i.succ) v
      let Δ2 := lt (var 0) (S2 (S B₂)) :: Δ'.map Fm.shift
      have hrb := (gramEntryZB3 constOneZB constOneZB Ξ₁ Ξ₂).rowBody_val (Γ := Δ2)
        (var 1) (var 0)
        (pairT (S2 (S m)) (pairT (pairT zero (S2 (S x₁))) (pairT zero (S2 (S x₂)))))
      have hge := gramEntryZB3_val (Γ := Δ2) constOneZB constOneZB Ξ₁ Ξ₂
        (var 1) (var 0) (S2 (S m))
        zero (S2 (S x₁)) zero (S2 (S x₂))
      have h1a := constOneZB_val (Γ := Δ2) (var 1) zero
      have h1b := constOneZB_val (Γ := Δ2) (var 0) zero
      have hdp := isOrderPairConst_at hpair hπ hσ
      apply ZT.derive
      rw [ZT.toZ_eq hrb, ZT.toZ_eq hge, ZT.toZ_mul, ZT.toZ_mul,
        ZT.toZ_eq h1a, ZT.toZ_eq h1b, zt_toZ_ofNat_one, ZT.toZ_eq hdp]
      ring

/-- Named predicate: every cross-pairing `⟨Φ₁(j), Φ₂(k)⟩_m` vanishes. -/
def isDisjointOrthogonal (Φ₁ Φ₂ : ZB3) (K₁ K₂ m x₁ x₂ : PTm n) : Fm PTm n :=
  Fm.all (lt (var 0) (Syn.shift K₁) ⟶
    Fm.all (lt (var 0) (Syn.shift (Syn.shift K₂)) ⟶
      ZT.eq (innerProd Φ₁.rowBody Φ₂.rowBody (Syn.shift (Syn.shift m))
        (pairT (var 1) (Syn.shift (Syn.shift x₁)))
        (pairT (var 0) (Syn.shift (Syn.shift x₂))))
        (ZT.ofNat zero)))

private theorem subst_isDisjointOrthogonal {k r : ℕ} (σ : Fin k → PTm r)
    (Φ₁ Φ₂ : ZB3) (K₁ K₂ m x₁ x₂ : PTm k) :
    (isDisjointOrthogonal Φ₁ Φ₂ K₁ K₂ m x₁ x₂).subst σ =
      isDisjointOrthogonal Φ₁ Φ₂ (Syn.subst σ K₁) (Syn.subst σ K₂) (Syn.subst σ m)
        (Syn.subst σ x₁) (Syn.subst σ x₂) := by
  simp only [isDisjointOrthogonal, innerProd, Fm.subst_all, Fm.subst_imp, subst_lt, ZT.subst_eq,
    ZT.subst_ofNat, PTm.subst_zero, ZB.subst_sum, subst_pairT, Syn.subst_var, Syn.up_zero,
    subst_up2_one, Syn.shift, Syn.subst_subst, subst_up_shift_fun, subst_up2_shift2_fun]

private theorem isDisjointOrthogonal_at {Φ₁ Φ₂ : ZB3} {K₁ K₂ m x₁ x₂ u v : PTm n}
    (h : Γ ⊢[PRAAx] isDisjointOrthogonal Φ₁ Φ₂ K₁ K₂ m x₁ x₂)
    (hu : Γ ⊢[PRAAx] lt u K₁) (hv : Γ ⊢[PRAAx] lt v K₂) :
    Γ ⊢[PRAAx] ZT.eq (innerProd Φ₁.rowBody Φ₂.rowBody m (pairT u x₁) (pairT v x₂)) (ZT.ofNat zero) := by
  have h1 : Γ ⊢[PRAAx] lt u K₁ ⟶
      Fm.all (lt (var 0) (Syn.subst (fun i => var i.succ) K₂) ⟶
        ZT.eq (innerProd Φ₁.rowBody Φ₂.rowBody (Syn.subst (fun i => var i.succ) m)
          (pairT (Syn.subst (fun i => var i.succ) u) (Syn.subst (fun i => var i.succ) x₁))
          (pairT (var 0) (Syn.subst (fun i => var i.succ) x₂)))
          (ZT.ofNat zero)) := by
    have e := Prf.allE u h
    simp only [innerProd, Fm.subst_imp, Fm.subst_all, subst_lt, ZT.subst_eq,
      ZT.subst_ofNat, PTm.subst_zero, ZB.subst_sum, subst_pairT, Syn.subst_var, Syn.up_zero,
      up_inst_one, Syn.inst_zero, Syn.shift, Syn.subst_subst, subst_inst_var_succ,
      subst_up_inst_shift2'] at e
    exact e
  have h2 := h1.impE hu
  have h3 : Γ ⊢[PRAAx] lt v K₂ ⟶
      ZT.eq (innerProd Φ₁.rowBody Φ₂.rowBody m (pairT u x₁) (pairT v x₂)) (ZT.ofNat zero) := by
    have e := Prf.allE v h2
    simp only [innerProd, Fm.subst_imp, subst_lt, ZT.subst_eq, ZT.subst_ofNat, PTm.subst_zero,
      ZB.subst_sum, subst_pairT, Syn.subst_var, Syn.inst_zero, Syn.subst_subst,
      subst_inst_var_succ] at e
    exact e
  exact h3.impE hv

/-- Named predicate: pairwise orthogonality with common squared norm `M`. -/
def isPairwiseOrthogonal (Φ : ZB3) (K m x : PTm n) (M : ZT n) : Fm PTm n :=
  Fm.all (lt (var 0) (Syn.shift K) ⟶
    ZT.eq (innerProd Φ.rowBody Φ.rowBody (Syn.shift m)
      (pairT (var 0) (Syn.shift x)) (pairT (var 0) (Syn.shift x)))
      (M.subst (fun i => var i.succ))) ⋏
  Fm.all (lt (var 0) (Syn.shift K) ⟶
    Fm.all (lt (var 0) (Syn.shift (Syn.shift K)) ⟶
      neg ((var 0 : PTm (n + 2)) ≐ var 1) ⟶
      ZT.eq (innerProd Φ.rowBody Φ.rowBody (Syn.shift (Syn.shift m))
        (pairT (var 1) (Syn.shift (Syn.shift x)))
        (pairT (var 0) (Syn.shift (Syn.shift x))))
        (ZT.ofNat zero)))

/-- Named predicate: identity value `Φ(j, e, x) = D(j, xd)` for every `j < K`. -/
def isIdentityValues (Φ : ZB3) (D : ZB) (K e x xd : PTm n) : Fm PTm n :=
  Fm.all (lt (var 0) (Syn.shift K) ⟶
    ZT.eq (Φ.val (var 0) (Syn.shift e) (Syn.shift x)) (D.val (var 0) (Syn.shift xd)))

/-- **Disjoint packet orthogonality**: weighted sums over disjoint orthogonal families have
zero inner product. -/
theorem disjoint_packets_orthogonal (w₁ w₂ : ZB) (Φ₁ Φ₂ : ZB3) {K₁ K₂ m xw₁ x₁ xw₂ x₂ : PTm n}
    (hdisj : Γ ⊢[PRAAx] isDisjointOrthogonal Φ₁ Φ₂ K₁ K₂ m x₁ x₂) :
    Γ ⊢[PRAAx] ZT.eq
      (innerProd (weightedFamilyZB w₁ Φ₁) (weightedFamilyZB w₂ Φ₂) m
        (pairT K₁ (pairT xw₁ x₁)) (pairT K₂ (pairT xw₂ x₂)))
      (ZT.ofNat zero) := by
  have hexp := packet_bilinear_gram_expansion (Γ := Γ) w₁ w₂ Φ₁ Φ₂ K₁ K₂ m xw₁ x₁ xw₂ x₂
  apply ZT.derive
  rw [ZT.toZ_eq hexp, zt_toZ_ofNat_zero]
  refine ZB.toZ_sum_zero_of_all (gramEntryZB3 w₁ w₂ Φ₁ Φ₂).rows K₁
    (pairT K₂ (pairT m (pairT (pairT xw₁ x₁) (pairT xw₂ x₂)))) ?_
  ipra_enter [hj] with [hdisj] using [ZB.subst_val, subst_pairT, subst_isDisjointOrthogonal]
  let S (v : PTm n) := Syn.subst (fun i => var i.succ) v
  let Δ := lt (var 0) (S K₁) :: Γ.map Fm.shift
  have hrv := (gramEntryZB3 w₁ w₂ Φ₁ Φ₂).rows_val (Γ := Δ) (var 0) (S K₂)
    (pairT (S m) (pairT (pairT (S xw₁) (S x₁)) (pairT (S xw₂) (S x₂))))
  apply ZT.derive
  rw [ZT.toZ_eq hrv, zt_toZ_ofNat_zero]
  refine ZB.toZ_sum_zero_of_all (gramEntryZB3 w₁ w₂ Φ₁ Φ₂).rowBody (S K₂)
    (pairT (var 0) (pairT (S m) (pairT (pairT (S xw₁) (S x₁)) (pairT (S xw₂) (S x₂))))) ?_
  ipra_enter [hk] with [hj, hdisj] using [ZB.subst_val, subst_pairT, subst_isDisjointOrthogonal]
  let S2 (v : PTm (n + 1)) := Syn.subst (fun i => var i.succ) v
  let Δ2 := lt (var 0) (S2 (S K₂)) :: Δ.map Fm.shift
  have hrb := (gramEntryZB3 w₁ w₂ Φ₁ Φ₂).rowBody_val (Γ := Δ2) (var 1) (var 0)
    (pairT (S2 (S m)) (pairT (pairT (S2 (S xw₁)) (S2 (S x₁)))
      (pairT (S2 (S xw₂)) (S2 (S x₂)))))
  have hge := gramEntryZB3_val (Γ := Δ2) w₁ w₂ Φ₁ Φ₂ (var 1) (var 0)
    (S2 (S m)) (S2 (S xw₁)) (S2 (S x₁))
    (S2 (S xw₂)) (S2 (S x₂))
  have hz := isDisjointOrthogonal_at hdisj hj hk
  apply ZT.derive
  rw [ZT.toZ_eq hrb, ZT.toZ_eq hge, ZT.toZ_mul, ZT.toZ_eq hz, zt_toZ_ofNat_zero]
  ring

private theorem subst_isPairwiseOrthogonal {k r : ℕ} (σ : Fin k → PTm r)
    (Φ : ZB3) (K m x : PTm k) (M : ZT k) :
    (isPairwiseOrthogonal Φ K m x M).subst σ =
      isPairwiseOrthogonal Φ (Syn.subst σ K) (Syn.subst σ m) (Syn.subst σ x) (M.subst σ) := by
  simp only [isPairwiseOrthogonal, innerProd, neg, Fm.subst_and, Fm.subst_all, Fm.subst_imp,
    Fm.subst_eq, Fm.subst_bot, subst_lt, ZT.subst_eq, ZT.subst_ofNat, PTm.subst_zero,
    ZB.subst_sum, subst_pairT, Syn.subst_var, Syn.up_zero, subst_up2_one, Syn.shift,
    Syn.subst_subst, subst_up_shift_fun, subst_up2_shift2_fun]
  simp only [ZT.subst, Syn.subst_subst, Syn.subst_var, subst_up_shift_fun]

private theorem isPairwiseOrthogonal_diag {Φ : ZB3} {K m x u : PTm n} {M : ZT n}
    (h : Γ ⊢[PRAAx] isPairwiseOrthogonal Φ K m x M) (hu : Γ ⊢[PRAAx] lt u K) :
    Γ ⊢[PRAAx] ZT.eq (innerProd Φ.rowBody Φ.rowBody m (pairT u x) (pairT u x)) M := by
  have h1 : Γ ⊢[PRAAx] lt u K ⟶
      ZT.eq (innerProd Φ.rowBody Φ.rowBody m (pairT u x) (pairT u x)) M := by
    have e := Prf.allE u h.andE₁
    simp only [innerProd, Fm.subst_imp, subst_lt, ZT.subst_eq, ZB.subst_sum, subst_pairT,
      Syn.subst_var, Syn.inst_zero, Syn.shift, Syn.subst_subst, subst_inst_var_succ] at e
    have hM : (M.subst (fun i => var i.succ)).subst (Syn.inst u) = M := by
      simp only [ZT.subst, Syn.subst_subst, Syn.subst_var, subst_inst_var_succ]
    rw [hM] at e
    exact e
  exact h1.impE hu

private theorem isPairwiseOrthogonal_ne {Φ : ZB3} {K m x u v : PTm n} {M : ZT n}
    (h : Γ ⊢[PRAAx] isPairwiseOrthogonal Φ K m x M)
    (hu : Γ ⊢[PRAAx] lt u K) (hv : Γ ⊢[PRAAx] lt v K) (hne : Γ ⊢[PRAAx] neg (v ≐ u)) :
    Γ ⊢[PRAAx] ZT.eq (innerProd Φ.rowBody Φ.rowBody m (pairT u x) (pairT v x)) (ZT.ofNat zero) := by
  have h1 : Γ ⊢[PRAAx] lt u K ⟶
      Fm.all (lt (var 0) (Syn.subst (fun i => var i.succ) K) ⟶
        neg ((var 0 : PTm (n + 1)) ≐ Syn.subst (fun i => var i.succ) u) ⟶
        ZT.eq (innerProd Φ.rowBody Φ.rowBody (Syn.subst (fun i => var i.succ) m)
          (pairT (Syn.subst (fun i => var i.succ) u) (Syn.subst (fun i => var i.succ) x))
          (pairT (var 0) (Syn.subst (fun i => var i.succ) x)))
          (ZT.ofNat zero)) := by
    have e := Prf.allE u h.andE₂
    simp only [innerProd, neg, Fm.subst_imp, Fm.subst_all, Fm.subst_eq, Fm.subst_bot, subst_lt,
      ZT.subst_eq, ZT.subst_ofNat, PTm.subst_zero, ZB.subst_sum, subst_pairT, Syn.subst_var,
      Syn.up_zero, up_inst_one, Syn.inst_zero, Syn.shift, Syn.subst_subst, subst_inst_var_succ,
      subst_up_inst_shift2'] at e
    exact e
  have h2 := h1.impE hu
  have h3 : Γ ⊢[PRAAx] lt v K ⟶ neg (v ≐ u) ⟶
      ZT.eq (innerProd Φ.rowBody Φ.rowBody m (pairT u x) (pairT v x)) (ZT.ofNat zero) := by
    have e := Prf.allE v h2
    simp only [innerProd, neg, Fm.subst_imp, Fm.subst_eq, Fm.subst_bot, subst_lt, ZT.subst_eq,
      ZT.subst_ofNat, PTm.subst_zero, ZB.subst_sum, subst_pairT, Syn.subst_var, Syn.inst_zero,
      Syn.subst_subst, subst_inst_var_succ] at e
    exact e
  exact (h3.impE hv).impE hne

/-- **Orthonormal packet squared norm**: for a pairwise orthogonal family of common norm `M`,
`‖∑_j w_j Φ_j‖² = M * ∑_j w_j²`. -/
theorem orthonormal_packet_sq_norm (w : ZB) (Φ : ZB3) {K m xw x : PTm n} {M : ZT n}
    (horth : Γ ⊢[PRAAx] isPairwiseOrthogonal Φ K m x M) :
    Γ ⊢[PRAAx] ZT.eq
      (innerProd (weightedFamilyZB w Φ) (weightedFamilyZB w Φ) m
        (pairT K (pairT xw x)) (pairT K (pairT xw x)))
      (M * (pairProdZB w w).sum K (pairT xw xw)) := by
  have hexp := packet_bilinear_gram_expansion (Γ := Γ) w w Φ Φ K K m xw x xw x
  have hsc := ZB.toZ_sum_scale (Γ := Γ) (gramEntryZB3 w w Φ Φ).rows (pairProdZB w w) M K
    (pairT K (pairT m (pairT (pairT xw x) (pairT xw x)))) (pairT xw xw) ?_
  · apply ZT.derive
    rw [ZT.toZ_eq hexp, hsc, ZT.toZ_mul]
  · ipra_enter [hj] with [horth] using [ZB.subst_val, subst_pairT, ZT.subst_mul,
      subst_isPairwiseOrthogonal]
    let S (v : PTm n) := Syn.subst (fun i => var i.succ) v
    let Δ := lt (var 0) (S K) :: Γ.map Fm.shift
    have hrv := (gramEntryZB3 w w Φ Φ).rows_val (Γ := Δ) (var 0) (S K)
      (pairT (S m) (pairT (pairT (S xw) (S x)) (pairT (S xw) (S x))))
    have hpt : ZT.toZ Δ ((gramEntryZB3 w w Φ Φ).rowBody.sum (S K)
        (pairT (var 0) (pairT (S m) (pairT (pairT (S xw) (S x)) (pairT (S xw) (S x)))))) =
      ZT.toZ Δ ((gramEntryZB3 w w Φ Φ).rowBody.val (var 0)
        (pairT (var 0) (pairT (S m) (pairT (pairT (S xw) (S x)) (pairT (S xw) (S x)))))) := by
      refine ZB.toZ_sum_point (gramEntryZB3 w w Φ Φ).rowBody hj ?_
      ipra_enter [hk] with [hj, horth] using [ZB.subst_val, subst_pairT, subst_lt,
        subst_isPairwiseOrthogonal]
      refine .impI ?_
      let S2 (v : PTm (n + 1)) := Syn.subst (fun i => var i.succ) v
      let Δ2 := neg (var 0 ≐ var 1) :: lt (var 0) (S2 (S K)) :: Δ.map Fm.shift
      have hrb := (gramEntryZB3 w w Φ Φ).rowBody_val (Γ := Δ2) (var 1) (var 0)
        (pairT (S2 (S m)) (pairT (pairT (S2 (S xw)) (S2 (S x)))
          (pairT (S2 (S xw)) (S2 (S x)))))
      have hge := gramEntryZB3_val (Γ := Δ2) w w Φ Φ (var 1) (var 0)
        (S2 (S m)) (S2 (S xw)) (S2 (S x))
        (S2 (S xw)) (S2 (S x))
      have horth' : Δ2 ⊢[PRAAx] isPairwiseOrthogonal Φ (S2 (S K)) (S2 (S m)) (S2 (S x))
          ((M.subst (fun i => var i.succ)).subst (fun i => var i.succ)) := by
        simpa only [subst_isPairwiseOrthogonal, S, S2] using horth.wk
      have hz := isPairwiseOrthogonal_ne horth' hj.wk hk.wk Prf.hyp0
      apply ZT.derive
      rw [ZT.toZ_eq hrb, ZT.toZ_eq hge, ZT.toZ_mul, ZT.toZ_eq hz, zt_toZ_ofNat_zero]
      ring
    have hrb0 := (gramEntryZB3 w w Φ Φ).rowBody_val (Γ := Δ) (var 0) (var 0)
      (pairT (S m) (pairT (pairT (S xw) (S x)) (pairT (S xw) (S x))))
    have hge0 := gramEntryZB3_val (Γ := Δ) w w Φ Φ (var 0) (var 0)
      (S m) (S xw) (S x) (S xw) (S x)
    have hdiag := isPairwiseOrthogonal_diag horth hj
    have hpp := pairProdZB_val (Γ := Δ) w w (var 0) (S xw) (S xw)
    apply ZT.derive
    rw [ZT.toZ_eq hrv, hpt, ZT.toZ_eq hrb0, ZT.toZ_eq hge0, ZT.toZ_mul, ZT.toZ_eq hdiag,
      ZT.toZ_mul]
    change _ = ZT.toZ Δ (M.subst (fun i => var i.succ) * (pairProdZB w w).val (var 0) (pairT (S xw) (S xw)))
    rw [ZT.toZ_mul, ZT.toZ_eq hpp, ZT.toZ_mul]
    ring

/-- **Grouped packet identity mass and squared norm**: for a degree-weighted orthonormal packet
`F = ∑_j D_j Φ_j` with `Φ_j(e) = D_j` and `⟨Φ_j, Φ_k⟩ = M · δ_{jk}`, both `F(e) = ∑_j D_j²` and
`⟨F, F⟩ = M · F(e)`. -/
theorem grouped_packet_identity_and_norm (D : ZB) (Φ : ZB3) {K m e x xd : PTm n} {M : ZT n}
    (horth : Γ ⊢[PRAAx] isPairwiseOrthogonal Φ K m x M)
    (hid : Γ ⊢[PRAAx] isIdentityValues Φ D K e x xd) :
    Γ ⊢[PRAAx]
      ZT.eq ((weightedFamilyZB D Φ).val e (pairT K (pairT xd x)))
        ((pairProdZB D D).sum K (pairT xd xd)) ⋏
      ZT.eq (innerProd (weightedFamilyZB D Φ) (weightedFamilyZB D Φ) m
        (pairT K (pairT xd x)) (pairT K (pairT xd x)))
        (M * (weightedFamilyZB D Φ).val e (pairT K (pairT xd x))) := by
  have hval : Γ ⊢[PRAAx] ZT.eq ((weightedFamilyZB D Φ).val e (pairT K (pairT xd x)))
      ((pairProdZB D D).sum K (pairT xd xd)) := by
    have hcv := (weightedFamilyTermZB3 D Φ).cols_val (Γ := Γ) e K (pairT xd x)
    apply ZT.derive
    dsimp only [weightedFamilyZB]
    rw [ZT.toZ_eq hcv]
    refine ZB.toZ_sum_congr (weightedFamilyTermZB3 D Φ).colBody (pairProdZB D D)
      (pairT e (pairT xd x)) (pairT xd xd) K ?_
    ipra_enter [hj] with [hid] using [ZB.subst_val, subst_pairT]
    let S (v : PTm n) := Syn.subst (fun i => var i.succ) v
    let Δ := lt (var 0) (S K) :: Γ.map Fm.shift
    have hcb := (weightedFamilyTermZB3 D Φ).colBody_val (Γ := Δ) (var 0) (S e) (pairT (S xd) (S x))
    have hw := weightedFamilyTermZB3_val (Γ := Δ) D Φ (var 0) (S e) (S xd) (S x)
    have hpp := pairProdZB_val (Γ := Δ) D D (var 0) (S xd) (S xd)
    have hφ : Δ ⊢[PRAAx] ZT.eq (Φ.val (var 0) (S e) (S x)) (D.val (var 0) (S xd)) := by
      have h0 : Δ ⊢[PRAAx] lt (var 0) (S K) ⟶
          ZT.eq (Φ.val (var 0) (S e) (S x)) (D.val (var 0) (S xd)) := by
        have e0 := Prf.allE (var 0) hid
        simp only [Syn.shift, Fm.subst_imp,
          subst_lt, ZT.subst_eq, ZB.val, ZB3.val, ZT.subst, subst_inst2, subst_inst3,
          Syn.subst_var, Syn.subst_subst] at e0
        exact e0
      exact h0.impE hj
    apply ZT.derive
    rw [ZT.toZ_eq hcb, ZT.toZ_eq hw, ZT.toZ_mul, ZT.toZ_eq hφ, ZT.toZ_eq hpp, ZT.toZ_mul]
  have hnorm := orthonormal_packet_sq_norm D Φ (xw := xd) horth
  refine .andI hval ?_
  apply ZT.derive
  rw [ZT.toZ_eq hnorm, ZT.toZ_mul, ZT.toZ_mul, ZT.toZ_eq hval]

end LeanProofs.IPRA.Combinatorics.FlagPairingAndOrderAveraging

#print axioms LeanProofs.IPRA.Combinatorics.FlagPairingAndOrderAveraging.flatZB_val
#print axioms LeanProofs.IPRA.Combinatorics.FlagPairingAndOrderAveraging.flatZB_sum_eq_rows
#print axioms LeanProofs.IPRA.Combinatorics.FlagPairingAndOrderAveraging.flatZB_sum_zero_of_row_vanish
#print axioms LeanProofs.IPRA.Combinatorics.FlagPairingAndOrderAveraging.flatZB_sum_const_left
#print axioms LeanProofs.IPRA.Combinatorics.FlagPairingAndOrderAveraging.zb_sum_mul_split
#print axioms LeanProofs.IPRA.Combinatorics.FlagPairingAndOrderAveraging.iterated_product_box_factor
#print axioms LeanProofs.IPRA.Combinatorics.FlagPairingAndOrderAveraging.orbit_partition_sum_eq
#print axioms LeanProofs.IPRA.Combinatorics.FlagPairingAndOrderAveraging.orbit_stabilizer_cleared_pairing
#print axioms LeanProofs.IPRA.Combinatorics.FlagPairingAndOrderAveraging.flag_pairing_zero_of_all_orbits_vanish
#print axioms LeanProofs.IPRA.Combinatorics.FlagPairingAndOrderAveraging.flag_pairing_unique_matched_orbit
#print axioms LeanProofs.IPRA.Combinatorics.FlagPairingAndOrderAveraging.orderAvg_identity_value
#print axioms LeanProofs.IPRA.Combinatorics.FlagPairingAndOrderAveraging.orderAvg_bijection_invariant
#print axioms LeanProofs.IPRA.Combinatorics.FlagPairingAndOrderAveraging.orderAvg_cleared_gram
#print axioms LeanProofs.IPRA.Combinatorics.FlagPairingAndOrderAveraging.packet_unit_action_invariant
#print axioms LeanProofs.IPRA.Combinatorics.FlagPairingAndOrderAveraging.packet_bilinear_gram_expansion
#print axioms LeanProofs.IPRA.Combinatorics.FlagPairingAndOrderAveraging.disjoint_packets_orthogonal
#print axioms LeanProofs.IPRA.Combinatorics.FlagPairingAndOrderAveraging.orthonormal_packet_sq_norm
#print axioms LeanProofs.IPRA.Combinatorics.FlagPairingAndOrderAveraging.grouped_packet_identity_and_norm
