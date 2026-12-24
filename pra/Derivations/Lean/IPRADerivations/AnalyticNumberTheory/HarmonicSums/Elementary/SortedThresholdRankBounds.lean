import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.SortedThresholdCount
import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.SurfaceDilationScaling

/-! # Threshold-count to sorted-row-size duality and surface-volume brackets

Translates unweighted threshold counts
`N(v) = ReciprocalThreshold.count unitWeight u K z v` on a sorted size table `u`
into the exact pointwise row-size hypotheses required by
`SingleLabelSieve.productTable.single_bound` and
`SplitPrimeEstimates.productTable.{split_upper, split_lower}`:

* `u(l) ≥ 1 ∧ l < C_up · u(l)` for all `l < E` (from `N(v) ≤ C_up · v`),
* `2^k ≤ K` and `u(l) ≤ C_low · (l + 1)` for all `l < 2^k`
  (from `v ≤ C_low · N(v)` for `1 ≤ v ≤ C_low · 2^k`).

And derives both linear threshold bounds `N(v) ≤ surfaceUpperConst P E_surf · v`
and `v ≤ surfaceLowerConst Q E_surf d · N(v)` directly from surface-error volume
brackets `CloseExtrema.close (E_surf · LatticeCount.surface v d) (Q · N(v)) (P · v)`.

Zero `GRH/` and zero `Riemann/` imports. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 7500

namespace LeanProofs.IPRA.Analysis.BinaryDamping

open_ipra
open LeanProofs.IPRA.Foundations
open CloseExtrema (close)
open GeneratedModels (theory of_derivation mem_neg_iff mem_or_iff)
open GeneratedModels.TermHull (bounded_iff)
open IntegerRoot (root positive bounds)
open LatticeCount (surface)
open ModelCompleteness (PRAModel)
open ReciprocalThreshold (count count_sum hits hit_at)

-- ============================================================================
-- Section 1: Unweighted threshold counts on a size table
-- ============================================================================

/-- Constant weight `1` for unweighted threshold counting. -/
def unitWeight : PTm 2 := succ zero

theorem unitWeight_at {n : ℕ} (i z : PTm n) : inst2 unitWeight i z = one := by
  simp only [unitWeight, inst2, PTm.subst_succ, ConciseIPRA.PTm.subst_zero]

private theorem sum_row_unitWeight_le {n : ℕ} {Γ : List (Fm PTm n)}
    (u : PTm 2) (K v z : PTm n) :
    Γ ⊢[PRAAx] le (ap2 (sumF (rowB (hits unitWeight u))) K (pairT v z)) K := by
  ipra_induct K using [subst_le, subst_ap2, subst_pairT, PTm.subst_succ, ConciseIPRA.PTm.subst_zero]
  · exact le_congr (sum_zero _ (pairT v z)).eqSymm (.eqRefl zero) (le_refl zero)
  · ipra_step [ih] using [subst_le, subst_ap2, subst_pairT, PTm.subst_succ, ConciseIPRA.PTm.subst_zero]
    ipra_scope k _ Δ shifting [v, z]
    have hterm : Δ ⊢[PRAAx] le (inst2 (rowB (hits unitWeight u)) k (pairT v' z')) one := by
      have hp := hit_at (Γ := Δ) unitWeight u v' k z'
      rw [unitWeight_at] at hp
      exact le_congr (hp.eqTrans (one_mul _)).eqSymm (.eqRefl one) (Common.eqb_le_one _ zero)
    exact le_congr (sum_succ' _ k (pairT v' z')).eqSymm (succ_eq_add_one k).eqSymm
      (Common.add_le_add ih hterm)

/-- Unweighted threshold count on `[0, K)` is at most `K`. -/
theorem count_unitWeight_le_length {n : ℕ} {Γ : List (Fm PTm n)}
    (u : PTm 2) (K z v : PTm n) :
    Γ ⊢[PRAAx] le (count unitWeight u K z v) K :=
  le_congr (count_sum unitWeight u K z v).eqSymm (.eqRefl K)
    (sum_row_unitWeight_le u K v z)

private theorem inst2_le_sumF_add_sr {n : ℕ} {Γ : List (Fm PTm n)}
    (F : PTm 2) (k d y : PTm n) :
    Γ ⊢[PRAAx] le (inst2 F k y) (ap2 (sumF F) (succ k + d) y) := by
  ipra_induct d using [subst_le, subst_ap2, subst_inst2, PTm.subst_add, PTm.subst_succ,
    ConciseIPRA.PTm.subst_zero]
  · exact le_congr (.eqRefl _)
      ((congrAp2 (sumF F) (add_zero (succ k)) (.eqRefl y)).eqTrans (sum_succ' F k y)).eqSymm
      (le_add_left (inst2 F k y) (ap2 (sumF F) k y))
  · ipra_step [ih] using [subst_le, subst_ap2, subst_inst2, PTm.subst_add, PTm.subst_succ,
      ConciseIPRA.PTm.subst_zero]
    ipra_scope j _ Δ shifting [k, y]
    exact le_trans ih
      (le_congr (.eqRefl _)
        ((congrAp2 (sumF F) (add_succ (succ k') j) (.eqRefl y')).eqTrans
          (sum_succ' F (succ k' + j) y')).eqSymm
        (le_add_right _ _))

private theorem inst2_le_sumF_of_lt_sr {n : ℕ} {Γ : List (Fm PTm n)}
    (F : PTm 2) {k K y : PTm n} (hk : Γ ⊢[PRAAx] lt k K) :
    Γ ⊢[PRAAx] le (inst2 F k y) (ap2 (sumF F) K y) :=
  le_congr (.eqRefl _)
    (congrAp2 (sumF F) (eq_add_of_le hk).eqSymm (.eqRefl y))
    (inst2_le_sumF_add_sr F k (monus K (succ k)) y)

/-- A single row `k₀ < K` with `u(k₀) ≤ v` forces `N(v) ≥ 1`. -/
theorem count_unitWeight_pos_of_hit {M : PRAModel} {x : M.V}
    {u : PTm 2} {K z v k₀ : PTm 1}
    (hk₀ : lt k₀ K ∈ theory M x) (hle : le (inst2 u k₀ z) v ∈ theory M x) :
    le one (count unitWeight u K z v) ∈ theory M x := by
  ipra_derive [hk₀, hle]
  have hhit : [lt k₀ K, le (inst2 u k₀ z) v] ⊢[PRAAx]
      inst2 (rowB (hits unitWeight u)) k₀ (pairT v z) ≐ one :=
    (hit_at unitWeight u v k₀ z).eqTrans
      (by rw [unitWeight_at]; exact (one_mul _).eqTrans (eqb_of_eq hle))
  exact le_congr hhit (count_sum unitWeight u K z v).eqSymm
    (inst2_le_sumF_of_lt_sr (rowB (hits unitWeight u)) hk₀)

/-- A unit row `k₀ < K` (`u(k₀) = 1`) forces `N(v) ≥ 1` for every `v ≥ 1`. -/
theorem count_unitWeight_pos_of_unit_row {M : PRAModel} {x : M.V}
    {u : PTm 2} {K z v k₀ : PTm 1}
    (hk₀ : lt k₀ K ∈ theory M x)
    (hunit : (inst2 u k₀ z ≐ one) ∈ theory M x)
    (hv : le one v ∈ theory M x) :
    le one (count unitWeight u K z v) ∈ theory M x :=
  count_unitWeight_pos_of_hit hk₀
    (by ipra_derive [hunit, hv]; exact le_congr hunit.eqSymm (.eqRefl v) hv)

-- ============================================================================
-- Section 2: Threshold-count ↔ sorted-row-size duality
-- ============================================================================

private theorem sum_unitWeight_eq {n : ℕ} {Γ : List (Fm PTm n)} (N z : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF unitWeight) N z ≐ N := by
  ipra_induct N using [subst_ap2, PTm.subst_succ, ConciseIPRA.PTm.subst_zero]
  · exact sum_zero unitWeight z
  · ipra_step [ih] using [subst_ap2, PTm.subst_succ, ConciseIPRA.PTm.subst_zero]
    ipra_scope k _ Δ shifting [z]
    exact (sum_succ' unitWeight k z').eqTrans
      ((congrAdd ih (by rw [unitWeight_at]; exact .eqRefl one)).eqTrans (succ_eq_add_one k).eqSymm)

private theorem sum_mono_len_add {n : ℕ} {Γ : List (Fm PTm n)}
    (F : PTm 2) (A d y : PTm n) :
    Γ ⊢[PRAAx] le (ap2 (sumF F) A y) (ap2 (sumF F) (A + d) y) := by
  ipra_induct d using [subst_le, subst_ap2, PTm.subst_add, PTm.subst_succ,
    ConciseIPRA.PTm.subst_zero]
  · exact le_congr (.eqRefl _) (congrAp2 (sumF F) (add_zero A).eqSymm (.eqRefl y)) (le_refl _)
  · ipra_step [ih] using [subst_le, subst_ap2, PTm.subst_add, PTm.subst_succ,
      ConciseIPRA.PTm.subst_zero]
    ipra_scope j _ Δ shifting [A, y]
    exact le_trans ih
      (le_congr (.eqRefl _)
        ((congrAp2 (sumF F) (add_succ A' j) (.eqRefl y')).eqTrans
          (sum_succ' F (A' + j) y')).eqSymm
        (le_add_right _ _))

private theorem sum_mono_len {n : ℕ} {Γ : List (Fm PTm n)}
    (F : PTm 2) {A B y : PTm n} (hAB : Γ ⊢[PRAAx] le A B) :
    Γ ⊢[PRAAx] le (ap2 (sumF F) A y) (ap2 (sumF F) B y) :=
  le_congr (.eqRefl _)
    (congrAp2 (sumF F) (eq_add_of_le hAB).eqSymm (.eqRefl y))
    (sum_mono_len_add F A (monus B A) y)

/-- On a sorted list `u`, all `l + 1` rows `0, …, l` satisfy `u(i) ≤ u(l)`,
so `l + 1 ≤ N(u(l))`. -/
theorem sorted.succ_le_count_self {M : PRAModel} {x : M.V} {u : PTm 2} {K l : PTm 1}
    (h : sorted M x u K) (hl : lt l K ∈ theory M x) :
    le (succ l) (count unitWeight u K (var 0) (inst2 u l (var 0))) ∈ theory M x := by
  let v := inst2 u l (var 0)
  have hall : Fm.all (lt (var 0) (Syn.shift (succ l)) ⟶
      (inst2 (rowB (hits unitWeight u)) (var 0) (Syn.shift (pairT v (var 0))) ≐
       inst2 unitWeight (var 0) (Syn.shift (zero : PTm 1)))) ∈ theory M x := by
    refine (bounded_iff M x _ ?_ (succ l)).mpr ?_
    · exact trivial
    intro i hi
    simp only [Fm.subst_eq, subst_inst2, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift]
    have hle_il : le i l ∈ theory M x := by ipra_derive [hi]; exact Common.le_of_lt_succ hi
    have hmono := h.mono hle_il hl
    ipra_derive [hmono]
    exact (hit_at unitWeight u v i (var 0)).eqTrans
      (by rw [unitWeight_at, unitWeight_at]; exact (one_mul _).eqTrans (eqb_of_eq hmono))
  ipra_derive [hall, hl]
  have h1 := (sum_congr_bounded _ _ _ _ _ hall).eqTrans
    (sum_unitWeight_eq (succ l) (zero : PTm 1))
  have h2 := sum_mono_len (rowB (hits unitWeight u)) (y := pairT v (var 0)) hl
  exact le_congr h1 (count_sum unitWeight u K (var 0) v).eqSymm h2

/-- On a sorted list `u`, if `v < u(l)` for some `l < K`, then `N(v) ≤ l`. -/
theorem sorted.count_le_index_of_lt {M : PRAModel} {x : M.V} {u : PTm 2} {K l v : PTm 1}
    (h : sorted M x u K) (hl : lt l K ∈ theory M x)
    (hsmall : lt v (inst2 u l (var 0)) ∈ theory M x) :
    le (count unitWeight u K (var 0) v) l ∈ theory M x := by
  have hpref := h.count_prefix unitWeight hl hsmall
  ipra_derive [hpref, hsmall]
  have hne : [count unitWeight u (succ l) (var 0) v ≐ count unitWeight u K (var 0) v,
      lt v (inst2 u l (var 0))] ⊢[PRAAx] neg (monus (inst2 u l (var 0)) v ≐ zero) :=
    .impI (le_lt_absurd _ Prf.hyp0 hsmall.wk)
  have hzero : [count unitWeight u (succ l) (var 0) v ≐ count unitWeight u K (var 0) v,
      lt v (inst2 u l (var 0))] ⊢[PRAAx]
      inst2 (rowB (hits unitWeight u)) l (pairT v (var 0)) ≐ zero :=
    (hit_at unitWeight u v l (var 0)).eqTrans
      (by rw [unitWeight_at]; exact (one_mul _).eqTrans (eqb_of_ne hne))
  have heq := hpref.eqSymm.eqTrans
    ((count_sum unitWeight u (succ l) (var 0) v).eqTrans
      ((sum_succ' _ l (pairT v (var 0))).eqTrans
        ((congrAdd (count_sum unitWeight u l (var 0) v).eqSymm hzero).eqTrans (add_zero _))))
  exact le_congr heq.eqSymm (.eqRefl l) (count_unitWeight_le_length u l (var 0) v)

/-- Upper threshold count `N(v) ≤ C · v` on a sorted positive list `u` implies
`l < C · u(l)` for every `l < E`. -/
theorem sorted.lt_mul_size_of_count_upper {M : PRAModel} {x : M.V} {u : PTm 2} {E C : PTm 1}
    (h : sorted M x u E)
    (pos : ∀ l, lt l E ∈ theory M x → le one (inst2 u l (var 0)) ∈ theory M x)
    (upper : ∀ v, le one v ∈ theory M x →
      le (count unitWeight u E (var 0) v) (C * v) ∈ theory M x) :
    ∀ l, lt l E ∈ theory M x →
      le one (inst2 u l (var 0)) ∈ theory M x ∧ lt l (C * inst2 u l (var 0)) ∈ theory M x := by
  intro l hl
  have hp := pos l hl
  refine ⟨hp, ?_⟩
  have hlo := h.succ_le_count_self hl
  have hhi := upper (inst2 u l (var 0)) hp
  ipra_derive [hlo, hhi]
  exact le_trans hlo hhi

/-- Lower threshold count `v ≤ C · N(v)` up to `C · 2^k` implies `2^k ≤ K`. -/
theorem sorted.dyadic_length_of_count_lower {M : PRAModel} {x : M.V} {u : PTm 2} {K C k : PTm 1}
    (hC : le one C ∈ theory M x)
    (lower : ∀ v, le one v ∈ theory M x → le v (C * pw two k) ∈ theory M x →
      le v (C * count unitWeight u K (var 0) v) ∈ theory M x) :
    le (pw two k) K ∈ theory M x := by
  have hv_pos : le one (C * pw two k) ∈ theory M x := by
    ipra_derive [hC]; exact Common.one_le_mul _ _ hC (pw_one_le Common.one_le_two k)
  have hlo := lower (C * pw two k) hv_pos (of_derivation .nil (le_refl _))
  ipra_derive [hC, hlo]
  exact le_trans (Common.mul_cancel_le hC hlo) (count_unitWeight_le_length u K (var 0) (C * pw two k))

/-- Lower threshold count `v ≤ C · N(v)` up to `C · 2^k` on a sorted list `u` implies
`u(l) ≤ C · (l + 1)` for every `l < 2^k`. -/
theorem sorted.early_size_of_count_lower {M : PRAModel} {x : M.V} {u : PTm 2} {K C k : PTm 1}
    (h : sorted M x u K) (hC : le one C ∈ theory M x)
    (lower : ∀ v, le one v ∈ theory M x → le v (C * pw two k) ∈ theory M x →
      le v (C * count unitWeight u K (var 0) v) ∈ theory M x) :
    ∀ l, lt l (pw two k) ∈ theory M x → le (inst2 u l (var 0)) (C * succ l) ∈ theory M x := by
  have hlong := sorted.dyadic_length_of_count_lower hC lower
  intro l hl
  have hlK : lt l K ∈ theory M x := ipra_fact [hl, hlong] => lt_of_lt_of_le hl hlong
  have hv_pos : le one (C * succ l) ∈ theory M x := by
    ipra_derive [hC]; exact Common.one_le_mul _ _ hC (Common.one_le_succ l)
  have hv_le : le (C * succ l) (C * pw two k) ∈ theory M x := by
    ipra_derive [hl]; exact mul_le_mul_left C hl
  have hlo := lower (C * succ l) hv_pos hv_le
  have hcnt : le (succ l) (count unitWeight u K (var 0) (C * succ l)) ∈ theory M x := by
    ipra_derive [hC, hlo]; exact Common.mul_cancel_le hC hlo
  rcases mem_or_iff.mp (of_derivation (M := M) (x := x) .nil (lt_or_le (C * succ l) (inst2 u l (var 0))))
    with hlt | hle
  · have hub := h.count_le_index_of_lt hlK hlt
    exact False.elim (show Fm.bot ∈ theory M x from ipra_fact [hcnt, hub] => le_lt_absurd _ hub hcnt)
  · exact hle

-- ============================================================================
-- Section 3: Linear threshold bounds from surface-error volume brackets
-- ============================================================================

/-- Linear upper-bound constant `P + E_surf` for `close (E_surf · surface v d) (Q · N) (P · v)`. -/
def surfaceUpperConst {n : ℕ} (P E_surf : PTm n) : PTm n := P + E_surf

theorem surfaceUpperConst_ge_one {n : ℕ} {Γ : List (Fm PTm n)} {P E_surf : PTm n}
    (hP : Γ ⊢[PRAAx] le one P) : Γ ⊢[PRAAx] le one (surfaceUpperConst P E_surf) :=
  le_trans hP (le_add_right P E_surf)

/-- Linear lower-bound constant `2 · Q + (2 · E_surf)^d` for
`close (E_surf · surface v d) (Q · N) (P · v)`. -/
def surfaceLowerConst {n : ℕ} (Q E_surf d : PTm n) : PTm n :=
  two * Q + pw (two * E_surf) d

theorem surfaceLowerConst_ge_one {n : ℕ} {Γ : List (Fm PTm n)} {Q E_surf d : PTm n}
    (hQ : Γ ⊢[PRAAx] le one Q) : Γ ⊢[PRAAx] le one (surfaceLowerConst Q E_surf d) :=
  le_trans (le_trans hQ (le_congr (one_mul Q) (.eqRefl _) (mul_le_mul_right Q Common.one_le_two)))
    (le_add_right (two * Q) (pw (two * E_surf) d))

/-- For `1 ≤ v` and `1 ≤ d`, `surface v d ≤ v`. -/
theorem surface_le_self {Γ : List (Fm PTm 1)} {v d : PTm 1}
    (hv : Γ ⊢[PRAAx] le one v) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] le (surface v d) v := by
  have hr : Γ ⊢[PRAAx] le one (root v d) := positive hv hd
  have hpred : Γ ⊢[PRAAx] le (pred d) d :=
    le_congr (.eqRefl (pred d)) (Common.pos_of_one_le hd).eqSymm
      (le_of_lt (Order.lt_succ_of_le (le_refl (pred d))))
  exact le_trans (pw_le_pw_exp hr hpred) (bounds v hd).andE₁

/-- Surface-error volume bracket yields `N_v ≤ (P + E_surf) · v`. -/
theorem count_upper_of_surface_close {Γ : List (Fm PTm 1)} {P Q E_surf v d N_v : PTm 1}
    (hQ : Γ ⊢[PRAAx] le one Q) (hv : Γ ⊢[PRAAx] le one v) (hd : Γ ⊢[PRAAx] le one d)
    (hcl : Γ ⊢[PRAAx] close (E_surf * surface v d) (Q * N_v) (P * v)) :
    Γ ⊢[PRAAx] le N_v (surfaceUpperConst P E_surf * v) := by
  have h1 : Γ ⊢[PRAAx] le N_v (Q * N_v) :=
    le_congr (one_mul N_v) (.eqRefl _) (mul_le_mul_right N_v hQ)
  have h2 : Γ ⊢[PRAAx] le (P * v + E_surf * surface v d) (P * v + E_surf * v) :=
    add_le_add_left (P * v) (mul_le_mul_left E_surf (surface_le_self hv hd))
  exact le_congr (.eqRefl N_v)
    (by unfold surfaceUpperConst; ipra_ring)
    (le_trans h1 (le_trans hcl.andE₁ h2))

private theorem root_mul_surface_eq {Γ : List (Fm PTm 1)} {v d : PTm 1}
    (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] root v d * surface v d ≐ pw (root v d) d :=
  (mul_comm (root v d) (surface v d)).eqTrans
    ((pw_succ (root v d) (pred d)).eqSymm.eqTrans
      (Combinatorics.BinomialTheorem.congrPw (.eqRefl (root v d))
        (Common.pos_of_one_le hd).eqSymm))

/-- Surface-error volume bracket with `1 ≤ N_v` yields
`v ≤ (2 · Q + (2 · E_surf)^d) · N_v`. -/
theorem count_lower_of_surface_close {Γ : List (Fm PTm 1)} {P Q E_surf v d N_v : PTm 1}
    (hP : Γ ⊢[PRAAx] le one P) (_hv : Γ ⊢[PRAAx] le one v) (hd : Γ ⊢[PRAAx] le one d)
    (hN_pos : Γ ⊢[PRAAx] le one N_v)
    (hcl : Γ ⊢[PRAAx] close (E_surf * surface v d) (Q * N_v) (P * v)) :
    Γ ⊢[PRAAx] le v (surfaceLowerConst Q E_surf d * N_v) := by
  refine .orE (lt_or_le (root v d) (two * E_surf)) ?_ ?_
  · have hpow : (lt (root v d) (two * E_surf) :: Γ) ⊢[PRAAx]
        le v (pw (two * E_surf) d) :=
      le_trans (le_of_lt (bounds v hd.wk).andE₂) (pw_le_pw d Prf.hyp0)
    have hmul : (lt (root v d) (two * E_surf) :: Γ) ⊢[PRAAx]
        le (pw (two * E_surf) d) (pw (two * E_surf) d * N_v) :=
      le_congr (Common.mul_one_right _) (.eqRefl _)
        (mul_le_mul_left (pw (two * E_surf) d) hN_pos.wk)
    exact le_trans (le_trans hpow hmul)
      (mul_le_mul_right N_v (le_add_left (pw (two * E_surf) d) (two * Q)))
  · have hsub : (le (two * E_surf) (root v d) :: Γ) ⊢[PRAAx]
        le (two * E_surf * surface v d) v :=
      le_trans
        (le_congr (.eqRefl _) (root_mul_surface_eq hd.wk)
          (mul_le_mul_right (surface v d) Prf.hyp0))
        (bounds v hd.wk).andE₁
    have hpv : (le (two * E_surf) (root v d) :: Γ) ⊢[PRAAx] le v (P * v) :=
      le_congr (one_mul v) (.eqRefl _) (mul_le_mul_right v hP.wk)
    have h2 : (le (two * E_surf) (root v d) :: Γ) ⊢[PRAAx] le v (two * Q * N_v) := by
      have hcl2 := (hcl.wk (ψ := le (two * E_surf) (root v d))).andE₂
      ipra_le 2 * sl hcl2 + sl hsub + 2 * sl hpv
    exact le_trans h2
      (mul_le_mul_right N_v (le_add_right (two * Q) (pw (two * E_surf) d)))

end LeanProofs.IPRA.Analysis.BinaryDamping
