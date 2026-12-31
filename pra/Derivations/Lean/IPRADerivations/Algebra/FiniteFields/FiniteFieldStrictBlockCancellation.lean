import IPRADerivations.Algebra.FiniteFields.FiniteFieldParabolicOrbit
import IPRADerivations.Algebra.FiniteFields.Words.PrimaryTriangular
import IPRADerivations.Algebra.FiniteFields.Words.PrimaryConjugation
import IPRADerivations.Algebra.FiniteFields.Words.PrimarySeparation
import IPRADerivations.Foundations.SignedSumLemmas
import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.SumTactics

/-! # Concrete diagonal subblocks, embedded unipotent shears & strict-block cancellation in `GL_N(𝔽_p)`

General finite-field linear-algebra module (`0` direct or transitive `GRH/` imports;
`0` `sorryAx`; standard Lean axioms `[propext, Classical.choice, Quot.sound]`)
bridging `FiniteFieldParabolicOrbit`, `FiniteFieldMaskedBlockTriangular`,
`FiniteFieldBlockTriangular`, and `Algebra/FiniteFields/Words/Primary*`:

1. **Section 1 — Conjugated primary-weight invariance, separation & 2×2 unipotent coset cancellation** (5 theorems):
   - `primaryZB_val`, `primary_conjugate_eq`, `primary_distinct_mul_zero`,
     `primary_twoBlock_weighted_cancel`, `primary_weighted_right_coset_cancel`.
2. **Section 2 — Concrete diagonal subblock extraction `diagBlock` & block-upper homomorphism** (5 theorems):
   - `diagBlock_lt`, `diagBlock_at`, `diagBlock_unit`,
     `diagBlock_mul_of_blockUpper`, `diagBlock_split_is_triangular`.
3. **Section 3 — Embedded middle-block unipotent shear `midUnipotent` & strict-block cancellation** (6 theorems):
   - `midUnipotent_isGL`, `midUnipotent_entry_cases`, `midUnipotent_isMaskedBlockUpper`,
     `mul_midUnipotent_entry_unchanged`, `mul_midUnipotent_diagBlock_mid`,
     `midUnipotent_coset_primary_cancel`. -/

set_option autoImplicit false

open private leftAffineBody leftAffineInvBody affineData
  from IPRADerivations.Algebra.FiniteFields.FiniteFieldBlockTriangular
open private rightCosetBody_at rightCosetShiftBody_at
  from IPRADerivations.Algebra.FiniteFields.FiniteFieldParabolicOrbit

namespace LeanProofs.IPRA.Algebra.FiniteFields.StrictBlockCancellation

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField (valid base subst_valid)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
  (size subst_size entry subst_entry entry_lt unit subst_unit unit_lt unit_at
   add subst_add mul subst_mul mul_at dot factor factor_at
   horizontal horizontal_left horizontal_right horizontal_lt horizontal_parts
   vertical vertical_top vertical_bottom vertical_lt vertical_parts
   upperPart subst_upperPart upperPart_at upperPart_lt
   lowerPart subst_lowerPart lowerPart_at lowerPart_lt
   triangular subst_triangular conjugate subst_conjugate
   basisChange subst_basisChange basisChange_reverse
   zero_lt mul_lt add_lt conjugate_lt conjugate_inverse mul_eq
   agree sameColumn)
open LeanProofs.IPRA.Algebra.FiniteFields.BlockTriangular
  (isGL subst_isGL isGL_unit isGL_mul topLeftBlock topRightBlock botLeftBlock botRightBlock
   blockUpper2_iff_triangular triangular_isGL_iff unipotent_right_mul unipotent_left_coset_permutes)
open LeanProofs.IPRA.Algebra.FiniteFields.MaskedBlockTriangular
  (blockOf subst_blockOf isMaskedBlockUpper)
open LeanProofs.IPRA.Algebra.FiniteFields.TwoFlagStabilizer
  (conjugate_mul_compat)
open LeanProofs.IPRA.Algebra.FiniteFields.ParabolicOrbit
  (conjUnipotent subst_conjUnipotent rightCosetData subst_rightCosetData rightCosetBody rightCosetZB
   rightCosetShiftData subst_rightCosetShiftData rightCosetShiftBody rightCosetShiftZB
   unipotent_right_coset_signed_sum_eq)
open LeanProofs.IPRA.Algebra.FiniteFields
  (primarySupport primarySupport_cases primaryValue subst_primaryValue
   primary_off primary_overlap primary_conjugation
   triangularValues primary_triangular_sum)
open LeanProofs.IPRA.Combinatorics.ParabolicFlags (compSum)
open LeanProofs.IPRA.Combinatorics.FiniteRetraction (embeds subst_embeds signed_sum)
open LeanProofs.IPRA.Analysis.RationalPermutationSum (permutes subst_permutes)
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum (range_at inverse_at)
open LeanProofs.IPRA.Foundations.BoundedReflection (one_ne_zero)
open LeanProofs.IPRA.Foundations.FiniteSetExponential (rem_of_lt pair_fst pair_snd)
open LeanProofs.IPRA.SumTactics (sum_split_of_eq)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Private substitution, arithmetic, and entry helpers -/

private theorem subst_quo_local {k r : ℕ} (σ : Fin k → PTm r) (a b : PTm k) :
    Syn.subst σ (quo a b) = quo (Syn.subst σ a) (Syn.subst σ b) := by
  simp [quo, subst_ap2]

private theorem subst_rem_local {k r : ℕ} (σ : Fin k → PTm r) (a b : PTm k) :
    Syn.subst σ (rem a b) = rem (Syn.subst σ a) (Syn.subst σ b) := by
  simp [rem, subst_ap2]

private theorem subst_one_local {k r : ℕ} (σ : Fin k → PTm r) :
    Syn.subst σ (one : PTm k) = one := by
  simp [one]

private theorem subst_affineData {k r : ℕ} (σ : Fin k → PTm r) (p m t M X : PTm k) :
    Syn.subst σ (affineData p m t M X) =
      affineData (Syn.subst σ p) (Syn.subst σ m) (Syn.subst σ t) (Syn.subst σ M) (Syn.subst σ X) := by
  simp [affineData, subst_pairT]

private theorem subst_up_shift_raw {k r : ℕ} (σ : Fin k → PTm r) (t : PTm k) :
    Syn.subst (Syn.up σ) (Syn.subst (fun i : Fin k => var i.succ) t) =
      Syn.subst (fun i : Fin r => var i.succ) (Syn.subst σ t) :=
  Syn.subst_up_shift σ t

private theorem subst_inst_shift_raw {k : ℕ} (t u : PTm k) :
    Syn.subst (Syn.inst t) (Syn.subst (fun i : Fin k => var i.succ) u) = u :=
  Syn.subst_inst_shift t u

private theorem zt_subst_inst_up_shift {k : ℕ} (K : ZT k) (t : PTm (k + 1)) :
    ZT.subst (Syn.inst t) (ZT.subst (Syn.up (fun i : Fin k => var i.succ))
      (ZT.subst (fun i : Fin k => var i.succ) K)) = ZT.subst (fun i : Fin k => var i.succ) K := by
  cases K
  simp [ZT.subst, subst_up_shift_raw, subst_inst_shift_raw]

private theorem congr_monus {a₁ a₂ b₁ b₂ : PTm n}
    (ha : Γ ⊢[PRAAx] a₁ ≐ a₂) (hb : Γ ⊢[PRAAx] b₁ ≐ b₂) :
    Γ ⊢[PRAAx] monus a₁ b₁ ≐ monus a₂ b₂ := by
  ipra_rw [ha, hb] using [PTm.subst_monus]

private theorem all2_lt_at {A B : PTm n} {P : Fm PTm (n + 2)}
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift A) ⟶
      Fm.all (lt (var 0) (Syn.shift (Syn.shift B)) ⟶ P)))
    {a b : PTm n} (ha : Γ ⊢[PRAAx] lt a A) (hb : Γ ⊢[PRAAx] lt b B) :
    Γ ⊢[PRAAx] (P.subst (Syn.up (Syn.inst a))).subst (Syn.inst b) := by
  have h1 := Prf.allE a h
  simp only [Fm.subst_imp, Fm.subst_all, subst_lt, Syn.subst_var,
    Syn.shift, subst_inst_shift_raw, subst_up_shift_raw] at h1
  have h2 := Prf.allE b (h1.impE ha)
  simp only [Fm.subst_imp, subst_lt, subst_inst_shift_raw] at h2
  exact h2.impE hb

private theorem subst_inst_up_inst_shift2 {k : ℕ} (a b u : PTm k) :
    Syn.subst (Syn.inst b) (Syn.subst (Syn.up (Syn.inst a))
      (Syn.subst (fun i => var i.succ) (Syn.subst (fun i => var i.succ) u))) = u := by
  rw [subst_up_shift_raw, subst_inst_shift_raw, subst_inst_shift_raw]

private theorem subst_inst_up_inst_var1 {k : ℕ} (a b : PTm k) :
    Syn.subst (Syn.inst b) (Syn.subst (Syn.up (Syn.inst a)) (var 1)) = a := by
  change Syn.subst (Syn.inst b) (Syn.subst (fun i => var i.succ) a) = a
  exact subst_inst_shift_raw b a

private theorem subst_inst_up_inst_var0 {k : ℕ} (a b : PTm k) :
    Syn.subst (Syn.inst b) (Syn.subst (Syn.up (Syn.inst a)) (var 0)) = b := rfl

private theorem inst2_unfold (body : PTm 2) (i x : PTm n) :
    inst2 body i x = Syn.subst ![i, x] body := rfl

private theorem entry_congr_mat {p N M₁ M₂ r c : PTm n} (h : Γ ⊢[PRAAx] M₁ ≐ M₂) :
    Γ ⊢[PRAAx] entry p N M₁ r c ≐ entry p N M₂ r c := by
  ipra_rw [h] using [subst_entry]

private theorem entry_congr_row {p N M r₁ r₂ c : PTm n} (h : Γ ⊢[PRAAx] r₁ ≐ r₂) :
    Γ ⊢[PRAAx] entry p N M r₁ c ≐ entry p N M r₂ c := by
  ipra_rw [h] using [subst_entry]

private theorem entry_congr_col {p N M r c₁ c₂ : PTm n} (h : Γ ⊢[PRAAx] c₁ ≐ c₂) :
    Γ ⊢[PRAAx] entry p N M r c₁ ≐ entry p N M r c₂ := by
  ipra_rw [h] using [subst_entry]

private theorem entry_congr_size {p N₁ N₂ M r c : PTm n} (h : Γ ⊢[PRAAx] N₁ ≐ N₂) :
    Γ ⊢[PRAAx] entry p N₁ M r c ≐ entry p N₂ M r c := by
  ipra_rw [h] using [subst_entry]

private theorem eqb_congr_pair {a₁ a₂ b₁ b₂ : PTm n}
    (ha : Γ ⊢[PRAAx] a₁ ≐ a₂) (hb : Γ ⊢[PRAAx] b₁ ≐ b₂) :
    Γ ⊢[PRAAx] eqb a₁ b₁ ≐ eqb a₂ b₂ :=
  Common.congrEqb ha hb

private theorem eqb_zero_of_ne_local {a b : PTm n} (h : Γ ⊢[PRAAx] neg (a ≐ b)) :
    Γ ⊢[PRAAx] eqb a b ≐ zero := by
  refine .orE (Common.eqb_zero_or_one a b) Prf.hyp0 ?_
  exact .botE _ (h.wk.impE (Common.eq_of_eqb Prf.hyp0))

private theorem size_pos_succ (p m k : PTm n) (h1 : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] size p m k ≐ succ (pred (size p m k)) :=
  Common.pos_of_one_le (pw_one_le (pw_one_le h1 m) k)

private theorem entry_zero_mat_local {p N r c : PTm n} (h1 : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] entry p N zero r c ≐ zero := by
  have hpos : Γ ⊢[PRAAx] pw p (c * N + r) ≐ succ (pred (pw p (c * N + r))) :=
    Common.pos_of_one_le (pw_one_le h1 (c * N + r))
  have h0_eq : Γ ⊢[PRAAx] (zero : PTm n) ≐ zero * pw p (c * N + r) + zero :=
    ((congrAdd (zero_mul _) (.eqRefl zero)).eqTrans (zero_add zero)).eqSymm
  have h0_lt : Γ ⊢[PRAAx] lt zero (pw p (c * N + r)) := pw_one_le h1 (c * N + r)
  have hq0 : Γ ⊢[PRAAx] quo zero (pw p (c * N + r)) ≐ zero :=
    (congrAp2 quoF h0_eq (.eqRefl _)).eqTrans (pair_fst hpos h0_lt)
  unfold entry
  exact (congrAp2 remF hq0 (.eqRefl p)).eqTrans
    (LeanProofs.IPRA.AnalyticNumberTheory.GRH.rem_zero_left h1)

private theorem primaryValue_congr_mat {p N d H A₁ A₂ : PTm n} (h : Γ ⊢[PRAAx] A₁ ≐ A₂) :
    Γ ⊢[PRAAx] ZT.eq (primaryValue p N d H A₁) (primaryValue p N d H A₂) := by
  ipra_rw [h] using [ZT.subst_eq, subst_primaryValue]
  exact ZT.derive rfl

private theorem embeds_of_permutes {p q : PTm 2} {N z : PTm n}
    (h : Γ ⊢[PRAAx] permutes p q N z) :
    Γ ⊢[PRAAx] embeds p q N N z := by
  unfold embeds
  ipra_enter [hi] with [h] using [subst_permutes]
  ipra_scope i sh Δ shifting [N, z]
  exact .andI (range_at p N' z' i h.andE₁ hi)
    (inverse_at p q N' z' i h.andE₂.andE₂.andE₁ hi)

private theorem triangular_entry_at {p N m t D X T r c : PTm n}
    (h1 : Γ ⊢[PRAAx] le one p) (hn : Γ ⊢[PRAAx] N ≐ m + t)
    (_hD : Γ ⊢[PRAAx] lt D (size p m m)) (_hX : Γ ⊢[PRAAx] lt X (size p m t))
    (_hT : Γ ⊢[PRAAx] lt T (size p t t))
    (hr : Γ ⊢[PRAAx] lt r N) (hc : Γ ⊢[PRAAx] lt c N) :
    Γ ⊢[PRAAx]
      ((lt r m ⋏ lt c m) ⟶ entry p N (triangular p N m t D X T) r c ≐ entry p m D r c) ⋏
      ((le m r ⋏ lt c m) ⟶ entry p N (triangular p N m t D X T) r c ≐ zero) ⋏
      ((lt r m ⋏ le m c) ⟶ entry p N (triangular p N m t D X T) r c ≐ entry p m X r (monus c m)) ⋏
      ((le m r ⋏ le m c) ⟶ entry p N (triangular p N m t D X T) r c ≐ entry p t T (monus r m) (monus c m)) := by
  let hL := vertical p m t m D zero
  let hR := vertical p m t t X T
  have hL_lt : Γ ⊢[PRAAx] lt hL (size p N m) := vertical_lt m D zero h1 hn
  refine .andI ?_ (.andI ?_ (.andI ?_ ?_))
  · refine .impI ?_
    have hrm : (lt r m ⋏ lt c m) :: Γ ⊢[PRAAx] lt r m := Prf.hyp0.andE₁
    have hcm : (lt r m ⋏ lt c m) :: Γ ⊢[PRAAx] lt c m := Prf.hyp0.andE₂
    exact (horizontal_left hL hR h1.wk hr.wk hcm).eqTrans (vertical_top D zero h1.wk hn.wk hrm hcm)
  · refine .impI ?_
    have hmr : (le m r ⋏ lt c m) :: Γ ⊢[PRAAx] le m r := Prf.hyp0.andE₁
    have hcm : (le m r ⋏ lt c m) :: Γ ⊢[PRAAx] lt c m := Prf.hyp0.andE₂
    have hr_eq := eq_add_of_le hmr
    have hi : (le m r ⋏ lt c m) :: Γ ⊢[PRAAx] lt (monus r m) t :=
      Order.lt_of_add_lt_add_left (lt_congr hr_eq hn.wk hr.wk)
    exact (horizontal_left hL hR h1.wk hr.wk hcm).eqTrans
      ((entry_congr_row hr_eq).eqTrans
        ((vertical_bottom D zero h1.wk hn.wk hi hcm).eqTrans (entry_zero_mat_local h1.wk)))
  · refine .impI ?_
    have hrm : (lt r m ⋏ le m c) :: Γ ⊢[PRAAx] lt r m := Prf.hyp0.andE₁
    have hmc : (lt r m ⋏ le m c) :: Γ ⊢[PRAAx] le m c := Prf.hyp0.andE₂
    have hc_eq := eq_add_of_le hmc
    have hj : (lt r m ⋏ le m c) :: Γ ⊢[PRAAx] lt (monus c m) t :=
      Order.lt_of_add_lt_add_left (lt_congr hc_eq hn.wk hc.wk)
    exact (entry_congr_col hc_eq).eqTrans
      ((horizontal_right hR (monus c m) h1.wk hL_lt.wk hr.wk).eqTrans
        (vertical_top X T h1.wk hn.wk hrm hj))
  · refine .impI ?_
    have hmr : (le m r ⋏ le m c) :: Γ ⊢[PRAAx] le m r := Prf.hyp0.andE₁
    have hmc : (le m r ⋏ le m c) :: Γ ⊢[PRAAx] le m c := Prf.hyp0.andE₂
    have hr_eq := eq_add_of_le hmr; have hc_eq := eq_add_of_le hmc
    have hi : (le m r ⋏ le m c) :: Γ ⊢[PRAAx] lt (monus r m) t :=
      Order.lt_of_add_lt_add_left (lt_congr hr_eq hn.wk hr.wk)
    have hj : (le m r ⋏ le m c) :: Γ ⊢[PRAAx] lt (monus c m) t :=
      Order.lt_of_add_lt_add_left (lt_congr hc_eq hn.wk hc.wk)
    exact (entry_congr_col hc_eq).eqTrans
      ((horizontal_right hR (monus c m) h1.wk hL_lt.wk hr.wk).eqTrans
        ((entry_congr_row hr_eq).eqTrans (vertical_bottom X T h1.wk hn.wk hi hj)))

private theorem isMaskedBlockUpper_of_all {w M : PTm 2} {p k x zM A : PTm n}
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (compSum w k x)) ⟶
      Fm.all (lt (var 0) (Syn.shift (Syn.shift (compSum w k x))) ⟶
        (lt (blockOf w (Syn.shift (Syn.shift k)) (Syn.shift (Syn.shift x)) (var 0))
              (blockOf w (Syn.shift (Syn.shift k)) (Syn.shift (Syn.shift x)) (var 1)) ⋎
          (lt (blockOf w (Syn.shift (Syn.shift k)) (Syn.shift (Syn.shift x)) (var 1))
                (blockOf w (Syn.shift (Syn.shift k)) (Syn.shift (Syn.shift x)) (var 0)) ⋏
            inst2 M (pairT
              (blockOf w (Syn.shift (Syn.shift k)) (Syn.shift (Syn.shift x)) (var 1))
              (blockOf w (Syn.shift (Syn.shift k)) (Syn.shift (Syn.shift x)) (var 0)))
              (Syn.shift (Syn.shift zM)) ≐ zero)) ⟶
        entry (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift (compSum w k x))) (Syn.shift (Syn.shift A))
          (var 1) (var 0) ≐ zero))) :
    Γ ⊢[PRAAx] isMaskedBlockUpper w M p k x zM A := h

private theorem sum_eq_single_of_others_zero (g : PTm 2) {N c x : PTm n}
    (hc : Γ ⊢[PRAAx] lt c N)
    (hzero : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      neg (var 0 ≐ Syn.shift c) ⟶ inst2 g (var 0) (Syn.shift x) ≐ zero)) :
    Γ ⊢[PRAAx] ap2 (sumF g) N x ≐ inst2 g c x := by
  have hN1 : Γ ⊢[PRAAx] N ≐ succ c + monus N (succ c) := eq_add_of_le hc
  have hsp1 := sum_split_of_eq g (x := x) hN1
  have htail0 : Γ ⊢[PRAAx] ap2 (sumF (offB g)) (monus N (succ c)) (pairT (succ c) x) ≐ zero := by
    refine sum_zero_of_bounded (offB g) (pairT (succ c) x) (monus N (succ c)) ?_
    ipra_enter [hi] with [hN1, hzero] using [subst_lt, subst_pairT, PTm.subst_monus, PTm.subst_succ]
    ipra_scope i sh Δ shifting [N, c, x]
    have hltN : Δ ⊢[PRAAx] lt (succ c' + i) N' :=
      lt_congr (.eqRefl _) hN1.eqSymm (LeanProofs.IPRA.Order.add_lt_add_left (succ c') hi)
    have hne : Δ ⊢[PRAAx] neg (succ c' + i ≐ c') := by
      refine .impI ?_
      have hbad : (succ c' + i ≐ c') :: Δ ⊢[PRAAx] lt c' c' :=
        lt_congr (.eqRefl c') Prf.hyp0 (le_add_right (succ c') i)
      exact lt_irrefl c' _ hbad
    have hq := Prf.allE (succ c' + i) hzero
    simp only [Fm.subst_imp, Fm.subst_eq, neg, Fm.subst_bot, subst_lt, subst_inst2,
      PTm.subst_zero, Syn.subst_var, Syn.inst_zero, subst_up_shift_raw, subst_inst_shift_raw] at hq
    exact (inst2_offB_pair g i (succ c') x').eqTrans ((hq.impE hltN).impE hne)
  have hpref0 : Γ ⊢[PRAAx] ap2 (sumF g) c x ≐ zero := by
    refine sum_zero_of_bounded g x c ?_
    ipra_enter [hl] with [hc, hzero] using [subst_lt, subst_inst2]
    ipra_scope l sh Δ shifting [N, c, x]
    have hltN : Δ ⊢[PRAAx] lt l N' := lt_of_lt_of_le hl (le_of_lt hc)
    have hne : Δ ⊢[PRAAx] neg (l ≐ c') := by
      refine .impI ?_
      exact lt_irrefl l _ (lt_congr (.eqRefl l) Prf.hyp0.eqSymm hl.wk)
    have hq := Prf.allE l hzero
    simp only [Fm.subst_imp, Fm.subst_eq, neg, Fm.subst_bot, subst_lt, subst_inst2,
      PTm.subst_zero, Syn.subst_var, Syn.inst_zero, subst_up_shift_raw, subst_inst_shift_raw] at hq
    exact (hq.impE hltN).impE hne
  have hsc := (sum_succ' g c x).eqTrans ((congrAdd hpref0 (.eqRefl _)).eqTrans (zero_add _))
  exact hsp1.eqTrans ((congrAdd hsc htail0).eqTrans (add_zero _))

/-! ## Section 1 — Conjugated primary-weight invariance, separation & 2×2 unipotent coset cancellation -/

/-- Packed parameter tuple `⟨⟨p, N⟩, ⟨d, H⟩⟩` for `primaryValue`. -/
def primaryParam (p N d H : PTm n) : PTm n :=
  pairT (pairT p N) (pairT d H)

ipra_subst primaryParam

/-- Signed-bundle wrapper for `primaryValue` taking parameter `primaryParam p N d H`. -/
def primaryZB : ZB :=
  let z := var 1
  let v := primaryValue (fstT (fstT z)) (sndT (fstT z)) (fstT (sndT z)) (sndT (sndT z)) (var 0)
  ⟨v.pos, v.neg⟩

private theorem primaryValue_congr_all {p₁ p₂ N₁ N₂ d₁ d₂ H₁ H₂ A₁ A₂ : PTm n}
    (hp : Γ ⊢[PRAAx] p₁ ≐ p₂) (hN : Γ ⊢[PRAAx] N₁ ≐ N₂)
    (hd : Γ ⊢[PRAAx] d₁ ≐ d₂) (hH : Γ ⊢[PRAAx] H₁ ≐ H₂)
    (hA : Γ ⊢[PRAAx] A₁ ≐ A₂) :
    Γ ⊢[PRAAx] ZT.eq (primaryValue p₁ N₁ d₁ H₁ A₁) (primaryValue p₂ N₂ d₂ H₂ A₂) := by
  ipra_rw [hp, hN, hd, hH, hA] using [ZT.subst_eq, subst_primaryValue]
  exact ZT.derive rfl

/-- 1. Pointwise evaluation of `primaryZB`. -/
theorem primaryZB_val (p N d H A : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (primaryZB.val A (primaryParam p N d H)) (primaryValue p N d H A) := by
  have hEq : primaryZB.val A (primaryParam p N d H) =
      primaryValue (fstT (fstT (primaryParam p N d H)))
        (sndT (fstT (primaryParam p N d H)))
        (fstT (sndT (primaryParam p N d H)))
        (sndT (sndT (primaryParam p N d H))) A := by
    change (primaryValue (fstT (fstT (var 1))) (sndT (fstT (var 1)))
      (fstT (sndT (var 1))) (sndT (sndT (var 1))) (var 0)).subst ![A, primaryParam p N d H] = _
    simp only [subst_primaryValue, subst_fstT, subst_sndT, Syn.subst_var,
      Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hEq]
  have hp : Γ ⊢[PRAAx] fstT (fstT (primaryParam p N d H)) ≐ p := by ipra_eval [primaryParam]
  have hN : Γ ⊢[PRAAx] sndT (fstT (primaryParam p N d H)) ≐ N := by ipra_eval [primaryParam]
  have hd : Γ ⊢[PRAAx] fstT (sndT (primaryParam p N d H)) ≐ d := by ipra_eval [primaryParam]
  have hH : Γ ⊢[PRAAx] sndT (sndT (primaryParam p N d H)) ≐ H := by ipra_eval [primaryParam]
  exact primaryValue_congr_all hp hN hd hH (.eqRefl A)

/-- 2. Invariance of `primaryValue` under conjugation by any `basisChange` (both directions). -/
theorem primary_conjugate_eq {p N P L d H A : PTm n}
    (h : Γ ⊢[PRAAx] valid p d H) (hbc : Γ ⊢[PRAAx] basisChange p N P L) :
    Γ ⊢[PRAAx]
      ZT.eq (primaryValue p N d H (conjugate p N L P A)) (primaryValue p N d H A) ⋏
      ZT.eq (primaryValue p N d H (conjugate p N P L A)) (primaryValue p N d H A) := by
  have hrev : Γ ⊢[PRAAx] basisChange p N L P :=
    .andI hbc.andE₂.andE₁ (.andI hbc.andE₁ (basisChange_reverse (base h) hbc))
  exact .andI (primary_conjugation A h hrev) (primary_conjugation A h hbc)

/-- 3. Products of `primaryValue` for distinct irreducible parameters vanish identically. -/
theorem primary_distinct_mul_zero {p t d₁ H₁ d₂ H₂ T : PTm n}
    (h₁ : Γ ⊢[PRAAx] valid p d₁ H₁) (h₂ : Γ ⊢[PRAAx] valid p d₂ H₂)
    (ht : Γ ⊢[PRAAx] le one t) (hT : Γ ⊢[PRAAx] lt T (size p t t))
    (hne : Γ ⊢[PRAAx] neg (d₁ ≐ d₂ ⋏ H₁ ≐ H₂)) :
    Γ ⊢[PRAAx] ZT.eq (primaryValue p t d₁ H₁ T * primaryValue p t d₂ H₂ T) (ZT.ofNat zero) := by
  refine .orE (primarySupport_cases p t t d₁ H₁ T) ?_ ?_
  · apply ZT.derive
    rw [ZT.toZ_mul, ZT.toZ_eq (primary_off Prf.hyp0), ZT.toZ_ofNat]
    simp
  · refine .orE (primarySupport_cases p t t d₂ H₂ T) ?_ ?_
    · apply ZT.derive
      rw [ZT.toZ_mul, ZT.toZ_eq (primary_off Prf.hyp0), ZT.toZ_ofNat]
      simp
    · exact .botE _ (hne.wk.wk.impE
        (primary_overlap h₁.wk.wk h₂.wk.wk ht.wk.wk (le_refl t) (le_refl t) hT.wk.wk Prf.hyp1 Prf.hyp0))

private def triPrimaryData (p N d H m t D T : PTm n) : PTm n :=
  pairT (pairT (pairT p N) (pairT d H)) (pairT (pairT m t) (pairT D T))

ipra_subst triPrimaryData

private def triPrimaryZB : ZB :=
  let z := var 1
  let h1 := fstT z
  let h2 := sndT z
  let p := fstT (fstT h1)
  let N := sndT (fstT h1)
  let d := fstT (sndT h1)
  let H := sndT (sndT h1)
  let m := fstT (fstT h2)
  let t := sndT (fstT h2)
  let D := fstT (sndT h2)
  let T := sndT (sndT h2)
  let v := primaryValue p N d H (triangular p N m t D (var 0) T)
  ⟨v.pos, v.neg⟩

private theorem triPrimaryZB_val (p N d H m t D T X : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (triPrimaryZB.val X (triPrimaryData p N d H m t D T))
      (primaryValue p N d H (triangular p N m t D X T)) := by
  let z := triPrimaryData p N d H m t D T
  have hEq : triPrimaryZB.val X z =
      primaryValue (fstT (fstT (fstT z))) (sndT (fstT (fstT z)))
        (fstT (sndT (fstT z))) (sndT (sndT (fstT z)))
        (triangular (fstT (fstT (fstT z))) (sndT (fstT (fstT z)))
          (fstT (fstT (sndT z))) (sndT (fstT (sndT z)))
          (fstT (sndT (sndT z))) X (sndT (sndT (sndT z)))) := by
    change (primaryValue (fstT (fstT (fstT (var 1)))) (sndT (fstT (fstT (var 1))))
      (fstT (sndT (fstT (var 1)))) (sndT (sndT (fstT (var 1))))
      (triangular (fstT (fstT (fstT (var 1)))) (sndT (fstT (fstT (var 1))))
        (fstT (fstT (sndT (var 1)))) (sndT (fstT (sndT (var 1))))
        (fstT (sndT (sndT (var 1)))) (var 0) (sndT (sndT (sndT (var 1)))))).subst ![X, z] = _
    simp only [subst_primaryValue, subst_triangular, subst_fstT, subst_sndT,
      Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hEq]
  have hp : Γ ⊢[PRAAx] fstT (fstT (fstT z)) ≐ p := by ipra_eval [z, triPrimaryData]
  have hN : Γ ⊢[PRAAx] sndT (fstT (fstT z)) ≐ N := by ipra_eval [z, triPrimaryData]
  have hd : Γ ⊢[PRAAx] fstT (sndT (fstT z)) ≐ d := by ipra_eval [z, triPrimaryData]
  have hH : Γ ⊢[PRAAx] sndT (sndT (fstT z)) ≐ H := by ipra_eval [z, triPrimaryData]
  have hm : Γ ⊢[PRAAx] fstT (fstT (sndT z)) ≐ m := by ipra_eval [z, triPrimaryData]
  have ht : Γ ⊢[PRAAx] sndT (fstT (sndT z)) ≐ t := by ipra_eval [z, triPrimaryData]
  have hD : Γ ⊢[PRAAx] fstT (sndT (sndT z)) ≐ D := by ipra_eval [z, triPrimaryData]
  have hT : Γ ⊢[PRAAx] sndT (sndT (sndT z)) ≐ T := by ipra_eval [z, triPrimaryData]
  have htri : Γ ⊢[PRAAx] triangular (fstT (fstT (fstT z))) (sndT (fstT (fstT z)))
      (fstT (fstT (sndT z))) (sndT (fstT (sndT z)))
      (fstT (sndT (sndT z))) X (sndT (sndT (sndT z))) ≐ triangular p N m t D X T := by
    ipra_rw [hp, hN, hm, ht, hD, hT] using [subst_triangular]
  exact primaryValue_congr_all hp hN hd hH htri

/-- 4. Weighted strict-block cancellation over a 2×2 block-upper-triangular family. -/
theorem primary_twoBlock_weighted_cancel (g : ZB) (K : ZT n)
    {p N d H m t D T y : PTm n}
    (h : Γ ⊢[PRAAx] valid p d H) (hn : Γ ⊢[PRAAx] N ≐ m + t)
    (hm : Γ ⊢[PRAAx] le one m) (ht : Γ ⊢[PRAAx] le one t)
    (hD : Γ ⊢[PRAAx] lt D (size p m m)) (hT : Γ ⊢[PRAAx] lt T (size p t t))
    (hg : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (size p m t)) ⟶
      ZT.eq (g.val (var 0) (Syn.shift y))
        (K.subst (fun i => var i.succ) *
          primaryValue (Syn.shift p) (Syn.shift N) (Syn.shift d) (Syn.shift H)
            (triangular (Syn.shift p) (Syn.shift N) (Syn.shift m) (Syn.shift t)
              (Syn.shift D) (var 0) (Syn.shift T))))) :
    Γ ⊢[PRAAx] ZT.eq (g.sum (size p m t) y) (ZT.ofNat zero) := by
  let z := triPrimaryData p N d H m t D T
  have hscale : ZT.toZ Γ (g.sum (size p m t) y) = ZT.toZ Γ K * ZT.toZ Γ (triPrimaryZB.sum (size p m t) z) := by
    refine ZB.toZ_sum_scale g triPrimaryZB K (size p m t) y z ?_
    dsimp only [z]
    ipra_enter [hX] with [hg] using [subst_size, ZT.subst_eq, ZB.subst_val, ZT.subst_mul,
      subst_primaryValue, subst_triangular, subst_triPrimaryData]
    have hq := Prf.allE (var 0) hg
    simp only [Fm.subst_imp, subst_lt, subst_size, ZT.subst_eq, ZB.subst_val, ZT.subst_mul,
      subst_primaryValue, subst_triangular, Syn.subst_var, Syn.inst_zero,
      subst_up_shift_raw, subst_inst_shift_raw, zt_subst_inst_up_shift] at hq
    have hgv := hq.impE hX
    let S (u : PTm n) := Syn.subst (fun i => var i.succ) u
    let Δ := lt (var 0) (size (S p) (S m) (S t)) :: List.map Fm.shift Γ
    have htv := triPrimaryZB_val (Γ := Δ) (S p) (S N) (S d) (S H) (S m) (S t) (S D) (S T) (var 0)
    apply ZT.derive
    rw [ZT.toZ_eq hgv, ZT.toZ_mul, ZT.toZ_mul, ZT.toZ_eq htv]
  have hsum0 : Γ ⊢[PRAAx] ZT.eq (triPrimaryZB.sum (size p m t) z) (ZT.ofNat zero) := by
    refine primary_triangular_sum h hn hm ht hD hT ?_
    unfold triangularValues
    dsimp only [z]
    ipra_enter [_hX] using [subst_size, ZT.subst_eq, ZB.subst_val, subst_primaryValue,
      subst_triangular, subst_triPrimaryData]
    exact triPrimaryZB_val (Syn.shift p) (Syn.shift N) (Syn.shift d) (Syn.shift H)
      (Syn.shift m) (Syn.shift t) (Syn.shift D) (Syn.shift T) (var 0)
  apply ZT.derive
  rw [hscale, ZT.toZ_eq hsum0, ZT.toZ_ofNat]
  simp

/-- 5. Weighted strict-block cancellation over a right unipotent coset `A · conjUnipotent(Y)`. -/
theorem primary_weighted_right_coset_cancel (g : ZB) (K : ZT n)
    {p N P L d H m t A D X T y : PTm n}
    (h : Γ ⊢[PRAAx] valid p d H) (hbc : Γ ⊢[PRAAx] basisChange p N P L)
    (hn : Γ ⊢[PRAAx] N ≐ m + t) (hm : Γ ⊢[PRAAx] le one m) (ht : Γ ⊢[PRAAx] le one t)
    (hA : Γ ⊢[PRAAx] lt A (size p N N)) (hD : Γ ⊢[PRAAx] isGL p m D)
    (hX : Γ ⊢[PRAAx] lt X (size p m t)) (hT : Γ ⊢[PRAAx] lt T (size p t t))
    (hconj : Γ ⊢[PRAAx] conjugate p N L P A ≐ triangular p N m t D X T)
    (hg : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (size p m t)) ⟶
      ZT.eq (g.val (var 0) (Syn.shift y))
        (K.subst (fun i => var i.succ) *
          primaryValue (Syn.shift p) (Syn.shift N) (Syn.shift d) (Syn.shift H)
            (mul (Syn.shift p) (Syn.shift N) (Syn.shift N) (Syn.shift N) (Syn.shift A)
              (conjUnipotent (Syn.shift p) (Syn.shift N) (Syn.shift P) (Syn.shift L)
                (Syn.shift m) (Syn.shift t) (var 0)))))) :
    Γ ⊢[PRAAx] ZT.eq (g.sum (size p m t) y) (ZT.ofNat zero) := by
  let pz := primaryParam p N d H
  let zs := rightCosetShiftData p N P L m t A pz
  let zc := rightCosetData p N P L m t D T pz
  have hscale : ZT.toZ Γ (g.sum (size p m t) y) =
      ZT.toZ Γ K * ZT.toZ Γ ((rightCosetShiftZB primaryZB).sum (size p m t) zs) := by
    refine ZB.toZ_sum_scale g (rightCosetShiftZB primaryZB) K (size p m t) y zs ?_
    dsimp only [zs, pz]
    ipra_enter [hY] with [hg] using [subst_size, ZT.subst_eq, ZB.subst_val, ZT.subst_mul,
      subst_primaryValue, subst_mul, subst_conjUnipotent, subst_rightCosetShiftData, subst_primaryParam]
    have hq := Prf.allE (var 0) hg
    simp only [Fm.subst_imp, subst_lt, subst_size, ZT.subst_eq, ZB.subst_val, ZT.subst_mul,
      subst_primaryValue, subst_mul, subst_conjUnipotent, Syn.subst_var, Syn.inst_zero,
      subst_up_shift_raw, subst_inst_shift_raw, zt_subst_inst_up_shift] at hq
    have hgv := hq.impE hY
    let p' := Syn.shift p; let N' := Syn.shift N; let P' := Syn.shift P; let L' := Syn.shift L
    let d' := Syn.shift d; let H' := Syn.shift H; let m' := Syn.shift m; let t' := Syn.shift t
    let A' := Syn.shift A; let Y : PTm (n + 1) := var 0
    let Δ := lt Y (size p' m' t') :: Γ.map Fm.shift
    have hp_at := rightCosetShiftBody_at (Γ := Δ) primaryZB.pos p' N' P' L' m' t' A' (primaryParam p' N' d' H') Y
    have hn_at := rightCosetShiftBody_at (Γ := Δ) primaryZB.neg p' N' P' L' m' t' A' (primaryParam p' N' d' H') Y
    have hpv := primaryZB_val (Γ := Δ) p' N' d' H' (mul p' N' N' N' A' (conjUnipotent p' N' P' L' m' t' Y))
    apply ZT.derive
    have hcv : ZT.toZ Δ ((rightCosetShiftZB primaryZB).val Y
        (rightCosetShiftData p' N' P' L' m' t' A' (primaryParam p' N' d' H'))) =
        ZT.toZ Δ (primaryValue p' N' d' H' (mul p' N' N' N' A' (conjUnipotent p' N' P' L' m' t' Y))) := by
      simp only [ZT.toZ, ZB.val, rightCosetShiftZB]
      rw [natEq hp_at, natEq hn_at]
      exact ZT.toZ_eq hpv
    rw [ZT.toZ_eq hgv, ZT.toZ_mul, ZT.toZ_mul]
    exact congrArg (ZT.toZ Δ (ZT.subst (fun i => var i.succ) K) * ·) hcv.symm
  have hcoset := unipotent_right_coset_signed_sum_eq primaryZB (base h) hbc hn hA hD hX hT hconj (z := pz)
  have htri0 : Γ ⊢[PRAAx] ZT.eq ((rightCosetZB primaryZB).sum (size p m t) zc) (ZT.ofNat zero) := by
    refine primary_triangular_sum h hn hm ht hD.andE₁ hT ?_
    unfold triangularValues
    dsimp only [zc, pz]
    ipra_enter [_hY] with [h, hbc] using [subst_size, ZT.subst_eq, ZB.subst_val,
      subst_primaryValue, subst_triangular, subst_rightCosetData, subst_primaryParam,
      subst_valid, subst_basisChange]
    let p' := Syn.shift p; let N' := Syn.shift N; let P' := Syn.shift P; let L' := Syn.shift L
    let d' := Syn.shift d; let H' := Syn.shift H; let m' := Syn.shift m; let t' := Syn.shift t
    let D' := Syn.shift D; let T' := Syn.shift T; let Y : PTm (n + 1) := var 0
    let Δ := lt Y (size p' m' t') :: Γ.map Fm.shift
    have hp_at := rightCosetBody_at (Γ := Δ) primaryZB.pos p' N' P' L' m' t' D' T' (primaryParam p' N' d' H') Y
    have hn_at := rightCosetBody_at (Γ := Δ) primaryZB.neg p' N' P' L' m' t' D' T' (primaryParam p' N' d' H') Y
    have hpv := primaryZB_val (Γ := Δ) p' N' d' H' (conjugate p' N' P' L' (triangular p' N' m' t' D' Y T'))
    have hce := (primary_conjugate_eq (Γ := Δ) h hbc (A := triangular p' N' m' t' D' Y T')).andE₂
    apply ZT.derive
    have hcv : ZT.toZ Δ ((rightCosetZB primaryZB).val Y
        (rightCosetData p' N' P' L' m' t' D' T' (primaryParam p' N' d' H'))) =
        ZT.toZ Δ (primaryValue p' N' d' H' (triangular p' N' m' t' D' Y T')) := by
      simp only [ZT.toZ, ZB.val, rightCosetZB]
      rw [natEq hp_at, natEq hn_at]
      exact (ZT.toZ_eq hpv).trans (ZT.toZ_eq hce)
    exact hcv
  apply ZT.derive
  rw [hscale, ZT.toZ_eq hcoset, ZT.toZ_eq htri0, ZT.toZ_ofNat]
  simp

/-! ## Section 2 — Concrete diagonal subblock extraction `diagBlock` & block-upper homomorphism -/

/-- Principal diagonal `w × w` subblock at rows/columns `[a, a + w)` of an `N × N` matrix
(`N = a + (w + b)`). -/
def diagBlock (p N a w b M : PTm n) : PTm n :=
  upperPart p w b w (lowerPart p a (w + b) w (rem (quo M (size p N a)) (size p N w)))

ipra_subst diagBlock
  [subst_upperPart, subst_lowerPart, subst_rem_local, subst_quo_local, subst_size, PTm.subst_add]

private theorem diagBlock_congr_mat {p N a w b M₁ M₂ : PTm n}
    (h : Γ ⊢[PRAAx] M₁ ≐ M₂) :
    Γ ⊢[PRAAx] diagBlock p N a w b M₁ ≐ diagBlock p N a w b M₂ := by
  ipra_rw [h] using [subst_diagBlock]

private theorem triangular_congr_mid {p N m t D X₁ X₂ T : PTm n}
    (h : Γ ⊢[PRAAx] X₁ ≐ X₂) :
    Γ ⊢[PRAAx] triangular p N m t D X₁ T ≐ triangular p N m t D X₂ T := by
  ipra_rw [h] using [subst_triangular]

/-- 6. Range bound for `diagBlock`. -/
theorem diagBlock_lt (p N a w b M : PTm n) (h1 : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] lt (diagBlock p N a w b M) (size p w w) :=
  upperPart_lt w b w _ h1

/-- 7. Entrywise readback of `diagBlock`: entry `(r, c)` equals entry `(a + r, a + c)` of `M`. -/
theorem diagBlock_at {p N a w b M r c : PTm n}
    (h1 : Γ ⊢[PRAAx] le one p) (hn : Γ ⊢[PRAAx] N ≐ a + (w + b))
    (hM : Γ ⊢[PRAAx] lt M (size p N N)) (hr : Γ ⊢[PRAAx] lt r w) (hc : Γ ⊢[PRAAx] lt c w) :
    Γ ⊢[PRAAx] entry p w (diagBlock p N a w b M) r c ≐ entry p N M (a + r) (a + c) := by
  have h1p := horizontal_parts h1 hn hM
  let Q := quo M (size p N a)
  have hQ_lt : Γ ⊢[PRAAx] lt Q (size p N (w + b)) := h1p.andE₂.andE₁
  let S := rem Q (size p N w)
  have hS_lt : Γ ⊢[PRAAx] lt S (size p N w) :=
    (div_mod_at (x := Q) (size_pos_succ p N w h1)).andE₂
  let T := lowerPart p a (w + b) w S
  have hT_lt : Γ ⊢[PRAAx] lt T (size p (w + b) w) := lowerPart_lt a (w + b) w S h1
  have hr_wb : Γ ⊢[PRAAx] lt r (w + b) := lt_of_lt_of_le hr (le_add_right w b)
  have hr_N : Γ ⊢[PRAAx] lt (a + r) N :=
    lt_congr (.eqRefl _) hn.eqSymm (LeanProofs.IPRA.Order.add_lt_add_left a hr_wb)
  have h1e := upperPart_at h1 (.eqRefl (w + b)) hT_lt hr hc
  have h2e := lowerPart_at h1 hn hS_lt hr_wb hc
  have hQ_eq : Γ ⊢[PRAAx] Q ≐ horizontal p N w S (quo Q (size p N w)) :=
    (horizontal_parts h1 (.eqRefl (w + b)) hQ_lt).andE₂.andE₂.eqSymm
  have h3e := (horizontal_left S (quo Q (size p N w)) h1 hr_N hc).eqSymm.eqTrans
    (entry_congr_mat hQ_eq.eqSymm)
  have h4e := horizontal_right Q c h1 h1p.andE₁ hr_N
  have h5e := entry_congr_mat (p := p) (N := N) (r := a + r) (c := a + c) h1p.andE₂.andE₂
  exact h1e.eqTrans (h2e.eqTrans (h3e.eqTrans (h4e.eqSymm.eqTrans h5e)))

/-- 8. `diagBlock` sends the identity matrix `unit p N` to `unit p w`. -/
theorem diagBlock_unit {p N a w b : PTm n}
    (hp : Γ ⊢[PRAAx] le two p) (hn : Γ ⊢[PRAAx] N ≐ a + (w + b)) :
    Γ ⊢[PRAAx] diagBlock p N a w b (unit p N) ≐ unit p w := by
  have h1 := le_trans Common.one_le_two hp
  refine LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.ext h1
    (diagBlock_lt p N a w b (unit p N) h1) (unit_lt w h1) ?_
  unfold agree sameColumn
  ipra_enter [hc, hr] with [hp, h1, hn] using [subst_lt, subst_entry, subst_diagBlock, subst_unit]
  let p2 := Syn.shift (Syn.shift p); let N2 := Syn.shift (Syn.shift N)
  let a2 := Syn.shift (Syn.shift a); let w2 := Syn.shift (Syn.shift w)
  let b2 := Syn.shift (Syn.shift b); let c : PTm (n + 2) := var 1; let r : PTm (n + 2) := var 0
  let Δ := lt r w2 :: lt c w2 :: List.map (Fm.shift ∘ Fm.shift) Γ
  have hrN : Δ ⊢[PRAAx] lt (a2 + r) N2 :=
    lt_congr (.eqRefl _) hn.eqSymm (LeanProofs.IPRA.Order.add_lt_add_left a2 (lt_of_lt_of_le hr (le_add_right w2 b2)))
  have hcN : Δ ⊢[PRAAx] lt (a2 + c) N2 :=
    lt_congr (.eqRefl _) hn.eqSymm (LeanProofs.IPRA.Order.add_lt_add_left a2 (lt_of_lt_of_le hc (le_add_right w2 b2)))
  have hda := diagBlock_at h1 hn (unit_lt N2 h1) hr hc
  have hu1 := unit_at hp hrN hcN
  have hu2 := unit_at hp hr hc
  have heqb : Δ ⊢[PRAAx] eqb (a2 + c) (a2 + r) ≐ eqb c r := by
    refine .orE (eq_or_ne c r) ?_ ?_
    · exact (eqb_of_eq (congrAdd (.eqRefl a2) Prf.hyp0)).eqTrans (eqb_of_eq Prf.hyp0).eqSymm
    · have hne : (neg (c ≐ r)) :: Δ ⊢[PRAAx] neg (a2 + c ≐ a2 + r) :=
        .impI (Prf.hyp1.impE (add_left_cancel Prf.hyp0))
      exact (eqb_zero_of_ne_local hne).eqTrans (eqb_zero_of_ne_local Prf.hyp0).eqSymm
  exact hda.eqTrans (hu1.eqTrans (heqb.eqTrans hu2.eqSymm))

/-- 9. `diagBlock` is multiplicative on pairs whose off-diagonal lower blocks vanish at `[a, a + w)`. -/
theorem diagBlock_mul_of_blockUpper {p N a w b A B : PTm n}
    (h1 : Γ ⊢[PRAAx] le one p) (hn : Γ ⊢[PRAAx] N ≐ a + (w + b))
    (hA : Γ ⊢[PRAAx] lt A (size p N N)) (hB : Γ ⊢[PRAAx] lt B (size p N N))
    (hA_low : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift w) ⟶
      Fm.all (lt (var 0) (Syn.shift (Syn.shift a)) ⟶
        entry (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift N)) (Syn.shift (Syn.shift A))
          (Syn.shift (Syn.shift a) + var 1) (var 0) ≐ zero)))
    (hB_low : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift b) ⟶
      Fm.all (lt (var 0) (Syn.shift (Syn.shift w)) ⟶
        entry (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift N)) (Syn.shift (Syn.shift B))
          (Syn.shift (Syn.shift a) + Syn.shift (Syn.shift w) + var 1)
          (Syn.shift (Syn.shift a) + var 0) ≐ zero))) :
    Γ ⊢[PRAAx] diagBlock p N a w b (mul p N N N A B) ≐
      mul p w w w (diagBlock p N a w b A) (diagBlock p N a w b B) := by
  refine LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.ext h1
    (diagBlock_lt p N a w b _ h1) (mul_lt w w w _ _ h1) ?_
  unfold agree sameColumn
  ipra_enter [hc, hr] with [h1, hn, hA, hB, hA_low, hB_low]
    using [subst_lt, subst_entry, subst_diagBlock, subst_mul, subst_up_shift_raw]
  let p2 := Syn.shift (Syn.shift p); let N2 := Syn.shift (Syn.shift N)
  let a2 := Syn.shift (Syn.shift a); let w2 := Syn.shift (Syn.shift w)
  let b2 := Syn.shift (Syn.shift b); let A2 := Syn.shift (Syn.shift A); let B2 := Syn.shift (Syn.shift B)
  let c : PTm (n + 2) := var 1; let r : PTm (n + 2) := var 0
  let Δ := lt r w2 :: lt c w2 :: List.map (Fm.shift ∘ Fm.shift) Γ
  have hrN : Δ ⊢[PRAAx] lt (a2 + r) N2 :=
    lt_congr (.eqRefl _) hn.eqSymm (LeanProofs.IPRA.Order.add_lt_add_left a2 (lt_of_lt_of_le hr (le_add_right w2 b2)))
  have hcN : Δ ⊢[PRAAx] lt (a2 + c) N2 :=
    lt_congr (.eqRefl _) hn.eqSymm (LeanProofs.IPRA.Order.add_lt_add_left a2 (lt_of_lt_of_le hc (le_add_right w2 b2)))
  have hLHS := (diagBlock_at h1 hn (mul_lt N2 N2 N2 A2 B2 h1) hr hc).eqTrans
    (mul_at N2 A2 B2 h1 hrN hcN)
  have hRHS := mul_at w2 (diagBlock p2 N2 a2 w2 b2 A2) (diagBlock p2 N2 a2 w2 b2 B2) h1 hr hc
  have hdot : Δ ⊢[PRAAx] dot p2 N2 N2 A2 B2 (a2 + r) (a2 + c) ≐
      dot p2 w2 w2 (diagBlock p2 N2 a2 w2 b2 A2) (diagBlock p2 N2 a2 w2 b2 B2) r c := by
    unfold dot
    let zbig := pairT (pairT (a2 + r) (a2 + c)) (LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.args p2 N2 N2 A2 B2)
    have hsp1 := sum_split_of_eq factor (x := zbig) hn
    have hsp2 := sum_split_of_eq (Γ := Δ) (offB factor) (x := pairT a2 zbig) (.eqRefl (w2 + b2))
    have hlow0 : Δ ⊢[PRAAx] ap2 (sumF factor) a2 zbig ≐ zero := by
      refine sum_zero_of_bounded factor zbig a2 ?_
      ipra_enter [hl] with [hA_low, hr] using [subst_lt, subst_entry, subst_up_shift_raw]
      let Δl := lt (var 0) (Syn.shift a2) :: List.map Fm.shift Δ
      have hz_sh : Syn.shift zbig = pairT (pairT (Syn.shift a2 + Syn.shift r) (Syn.shift a2 + Syn.shift c))
          (LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.args
            (Syn.shift p2) (Syn.shift N2) (Syn.shift N2) (Syn.shift A2) (Syn.shift B2)) := by
        dsimp only [zbig, LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.args, Syn.shift]
        simp only [subst_pairT, PTm.subst_add]
      have hfac := factor_at (Γ := Δl) (Syn.shift p2) (Syn.shift N2) (Syn.shift N2)
        (Syn.shift A2) (Syn.shift B2) (Syn.shift a2 + Syn.shift r) (Syn.shift a2 + Syn.shift c) (var 0)
      have hq := all2_lt_at hA_low hr hl
      simp only [Fm.subst_eq, subst_entry, PTm.subst_add, PTm.subst_zero,
        subst_inst_up_inst_shift2, subst_inst_up_inst_var1, subst_inst_up_inst_var0] at hq
      change Δl ⊢[PRAAx] inst2 factor (var 0) (Syn.shift zbig) ≐ zero
      rw [hz_sh]
      exact hfac.eqTrans ((congrMul hq (.eqRefl _)).eqTrans (zero_mul _))
    have hhi0 : Δ ⊢[PRAAx] ap2 (sumF (offB (offB factor))) b2 (pairT w2 (pairT a2 zbig)) ≐ zero := by
      refine sum_zero_of_bounded (offB (offB factor)) (pairT w2 (pairT a2 zbig)) b2 ?_
      ipra_enter [hl] with [hB_low, hc] using [subst_lt, subst_entry, subst_up_shift_raw]
      let Δl := lt (var 0) (Syn.shift b2) :: List.map Fm.shift Δ
      have hz_sh : Syn.shift zbig = pairT (pairT (Syn.shift a2 + Syn.shift r) (Syn.shift a2 + Syn.shift c))
          (LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.args
            (Syn.shift p2) (Syn.shift N2) (Syn.shift N2) (Syn.shift A2) (Syn.shift B2)) := by
        dsimp only [zbig, LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.args, Syn.shift]
        simp only [subst_pairT, PTm.subst_add]
      have ho1 := inst2_offB_pair (Γ := Δl) (offB factor) (var 0) (Syn.shift w2) (pairT (Syn.shift a2) (Syn.shift zbig))
      have ho2 := inst2_offB_pair (Γ := Δl) factor (Syn.shift w2 + var 0) (Syn.shift a2) (Syn.shift zbig)
      have hfac := factor_at (Γ := Δl) (Syn.shift p2) (Syn.shift N2) (Syn.shift N2)
        (Syn.shift A2) (Syn.shift B2) (Syn.shift a2 + Syn.shift r) (Syn.shift a2 + Syn.shift c)
        (Syn.shift a2 + (Syn.shift w2 + var 0))
      have hb0 := all2_lt_at hB_low hl hc
      simp only [Fm.subst_eq, subst_entry, PTm.subst_add, PTm.subst_zero,
        subst_inst_up_inst_shift2, subst_inst_up_inst_var1, subst_inst_up_inst_var0] at hb0
      have hrow_e : Δl ⊢[PRAAx] entry (Syn.shift p2) (Syn.shift N2) (Syn.shift B2) (Syn.shift a2 + (Syn.shift w2 + var 0)) (Syn.shift a2 + Syn.shift c) ≐
          entry (Syn.shift p2) (Syn.shift N2) (Syn.shift B2) (Syn.shift a2 + Syn.shift w2 + var 0) (Syn.shift a2 + Syn.shift c) :=
        entry_congr_row (add_assoc (Syn.shift a2) (Syn.shift w2) (var 0)).eqSymm
      have hstep : Δl ⊢[PRAAx] inst2 factor (Syn.shift a2 + (Syn.shift w2 + var 0)) (Syn.shift zbig) ≐ zero := by
        rw [hz_sh]
        exact hfac.eqTrans ((congrMul (.eqRefl _) (hrow_e.eqTrans hb0)).eqTrans (mul_zero _))
      exact ho1.eqTrans (ho2.eqTrans hstep)
    have hmid : Δ ⊢[PRAAx] ap2 (sumF (offB factor)) w2 (pairT a2 zbig) ≐
        ap2 (sumF factor) w2 (pairT (pairT r c)
          (LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.args p2 w2 w2
            (diagBlock p2 N2 a2 w2 b2 A2) (diagBlock p2 N2 a2 w2 b2 B2))) := by
      refine sum_congr_bounded _ _ _ _ _ ?_
      ipra_enter [hl] with [h1, hn, hA, hB, hr, hc]
        using [subst_lt, subst_entry, subst_diagBlock, subst_pairT]
      let Δl := lt (var 0) (Syn.shift w2) :: List.map Fm.shift Δ
      have hz_sh : Syn.shift zbig = pairT (pairT (Syn.shift a2 + Syn.shift r) (Syn.shift a2 + Syn.shift c))
          (LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.args
            (Syn.shift p2) (Syn.shift N2) (Syn.shift N2) (Syn.shift A2) (Syn.shift B2)) := by
        dsimp only [zbig, LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.args, Syn.shift]
        simp only [subst_pairT, PTm.subst_add]
      have ho := inst2_offB_pair (Γ := Δl) factor (var 0) (Syn.shift a2) (Syn.shift zbig)
      have hf1 := factor_at (Γ := Δl) (Syn.shift p2) (Syn.shift N2) (Syn.shift N2)
        (Syn.shift A2) (Syn.shift B2) (Syn.shift a2 + Syn.shift r) (Syn.shift a2 + Syn.shift c)
        (Syn.shift a2 + var 0)
      have hf2 := factor_at (Γ := Δl) (Syn.shift p2) (Syn.shift w2) (Syn.shift w2)
        (diagBlock (Syn.shift p2) (Syn.shift N2) (Syn.shift a2) (Syn.shift w2) (Syn.shift b2) (Syn.shift A2))
        (diagBlock (Syn.shift p2) (Syn.shift N2) (Syn.shift a2) (Syn.shift w2) (Syn.shift b2) (Syn.shift B2))
        (Syn.shift r) (Syn.shift c) (var 0)
      have hdaA := diagBlock_at (Γ := Δl) h1 hn hA hr hl
      have hdaB := diagBlock_at (Γ := Δl) h1 hn hB hl hc
      have hstep : Δl ⊢[PRAAx] inst2 factor (Syn.shift a2 + var 0) (Syn.shift zbig) ≐
          inst2 factor (var 0) (pairT (pairT (Syn.shift r) (Syn.shift c))
            (LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.args
              (Syn.shift p2) (Syn.shift w2) (Syn.shift w2)
              (diagBlock (Syn.shift p2) (Syn.shift N2) (Syn.shift a2) (Syn.shift w2) (Syn.shift b2) (Syn.shift A2))
              (diagBlock (Syn.shift p2) (Syn.shift N2) (Syn.shift a2) (Syn.shift w2) (Syn.shift b2) (Syn.shift B2)))) := by
        rw [hz_sh]
        exact hf1.eqTrans ((congrMul hdaA.eqSymm hdaB.eqSymm).eqTrans hf2.eqSymm)
      have hgoal := ho.eqTrans hstep
      dsimp only [LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.args, Syn.shift] at hgoal ⊢
      exact hgoal
    exact hsp1.eqTrans ((congrAdd hlow0 (hsp2.eqTrans ((congrAdd hmid hhi0).eqTrans (add_zero _)))).eqTrans (zero_add _))
  exact hLHS.eqTrans ((congrAp2 remF hdot (.eqRefl p2)).eqTrans hRHS.eqSymm)

/-- 10. Splitting a `diagBlock` of width `w = m + t` along a vanishing lower-left subblock recovers
a 2×2 `triangular` matrix whose diagonals are the two child `diagBlock`s. -/
theorem diagBlock_split_is_triangular {p N a w m t b M : PTm n}
    (h1 : Γ ⊢[PRAAx] le one p) (hn : Γ ⊢[PRAAx] N ≐ a + (w + b)) (hw : Γ ⊢[PRAAx] w ≐ m + t)
    (hM : Γ ⊢[PRAAx] lt M (size p N N))
    (hlow : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift t) ⟶
      Fm.all (lt (var 0) (Syn.shift (Syn.shift m)) ⟶
        entry (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift N)) (Syn.shift (Syn.shift M))
          (Syn.shift (Syn.shift a) + Syn.shift (Syn.shift m) + var 1)
          (Syn.shift (Syn.shift a) + var 0) ≐ zero))) :
    Γ ⊢[PRAAx] diagBlock p N a w b M ≐
      triangular p w m t (diagBlock p N a m (t + b) M)
        (topRightBlock p w m t (diagBlock p N a w b M))
        (diagBlock p N (a + m) t b M) := by
  let D := diagBlock p N a w b M
  have hD_lt : Γ ⊢[PRAAx] lt D (size p w w) := diagBlock_lt p N a w b M h1
  have hbu_iff := blockUpper2_iff_triangular h1 hw hD_lt
  have hbu : Γ ⊢[PRAAx] BlockTriangular.isBlockUpper2 p w m t D := by
    unfold BlockTriangular.isBlockUpper2
    dsimp only [D]
    ipra_enter [hr, hmr, hc] with [h1, hn, hw, hM, hlow]
      using [subst_lt, subst_le, subst_entry, subst_diagBlock, subst_up_shift_raw]
    let p2 := Syn.shift (Syn.shift p); let N2 := Syn.shift (Syn.shift N)
    let a2 := Syn.shift (Syn.shift a); let w2 := Syn.shift (Syn.shift w)
    let m2 := Syn.shift (Syn.shift m); let t2 := Syn.shift (Syn.shift t)
    let b2 := Syn.shift (Syn.shift b); let M2 := Syn.shift (Syn.shift M)
    let r : PTm (n + 2) := var 1; let c : PTm (n + 2) := var 0
    have hr_eq := eq_add_of_le hmr
    have hi : _ ⊢[PRAAx] lt (monus r m2) t2 := Order.lt_of_add_lt_add_left (lt_congr hr_eq hw hr)
    have hcm_w : _ ⊢[PRAAx] lt c w2 := lt_congr (.eqRefl c) hw.eqSymm (lt_of_lt_of_le hc (le_add_right m2 t2))
    have hda := diagBlock_at h1 hn hM hr hcm_w
    have hrow_eq : _ ⊢[PRAAx] a2 + r ≐ a2 + m2 + monus r m2 :=
      (congrAdd (.eqRefl a2) hr_eq).eqTrans (add_assoc a2 m2 (monus r m2)).eqSymm
    have hq := all2_lt_at hlow hi hc
    simp only [Fm.subst_eq, subst_entry, PTm.subst_add, PTm.subst_zero,
      subst_inst_up_inst_shift2, subst_inst_up_inst_var1, subst_inst_up_inst_var0] at hq
    exact hda.eqTrans ((entry_congr_row hrow_eq).eqTrans hq)
  have htri := hbu_iff.2 (hbu_iff.1.mp hbu)
  have hparts := horizontal_parts h1 hw hD_lt
  have htl : Γ ⊢[PRAAx] topLeftBlock p w m t D ≐ diagBlock p N a m (t + b) M := by
    refine LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.ext h1
      (upperPart_lt m t m _ h1) (diagBlock_lt p N a m (t + b) M h1) ?_
    unfold agree sameColumn
    dsimp only [D] at hparts ⊢
    ipra_enter [hc, hr] with [h1, hn, hw, hM, hparts]
      using [subst_lt, subst_entry, subst_diagBlock, subst_upperPart, subst_rem_local, subst_size]
    let p2 := Syn.shift (Syn.shift p); let N2 := Syn.shift (Syn.shift N)
    let a2 := Syn.shift (Syn.shift a); let w2 := Syn.shift (Syn.shift w)
    let m2 := Syn.shift (Syn.shift m); let t2 := Syn.shift (Syn.shift t)
    let b2 := Syn.shift (Syn.shift b); let M2 := Syn.shift (Syn.shift M)
    let D2 := diagBlock p2 N2 a2 w2 b2 M2
    let c : PTm (n + 2) := var 1; let r : PTm (n + 2) := var 0
    have hrm_w : _ ⊢[PRAAx] lt r w2 :=
      lt_congr (.eqRefl _) hw.eqSymm (lt_of_lt_of_le hr (le_add_right _ _))
    have hcm_w : _ ⊢[PRAAx] lt c w2 :=
      lt_congr (.eqRefl _) hw.eqSymm (lt_of_lt_of_le hc (le_add_right _ _))
    have h1e := upperPart_at h1 hw hparts.andE₁ hr hc
    have h2e := (horizontal_left (rem D2 (size p2 w2 m2)) (quo D2 (size p2 w2 m2)) h1 hrm_w hc).eqSymm.eqTrans
      (entry_congr_mat (p := p2) (N := w2) (r := r) (c := c) hparts.andE₂.andE₂)
    have h3e := diagBlock_at h1 hn hM hrm_w hcm_w
    have hn_L : _ ⊢[PRAAx] N2 ≐ a2 + (m2 + (t2 + b2)) :=
      hn.eqTrans (congrAdd (.eqRefl _) ((congrAdd hw (.eqRefl _)).eqTrans (add_assoc _ _ _)))
    have h4e := diagBlock_at h1 hn_L hM hr hc
    exact h1e.eqTrans (h2e.eqTrans (h3e.eqTrans h4e.eqSymm))
  have hbr : Γ ⊢[PRAAx] botRightBlock p w m t D ≐ diagBlock p N (a + m) t b M := by
    refine LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.ext h1
      (lowerPart_lt m t t _ h1) (diagBlock_lt p N (a + m) t b M h1) ?_
    unfold agree sameColumn
    dsimp only [D] at hparts ⊢
    ipra_enter [hc, hr] with [h1, hn, hw, hM, hparts]
      using [subst_lt, subst_entry, subst_diagBlock, subst_lowerPart, subst_quo_local, subst_size]
    let p2 := Syn.shift (Syn.shift p); let N2 := Syn.shift (Syn.shift N)
    let a2 := Syn.shift (Syn.shift a); let w2 := Syn.shift (Syn.shift w)
    let m2 := Syn.shift (Syn.shift m); let t2 := Syn.shift (Syn.shift t)
    let b2 := Syn.shift (Syn.shift b); let M2 := Syn.shift (Syn.shift M)
    let D2 := diagBlock p2 N2 a2 w2 b2 M2
    let c : PTm (n + 2) := var 1; let r : PTm (n + 2) := var 0
    have hr_w : _ ⊢[PRAAx] lt (m2 + r) w2 := lt_congr (.eqRefl _) hw.eqSymm (LeanProofs.IPRA.Order.add_lt_add_left m2 hr)
    have hc_w : _ ⊢[PRAAx] lt (m2 + c) w2 := lt_congr (.eqRefl _) hw.eqSymm (LeanProofs.IPRA.Order.add_lt_add_left m2 hc)
    have h1e := lowerPart_at h1 hw hparts.andE₂.andE₁ hr hc
    have h2e := horizontal_right (quo D2 (size p2 w2 m2)) c h1 hparts.andE₁ hr_w
    have h3e := entry_congr_mat (p := p2) (N := w2) (r := m2 + r) (c := m2 + c) hparts.andE₂.andE₂
    have h4e := diagBlock_at h1 hn hM hr_w hc_w
    have hn_R : _ ⊢[PRAAx] N2 ≐ (a2 + m2) + (t2 + b2) :=
      hn.eqTrans ((congrAdd (.eqRefl a2) ((congrAdd hw (.eqRefl b2)).eqTrans (add_assoc m2 t2 b2))).eqTrans
        (add_assoc a2 m2 (t2 + b2)).eqSymm)
    have h5e := diagBlock_at h1 hn_R hM hr hc
    let Δbr := lt r t2 :: lt c t2 :: List.map (Fm.shift ∘ Fm.shift) Γ
    have hidx_r : Δbr ⊢[PRAAx] a2 + (m2 + r) ≐ (a2 + m2) + r := (add_assoc a2 m2 r).eqSymm
    have hidx_c : Δbr ⊢[PRAAx] a2 + (m2 + c) ≐ (a2 + m2) + c := (add_assoc a2 m2 c).eqSymm
    exact h1e.eqTrans (h2e.eqSymm.eqTrans (h3e.eqTrans (h4e.eqTrans
      ((entry_congr_row hidx_r).eqTrans ((entry_congr_col hidx_c).eqTrans h5e.eqSymm)))))
  exact htri.eqTrans (LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.horizontal_eq p w m
    (LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.vertical_eq p m t m htl (.eqRefl zero))
    (LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.vertical_eq p m t t (.eqRefl _) hbr))

/-! ## Section 3 — Embedded middle-block unipotent shear `midUnipotent` & strict-block cancellation -/

/-- Block-unitriangular `N × N` matrix embedding `Y ∈ M_{m × t}(𝔽_p)` at `[a, a + m) × [a + m, a + m + t)`
with `unit` on the diagonal and zeros elsewhere (`N = a + (m + t + b)`). -/
def midUnipotent (p N a m t b Y : PTm n) : PTm n :=
  triangular p N a (m + t + b) (unit p a) zero
    (triangular p (m + t + b) (m + t) b
      (triangular p (m + t) m t (unit p m) Y (unit p t)) zero (unit p b))

ipra_subst midUnipotent [subst_triangular, subst_unit, PTm.subst_add]

/-- 11. Every embedded middle-block unipotent matrix lies in `GL_N(𝔽_p)`. -/
theorem midUnipotent_isGL {p N a m t b Y : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hn : Γ ⊢[PRAAx] N ≐ a + (m + t + b))
    (hY : Γ ⊢[PRAAx] lt Y (size p m t)) :
    Γ ⊢[PRAAx] isGL p N (midUnipotent p N a m t b Y) := by
  have h1 := le_trans Common.one_le_two hp.andE₁
  have hUa := isGL_unit p a hp.andE₁
  have hUm := isGL_unit p m hp.andE₁
  have hUt := isGL_unit p t hp.andE₁
  have hUb := isGL_unit p b hp.andE₁
  have hinner := (triangular_isGL_iff hp (.eqRefl (m + t)) hUm.andE₁ hY hUt.andE₁).mpr (.andI hUm hUt)
  have hmid := (triangular_isGL_iff hp (.eqRefl (m + t + b)) hinner.andE₁ (zero_lt (m + t) b h1) hUb.andE₁).mpr
    (.andI hinner hUb)
  exact (triangular_isGL_iff hp hn hUa.andE₁ (zero_lt a (m + t + b) h1) hmid.andE₁).mpr (.andI hUa hmid)

/-- 12. Exact entrywise specification of `midUnipotent`. -/
theorem midUnipotent_entry_cases {p N a m t b Y r c : PTm n}
    (hp : Γ ⊢[PRAAx] le two p) (hn : Γ ⊢[PRAAx] N ≐ a + (m + t + b))
    (hY : Γ ⊢[PRAAx] lt Y (size p m t))
    (hr : Γ ⊢[PRAAx] lt r N) (hc : Γ ⊢[PRAAx] lt c N) :
    Γ ⊢[PRAAx]
      ((r ≐ c) ⟶ entry p N (midUnipotent p N a m t b Y) r c ≐ one) ⋏
      ((le a r ⋏ lt r (a + m) ⋏ le (a + m) c ⋏ lt c (a + m + t)) ⟶
        entry p N (midUnipotent p N a m t b Y) r c ≐
          entry p m Y (monus r a) (monus c (a + m))) ⋏
      ((neg (r ≐ c) ⋏ neg (le a r ⋏ lt r (a + m) ⋏ le (a + m) c ⋏ lt c (a + m + t))) ⟶
        entry p N (midUnipotent p N a m t b Y) r c ≐ zero) := by
  have h1 := le_trans Common.one_le_two hp
  let M_in := triangular p (m + t) m t (unit p m) Y (unit p t)
  let M_mid := triangular p (m + t + b) (m + t) b M_in zero (unit p b)
  have hMin_lt : Γ ⊢[PRAAx] lt M_in (size p (m + t) (m + t)) :=
    horizontal_lt (.eqRefl _) (vertical_lt m (unit p m) zero h1 (.eqRefl _)) (vertical_lt t Y (unit p t) h1 (.eqRefl _))
  have hMmid_lt : Γ ⊢[PRAAx] lt M_mid (size p (m + t + b) (m + t + b)) :=
    horizontal_lt (.eqRefl _) (vertical_lt (m + t) M_in zero h1 (.eqRefl _)) (vertical_lt b zero (unit p b) h1 (.eqRefl _))
  have hq_out := triangular_entry_at h1 hn (unit_lt a h1) (zero_lt a (m + t + b) h1) hMmid_lt hr hc
  have hspec_all : ∀ {Δ : List (Fm PTm n)}, (Δ ⊢[PRAAx] le two p) → (Δ ⊢[PRAAx] N ≐ a + (m + t + b)) →
      (Δ ⊢[PRAAx] lt Y (size p m t)) → (Δ ⊢[PRAAx] lt r N) → (Δ ⊢[PRAAx] lt c N) →
      (Δ ⊢[PRAAx]
        ((r ≐ c) ⟶ entry p N (midUnipotent p N a m t b Y) r c ≐ one) ⋏
        ((le a r ⋏ lt r (a + m) ⋏ le (a + m) c ⋏ lt c (a + m + t)) ⟶
          entry p N (midUnipotent p N a m t b Y) r c ≐ entry p m Y (monus r a) (monus c (a + m))) ⋏
        ((neg (r ≐ c) ⋏ neg (le a r ⋏ lt r (a + m) ⋏ le (a + m) c ⋏ lt c (a + m + t))) ⟶
          entry p N (midUnipotent p N a m t b Y) r c ≐ zero)) := by
    intro Δ hpΔ hnΔ hYΔ hrΔ hcΔ
    have h1Δ := le_trans Common.one_le_two hpΔ
    have hq0 := triangular_entry_at h1Δ hnΔ (unit_lt a h1Δ) (zero_lt a (m + t + b) h1Δ)
      (horizontal_lt (.eqRefl _) (vertical_lt (m + t) M_in zero h1Δ (.eqRefl _))
        (vertical_lt b zero (unit p b) h1Δ (.eqRefl _))) hrΔ hcΔ
    have h_eq : Δ ⊢[PRAAx] (r ≐ c) ⟶ entry p N (midUnipotent p N a m t b Y) r c ≐ one := by
      refine .impI ?_
      have hrc : (r ≐ c) :: Δ ⊢[PRAAx] r ≐ c := Prf.hyp0
      refine .orE (lt_or_le r a) ?_ ?_
      · have hra : lt r a :: (r ≐ c) :: Δ ⊢[PRAAx] lt r a := Prf.hyp0
        have hca := lt_congr hrc.wk (.eqRefl a) hra
        exact (hq0.andE₁.wk.wk.impE (.andI hra hca)).eqTrans ((unit_at hpΔ.wk.wk hra hca).eqTrans (eqb_of_eq hrc.wk.eqSymm))
      · have har : le a r :: (r ≐ c) :: Δ ⊢[PRAAx] le a r := Prf.hyp0
        have hac := le_congr (.eqRefl a) hrc.wk har
        let r' := monus r a; let c' := monus c a
        have hr' : le a r :: (r ≐ c) :: Δ ⊢[PRAAx] lt r' (m + t + b) :=
          Order.lt_of_add_lt_add_left (lt_congr (eq_add_of_le har) hnΔ.wk.wk hrΔ.wk.wk)
        have hc' : le a r :: (r ≐ c) :: Δ ⊢[PRAAx] lt c' (m + t + b) :=
          Order.lt_of_add_lt_add_left (lt_congr (eq_add_of_le hac) hnΔ.wk.wk hcΔ.wk.wk)
        have hrc' : le a r :: (r ≐ c) :: Δ ⊢[PRAAx] r' ≐ c' :=
          congr_monus hrc.wk (.eqRefl a)
        have hq1 := triangular_entry_at h1Δ.wk.wk (.eqRefl (m + t + b))
          (horizontal_lt (.eqRefl _) (vertical_lt m (unit p m) zero h1Δ.wk.wk (.eqRefl _)) (vertical_lt t Y (unit p t) h1Δ.wk.wk (.eqRefl _)))
          (zero_lt (m + t) b h1Δ.wk.wk) (unit_lt b h1Δ.wk.wk) hr' hc'
        have he1 := hq0.andE₂.andE₂.andE₂.wk.wk.impE (.andI har hac)
        refine he1.eqTrans (.orE (lt_or_le r' (m + t)) ?_ ?_)
        · have hr'mt : lt r' (m + t) :: le a r :: (r ≐ c) :: Δ ⊢[PRAAx] lt r' (m + t) := Prf.hyp0
          have hc'mt := lt_congr hrc'.wk (.eqRefl _) hr'mt
          have hq2 := triangular_entry_at h1Δ.wk.wk.wk (.eqRefl (m + t)) (unit_lt m h1Δ.wk.wk.wk) hYΔ.wk.wk.wk (unit_lt t h1Δ.wk.wk.wk) hr'mt hc'mt
          refine (hq1.andE₁.wk.impE (.andI hr'mt hc'mt)).eqTrans (.orE (lt_or_le r' m) ?_ ?_)
          · have hr'm : lt r' m :: lt r' (m + t) :: le a r :: (r ≐ c) :: Δ ⊢[PRAAx] lt r' m := Prf.hyp0
            have hc'm := lt_congr hrc'.wk.wk (.eqRefl m) hr'm
            exact (hq2.andE₁.wk.impE (.andI hr'm hc'm)).eqTrans ((unit_at hpΔ.wk.wk.wk.wk hr'm hc'm).eqTrans (eqb_of_eq hrc'.wk.wk.eqSymm))
          · have hmr' : le m r' :: lt r' (m + t) :: le a r :: (r ≐ c) :: Δ ⊢[PRAAx] le m r' := Prf.hyp0
            have hmc' := le_congr (.eqRefl m) hrc'.wk.wk hmr'
            have hr'' : le m r' :: lt r' (m + t) :: le a r :: (r ≐ c) :: Δ ⊢[PRAAx] lt (monus r' m) t :=
              Order.lt_of_add_lt_add_left (lt_congr (eq_add_of_le hmr') (.eqRefl (m + t)) hr'mt.wk)
            have hc'' : le m r' :: lt r' (m + t) :: le a r :: (r ≐ c) :: Δ ⊢[PRAAx] lt (monus c' m) t :=
              Order.lt_of_add_lt_add_left (lt_congr (eq_add_of_le hmc') (.eqRefl (m + t)) hc'mt.wk)
            have hrc'' : le m r' :: lt r' (m + t) :: le a r :: (r ≐ c) :: Δ ⊢[PRAAx] monus c' m ≐ monus r' m :=
              congr_monus hrc'.wk.wk.eqSymm (.eqRefl m)
            exact (hq2.andE₂.andE₂.andE₂.wk.impE (.andI hmr' hmc')).eqTrans ((unit_at hpΔ.wk.wk.wk.wk hr'' hc'').eqTrans (eqb_of_eq hrc''))
        · have hmtr' : le (m + t) r' :: le a r :: (r ≐ c) :: Δ ⊢[PRAAx] le (m + t) r' := Prf.hyp0
          have hmtc' := le_congr (.eqRefl _) hrc'.wk hmtr'
          have hr'' : le (m + t) r' :: le a r :: (r ≐ c) :: Δ ⊢[PRAAx] lt (monus r' (m + t)) b :=
            Order.lt_of_add_lt_add_left (lt_congr (eq_add_of_le hmtr') (.eqRefl _) hr'.wk)
          have hc'' : le (m + t) r' :: le a r :: (r ≐ c) :: Δ ⊢[PRAAx] lt (monus c' (m + t)) b :=
            Order.lt_of_add_lt_add_left (lt_congr (eq_add_of_le hmtc') (.eqRefl _) hc'.wk)
          have hrc'' : le (m + t) r' :: le a r :: (r ≐ c) :: Δ ⊢[PRAAx] monus c' (m + t) ≐ monus r' (m + t) :=
            congr_monus hrc'.wk.eqSymm (.eqRefl (m + t))
          exact (hq1.andE₂.andE₂.andE₂.wk.impE (.andI hmtr' hmtc')).eqTrans ((unit_at hpΔ.wk.wk.wk hr'' hc'').eqTrans (eqb_of_eq hrc''))
    have h_mid : Δ ⊢[PRAAx] (le a r ⋏ lt r (a + m) ⋏ le (a + m) c ⋏ lt c (a + m + t)) ⟶
        entry p N (midUnipotent p N a m t b Y) r c ≐ entry p m Y (monus r a) (monus c (a + m)) := by
      refine .impI ?_
      let rect := le a r ⋏ lt r (a + m) ⋏ le (a + m) c ⋏ lt c (a + m + t)
      have har : rect :: Δ ⊢[PRAAx] le a r := Prf.hyp0.andE₁
      have hram : rect :: Δ ⊢[PRAAx] lt r (a + m) := Prf.hyp0.andE₂.andE₁
      have hamc : rect :: Δ ⊢[PRAAx] le (a + m) c := Prf.hyp0.andE₂.andE₂.andE₁
      have hcamt : rect :: Δ ⊢[PRAAx] lt c (a + m + t) := Prf.hyp0.andE₂.andE₂.andE₂
      have hac := le_trans (le_add_right a m) hamc
      let r' := monus r a; let c' := monus c a
      have hr'm : rect :: Δ ⊢[PRAAx] lt r' m := Order.lt_of_add_lt_add_left (lt_congr (eq_add_of_le har) (.eqRefl (a + m)) hram)
      have hmc' : rect :: Δ ⊢[PRAAx] le m c' := by
        have h1' := le_congr (.eqRefl (a + m)) (eq_add_of_le hac) hamc
        refine .orE (lt_or_le c' m) ?_ Prf.hyp0
        exact .botE _ (lt_irrefl _ _ (lt_of_lt_of_le (LeanProofs.IPRA.Order.add_lt_add_left a Prf.hyp0) h1'.wk))
      have hc'mt : rect :: Δ ⊢[PRAAx] lt c' (m + t) :=
        Order.lt_of_add_lt_add_left (lt_congr (eq_add_of_le hac) (add_assoc a m t) hcamt)
      have hr'mt : rect :: Δ ⊢[PRAAx] lt r' (m + t) := lt_of_lt_of_le hr'm (le_add_right m t)
      have hr'b : rect :: Δ ⊢[PRAAx] lt r' (m + t + b) := lt_of_lt_of_le hr'mt (le_add_right (m + t) b)
      have hc'b : rect :: Δ ⊢[PRAAx] lt c' (m + t + b) := lt_of_lt_of_le hc'mt (le_add_right (m + t) b)
      have hq1 := triangular_entry_at h1Δ.wk (.eqRefl (m + t + b))
        (horizontal_lt (.eqRefl _) (vertical_lt m (unit p m) zero h1Δ.wk (.eqRefl _)) (vertical_lt t Y (unit p t) h1Δ.wk (.eqRefl _)))
        (zero_lt (m + t) b h1Δ.wk) (unit_lt b h1Δ.wk) hr'b hc'b
      have hq2 := triangular_entry_at h1Δ.wk (.eqRefl (m + t)) (unit_lt m h1Δ.wk) hYΔ.wk (unit_lt t h1Δ.wk) hr'mt hc'mt
      have hcol_eq : rect :: Δ ⊢[PRAAx] monus c' m ≐ monus c (a + m) := by
        have h1' : rect :: Δ ⊢[PRAAx] (a + m) + monus c' m ≐ c :=
          (add_assoc a m (monus c' m)).eqTrans ((congrAdd (.eqRefl a) (eq_add_of_le hmc').eqSymm).eqTrans (eq_add_of_le hac).eqSymm)
        have h2' : rect :: Δ ⊢[PRAAx] (a + m) + monus c (a + m) ≐ c := (eq_add_of_le hamc).eqSymm
        exact add_left_cancel (h1'.eqTrans h2'.eqSymm)
      exact (hq0.andE₂.andE₂.andE₂.wk.impE (.andI har hac)).eqTrans
        ((hq1.andE₁.impE (.andI hr'mt hc'mt)).eqTrans
          ((hq2.andE₂.andE₂.andE₁.impE (.andI hr'm hmc')).eqTrans (entry_congr_col hcol_eq)))
    have h_zero : Δ ⊢[PRAAx] (neg (r ≐ c) ⋏ neg (le a r ⋏ lt r (a + m) ⋏ le (a + m) c ⋏ lt c (a + m + t))) ⟶
        entry p N (midUnipotent p N a m t b Y) r c ≐ zero := by
      refine .impI ?_
      let H0 := neg (r ≐ c) ⋏ neg (le a r ⋏ lt r (a + m) ⋏ le (a + m) c ⋏ lt c (a + m + t))
      have hne : H0 :: Δ ⊢[PRAAx] neg (r ≐ c) := Prf.hyp0.andE₁
      have hnot : H0 :: Δ ⊢[PRAAx] neg (le a r ⋏ lt r (a + m) ⋏ le (a + m) c ⋏ lt c (a + m + t)) := Prf.hyp0.andE₂
      refine .orE (lt_or_le r a) ?_ ?_
      · have hra : lt r a :: H0 :: Δ ⊢[PRAAx] lt r a := Prf.hyp0
        refine .orE (lt_or_le c a) ?_ ?_
        · have hca : lt c a :: lt r a :: H0 :: Δ ⊢[PRAAx] lt c a := Prf.hyp0
          have hne' : lt c a :: lt r a :: H0 :: Δ ⊢[PRAAx] neg (c ≐ r) :=
            .impI (hne.wk.wk.wk.impE (Prf.hyp0 : (c ≐ r) :: lt c a :: lt r a :: H0 :: Δ ⊢[PRAAx] c ≐ r).eqSymm)
          exact (hq0.andE₁.wk.wk.wk.impE (.andI hra.wk hca)).eqTrans ((unit_at hpΔ.wk.wk.wk hra.wk hca).eqTrans (eqb_zero_of_ne_local hne'))
        · have hca : le a c :: lt r a :: H0 :: Δ ⊢[PRAAx] le a c := Prf.hyp0
          exact (hq0.andE₂.andE₂.andE₁.wk.wk.wk.impE (.andI hra.wk hca)).eqTrans (entry_zero_mat_local h1Δ.wk.wk.wk)
      · have har : le a r :: H0 :: Δ ⊢[PRAAx] le a r := Prf.hyp0
        refine .orE (lt_or_le c a) ?_ ?_
        · have hca : lt c a :: le a r :: H0 :: Δ ⊢[PRAAx] lt c a := Prf.hyp0
          exact hq0.andE₂.andE₁.wk.wk.wk.impE (.andI har.wk hca)
        · let Δ3 := le a c :: le a r :: H0 :: Δ
          have hac : Δ3 ⊢[PRAAx] le a c := Prf.hyp0
          let r' := monus r a; let c' := monus c a
          have hr' : Δ3 ⊢[PRAAx] lt r' (m + t + b) := Order.lt_of_add_lt_add_left (lt_congr (eq_add_of_le har.wk) hnΔ.wk.wk.wk hrΔ.wk.wk.wk)
          have hc' : Δ3 ⊢[PRAAx] lt c' (m + t + b) := Order.lt_of_add_lt_add_left (lt_congr (eq_add_of_le hac) hnΔ.wk.wk.wk hcΔ.wk.wk.wk)
          have hne' : Δ3 ⊢[PRAAx] neg (c' ≐ r') := .impI (hne.wk.wk.wk.impE
            ((eq_add_of_le har.wk.wk).eqTrans ((congrAdd (.eqRefl a) (Prf.hyp0 : (c' ≐ r') :: Δ3 ⊢[PRAAx] c' ≐ r').eqSymm).eqTrans (eq_add_of_le hac.wk).eqSymm)))
          have hq1 := triangular_entry_at h1Δ.wk.wk.wk (.eqRefl (m + t + b))
            (horizontal_lt (.eqRefl _) (vertical_lt m (unit p m) zero h1Δ.wk.wk.wk (.eqRefl _)) (vertical_lt t Y (unit p t) h1Δ.wk.wk.wk (.eqRefl _)))
            (zero_lt (m + t) b h1Δ.wk.wk.wk) (unit_lt b h1Δ.wk.wk.wk) hr' hc'
          refine (hq0.andE₂.andE₂.andE₂.wk.wk.wk.impE (.andI har.wk hac)).eqTrans (.orE (lt_or_le r' (m + t)) ?_ ?_)
          · let Δ4 := lt r' (m + t) :: Δ3
            have hr'mt : Δ4 ⊢[PRAAx] lt r' (m + t) := Prf.hyp0
            refine .orE (lt_or_le c' (m + t)) ?_ ?_
            · let Δ5 := lt c' (m + t) :: Δ4
              have hc'mt : Δ5 ⊢[PRAAx] lt c' (m + t) := Prf.hyp0
              have hq2 := triangular_entry_at h1Δ.wk.wk.wk.wk.wk (.eqRefl (m + t)) (unit_lt m h1Δ.wk.wk.wk.wk.wk) hYΔ.wk.wk.wk.wk.wk (unit_lt t h1Δ.wk.wk.wk.wk.wk) hr'mt.wk hc'mt
              refine (hq1.andE₁.wk.wk.impE (.andI hr'mt.wk hc'mt)).eqTrans (.orE (lt_or_le r' m) ?_ ?_)
              · let Δ6 := lt r' m :: Δ5
                have hr'm : Δ6 ⊢[PRAAx] lt r' m := Prf.hyp0
                refine .orE (lt_or_le c' m) ?_ ?_
                · have hc'm : lt c' m :: Δ6 ⊢[PRAAx] lt c' m := Prf.hyp0
                  exact (hq2.andE₁.wk.wk.impE (.andI hr'm.wk hc'm)).eqTrans ((unit_at hpΔ.wk.wk.wk.wk.wk.wk.wk hr'm.wk hc'm).eqTrans (eqb_zero_of_ne_local hne'.wk.wk.wk.wk))
                · let Δ7 := le m c' :: Δ6
                  have hmc' : Δ7 ⊢[PRAAx] le m c' := Prf.hyp0
                  have hram : Δ7 ⊢[PRAAx] lt r (a + m) := lt_congr (eq_add_of_le har.wk.wk.wk.wk.wk).eqSymm (.eqRefl _) (LeanProofs.IPRA.Order.add_lt_add_left a hr'm.wk)
                  have hamc : Δ7 ⊢[PRAAx] le (a + m) c := le_congr (.eqRefl (a + m)) (eq_add_of_le hac.wk.wk.wk.wk).eqSymm (add_le_add_left a hmc')
                  have hcamt : Δ7 ⊢[PRAAx] lt c (a + m + t) := lt_congr (eq_add_of_le hac.wk.wk.wk.wk).eqSymm (add_assoc a m t).eqSymm (LeanProofs.IPRA.Order.add_lt_add_left a hc'mt.wk.wk)
                  exact .botE _ (hnot.wk.wk.wk.wk.wk.wk.impE (.andI har.wk.wk.wk.wk.wk (.andI hram (.andI hamc hcamt))))
              · let Δ6' := le m r' :: Δ5
                have hmr' : Δ6' ⊢[PRAAx] le m r' := Prf.hyp0
                refine .orE (lt_or_le c' m) ?_ ?_
                · have hc'm : lt c' m :: Δ6' ⊢[PRAAx] lt c' m := Prf.hyp0
                  exact hq2.andE₂.andE₁.wk.wk.impE (.andI hmr'.wk hc'm)
                · let Δ7' := le m c' :: Δ6'
                  have hmc' : Δ7' ⊢[PRAAx] le m c' := Prf.hyp0
                  have hr'' : Δ7' ⊢[PRAAx] lt (monus r' m) t := Order.lt_of_add_lt_add_left (lt_congr (eq_add_of_le hmr'.wk) (.eqRefl _) hr'mt.wk.wk.wk)
                  have hc'' : Δ7' ⊢[PRAAx] lt (monus c' m) t := Order.lt_of_add_lt_add_left (lt_congr (eq_add_of_le hmc') (.eqRefl _) hc'mt.wk.wk)
                  have hne'' : Δ7' ⊢[PRAAx] neg (monus c' m ≐ monus r' m) := .impI (hne'.wk.wk.wk.wk.wk.impE
                    ((eq_add_of_le hmc'.wk).eqTrans ((congrAdd (.eqRefl m) (Prf.hyp0 : (monus c' m ≐ monus r' m) :: Δ7' ⊢[PRAAx] monus c' m ≐ monus r' m)).eqTrans (eq_add_of_le hmr'.wk.wk).eqSymm)))
                  exact (hq2.andE₂.andE₂.andE₂.wk.wk.impE (.andI hmr'.wk hmc')).eqTrans ((unit_at hpΔ.wk.wk.wk.wk.wk.wk.wk hr'' hc'').eqTrans (eqb_zero_of_ne_local hne''))
            · have hcm' : le (m + t) c' :: Δ4 ⊢[PRAAx] le (m + t) c' := Prf.hyp0
              exact (hq1.andE₂.andE₂.andE₁.wk.wk.impE (.andI hr'mt.wk hcm')).eqTrans (entry_zero_mat_local h1Δ.wk.wk.wk.wk.wk)
          · let Δ4' := le (m + t) r' :: Δ3
            have hmtr' : Δ4' ⊢[PRAAx] le (m + t) r' := Prf.hyp0
            refine .orE (lt_or_le c' (m + t)) ?_ ?_
            · have hc'mt : lt c' (m + t) :: Δ4' ⊢[PRAAx] lt c' (m + t) := Prf.hyp0
              exact hq1.andE₂.andE₁.wk.wk.impE (.andI hmtr'.wk hc'mt)
            · let Δ5' := le (m + t) c' :: Δ4'
              have hmtc' : Δ5' ⊢[PRAAx] le (m + t) c' := Prf.hyp0
              have hr'' : Δ5' ⊢[PRAAx] lt (monus r' (m + t)) b := Order.lt_of_add_lt_add_left (lt_congr (eq_add_of_le hmtr'.wk) (.eqRefl _) hr'.wk.wk)
              have hc'' : Δ5' ⊢[PRAAx] lt (monus c' (m + t)) b := Order.lt_of_add_lt_add_left (lt_congr (eq_add_of_le hmtc') (.eqRefl _) hc'.wk.wk)
              have hne'' : Δ5' ⊢[PRAAx] neg (monus c' (m + t) ≐ monus r' (m + t)) := .impI (hne'.wk.wk.wk.impE
                ((eq_add_of_le hmtc'.wk).eqTrans ((congrAdd (.eqRefl (m + t)) (Prf.hyp0 : (monus c' (m + t) ≐ monus r' (m + t)) :: Δ5' ⊢[PRAAx] monus c' (m + t) ≐ monus r' (m + t))).eqTrans (eq_add_of_le hmtr'.wk.wk).eqSymm)))
              exact (hq1.andE₂.andE₂.andE₂.wk.wk.impE (.andI hmtr'.wk hmtc')).eqTrans ((unit_at hpΔ.wk.wk.wk.wk.wk hr'' hc'').eqTrans (eqb_zero_of_ne_local hne''))
    exact .andI h_eq (.andI h_mid h_zero)
  exact hspec_all hp hn hY hr hc

/-- 13. `midUnipotent` lies in any masked block-upper-triangular family whose mask allows every
pair in the shear rectangle `[a, a + m) × [a + m, a + m + t)`. -/
theorem midUnipotent_isMaskedBlockUpper (w M : PTm 2) {p k x zM N a m t b Y : PTm n}
    (hp : Γ ⊢[PRAAx] le two p) (hsumN : Γ ⊢[PRAAx] compSum w k x ≐ N)
    (hn : Γ ⊢[PRAAx] N ≐ a + (m + t + b)) (hY : Γ ⊢[PRAAx] lt Y (size p m t))
    (hallow : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      Fm.all (lt (var 0) (Syn.shift (Syn.shift N)) ⟶
        (le (Syn.shift (Syn.shift a)) (var 1) ⋏
          lt (var 1) (Syn.shift (Syn.shift a) + Syn.shift (Syn.shift m)) ⋏
          le (Syn.shift (Syn.shift a) + Syn.shift (Syn.shift m)) (var 0) ⋏
          lt (var 0) (Syn.shift (Syn.shift a) + Syn.shift (Syn.shift m) + Syn.shift (Syn.shift t))) ⟶
        (le (blockOf w (Syn.shift (Syn.shift k)) (Syn.shift (Syn.shift x)) (var 1))
            (blockOf w (Syn.shift (Syn.shift k)) (Syn.shift (Syn.shift x)) (var 0)) ⋏
          (lt (blockOf w (Syn.shift (Syn.shift k)) (Syn.shift (Syn.shift x)) (var 1))
              (blockOf w (Syn.shift (Syn.shift k)) (Syn.shift (Syn.shift x)) (var 0)) ⟶
            neg (inst2 M (pairT
              (blockOf w (Syn.shift (Syn.shift k)) (Syn.shift (Syn.shift x)) (var 1))
              (blockOf w (Syn.shift (Syn.shift k)) (Syn.shift (Syn.shift x)) (var 0)))
              (Syn.shift (Syn.shift zM)) ≐ zero)))))) :
    Γ ⊢[PRAAx] isMaskedBlockUpper w M p k x zM (midUnipotent p N a m t b Y) := by
  refine isMaskedBlockUpper_of_all ?_
  ipra_enter [hr, hc, hforb] with [hp, hsumN, hn, hY, hallow]
    using [subst_lt, subst_le, subst_entry, subst_midUnipotent, subst_blockOf, subst_inst2,
           subst_pairT, subst_up_shift_raw]
  let p2 := Syn.shift (Syn.shift p); let N2 := Syn.shift (Syn.shift N)
  let a2 := Syn.shift (Syn.shift a); let m2 := Syn.shift (Syn.shift m)
  let t2 := Syn.shift (Syn.shift t); let b2 := Syn.shift (Syn.shift b)
  let Y2 := Syn.shift (Syn.shift Y); let k2 := Syn.shift (Syn.shift k)
  let x2 := Syn.shift (Syn.shift x); let zM2 := Syn.shift (Syn.shift zM)
  let r : PTm (n + 2) := var 1; let c : PTm (n + 2) := var 0
  let forb := lt (blockOf w k2 x2 c) (blockOf w k2 x2 r) ⋎
    (lt (blockOf w k2 x2 r) (blockOf w k2 x2 c) ⋏
      inst2 M (pairT (blockOf w k2 x2 r) (blockOf w k2 x2 c)) zM2 ≐ zero)
  let Δ := forb :: lt c (Syn.shift (Syn.shift (compSum w k x))) ::
    lt r (Syn.shift (Syn.shift (compSum w k x))) :: List.map (Fm.shift ∘ Fm.shift) Γ
  have hrN : Δ ⊢[PRAAx] lt r N2 := lt_congr (.eqRefl r) hsumN hr
  have hcN : Δ ⊢[PRAAx] lt c N2 := lt_congr (.eqRefl c) hsumN hc
  have hne : Δ ⊢[PRAAx] neg (r ≐ c) := by
    refine .impI ?_
    let Δeq := (r ≐ c) :: Δ
    have hrc : Δeq ⊢[PRAAx] r ≐ c := Prf.hyp0
    have hb_eq : Δeq ⊢[PRAAx] blockOf w k2 x2 r ≐ blockOf w k2 x2 c := by
      ipra_rw [hrc] using [subst_blockOf]
    refine .orE hforb.wk ?_ ?_
    · have hlt1 : lt (blockOf w k2 x2 c) (blockOf w k2 x2 r) :: Δeq ⊢[PRAAx]
          lt (blockOf w k2 x2 c) (blockOf w k2 x2 r) := Prf.hyp0
      exact lt_irrefl _ Fm.bot (lt_congr (.eqRefl _) hb_eq.wk hlt1)
    · have hlt2 : (lt (blockOf w k2 x2 r) (blockOf w k2 x2 c) ⋏
          inst2 M (pairT (blockOf w k2 x2 r) (blockOf w k2 x2 c)) zM2 ≐ zero) :: Δeq ⊢[PRAAx]
          lt (blockOf w k2 x2 r) (blockOf w k2 x2 c) := Prf.hyp0.andE₁
      exact lt_irrefl _ Fm.bot (lt_congr hb_eq.wk (.eqRefl _) hlt2)
  have hnot_rect : Δ ⊢[PRAAx] neg (le a2 r ⋏ lt r (a2 + m2) ⋏ le (a2 + m2) c ⋏ lt c (a2 + m2 + t2)) := by
    refine .impI ?_
    let rect := le a2 r ⋏ lt r (a2 + m2) ⋏ le (a2 + m2) c ⋏ lt c (a2 + m2 + t2)
    have hq := all2_lt_at (Γ := rect :: Δ) hallow.wk hrN.wk hcN.wk
    simp only [Fm.subst_imp, Fm.subst_and, Fm.subst_eq, neg, Fm.subst_bot,
      subst_lt, subst_le, PTm.subst_add, PTm.subst_zero, subst_blockOf, subst_inst2, subst_pairT,
      subst_inst_up_inst_shift2, subst_inst_up_inst_var1, subst_inst_up_inst_var0] at hq
    have hok := hq.impE Prf.hyp0
    refine .orE hforb.wk ?_ ?_
    · have hlt1 : lt (blockOf w k2 x2 c) (blockOf w k2 x2 r) :: rect :: Δ ⊢[PRAAx]
          lt (blockOf w k2 x2 c) (blockOf w k2 x2 r) := Prf.hyp0
      exact lt_irrefl _ Fm.bot (lt_of_lt_of_le hlt1 hok.andE₁.wk)
    · have hlt2 : (lt (blockOf w k2 x2 r) (blockOf w k2 x2 c) ⋏
          inst2 M (pairT (blockOf w k2 x2 r) (blockOf w k2 x2 c)) zM2 ≐ zero) :: rect :: Δ ⊢[PRAAx]
          lt (blockOf w k2 x2 r) (blockOf w k2 x2 c) ⋏
            inst2 M (pairT (blockOf w k2 x2 r) (blockOf w k2 x2 c)) zM2 ≐ zero := Prf.hyp0
      exact (hok.andE₂.wk.impE hlt2.andE₁).impE hlt2.andE₂
  have hzero := (midUnipotent_entry_cases hp hn hY hrN hcN).andE₂.andE₂.impE (.andI hne hnot_rect)
  exact (entry_congr_size hsumN).eqTrans hzero

/-- 14. Right multiplication by `midUnipotent` leaves entry `(r, c)` of `B` unchanged whenever
column `c` lies outside `[a + m, a + m + t)` or row `r` of `B` vanishes on `[a, a + m)`. -/
theorem mul_midUnipotent_entry_unchanged {p N a m t b B Y r c : PTm n}
    (hp : Γ ⊢[PRAAx] le two p) (hn : Γ ⊢[PRAAx] N ≐ a + (m + t + b))
    (_hB : Γ ⊢[PRAAx] lt B (size p N N)) (hY : Γ ⊢[PRAAx] lt Y (size p m t))
    (hr : Γ ⊢[PRAAx] lt r N) (hc : Γ ⊢[PRAAx] lt c N)
    (hcond : Γ ⊢[PRAAx]
      (lt c (a + m) ⋎ le (a + m + t) c) ⋎
      Fm.all (lt (var 0) (Syn.shift m) ⟶
        entry (Syn.shift p) (Syn.shift N) (Syn.shift B) (Syn.shift r) (Syn.shift a + var 0) ≐ zero)) :
    Γ ⊢[PRAAx] entry p N (mul p N N N B (midUnipotent p N a m t b Y)) r c ≐ entry p N B r c := by
  have h1 := le_trans Common.one_le_two hp
  let U := midUnipotent p N a m t b Y
  have hmul := mul_at N B U h1 hr hc
  have hdot : Γ ⊢[PRAAx] dot p N N B U r c ≐ entry p N B r c := by
    unfold dot
    let zargs := pairT (pairT r c) (LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.args p N N B U)
    have hsing : Γ ⊢[PRAAx] ap2 (sumF factor) N zargs ≐ inst2 factor c zargs := by
      refine sum_eq_single_of_others_zero factor hc ?_
      dsimp only [zargs, U, LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.args]
      ipra_enter [hl, hne] with [hp, hn, hY, hr, hc, hcond]
        using [subst_lt, subst_entry, subst_midUnipotent, subst_up_shift_raw, subst_pairT]
      let Δ := neg (var 0 ≐ Syn.shift c) :: lt (var 0) (Syn.shift N) :: List.map Fm.shift Γ
      have hfac := factor_at (Γ := Δ) (Syn.shift p) (Syn.shift N) (Syn.shift N)
        (Syn.shift B) (midUnipotent (Syn.shift p) (Syn.shift N) (Syn.shift a) (Syn.shift m) (Syn.shift t) (Syn.shift b) (Syn.shift Y))
        (Syn.shift r) (Syn.shift c) (var 0)
      have hUcases := midUnipotent_entry_cases hp hn hY hl hc
      let rect := le (Syn.shift a) (var 0) ⋏ lt (var 0) (Syn.shift a + Syn.shift m) ⋏
        le (Syn.shift a + Syn.shift m) (Syn.shift c) ⋏ lt (Syn.shift c) (Syn.shift a + Syn.shift m + Syn.shift t)
      have hprod0 : Δ ⊢[PRAAx]
          entry (Syn.shift p) (Syn.shift N) (Syn.shift B) (Syn.shift r) (var 0) *
            entry (Syn.shift p) (Syn.shift N)
              (midUnipotent (Syn.shift p) (Syn.shift N) (Syn.shift a) (Syn.shift m) (Syn.shift t) (Syn.shift b) (Syn.shift Y))
              (var 0) (Syn.shift c) ≐ zero := by
        refine .orE hcond ?_ ?_
        · let Δ1 := (lt (Syn.shift c) (Syn.shift a + Syn.shift m) ⋎ le (Syn.shift a + Syn.shift m + Syn.shift t) (Syn.shift c)) :: Δ
          have hnot : Δ1 ⊢[PRAAx] neg rect := by
            refine .impI ?_
            have hr0 : rect :: Δ1 ⊢[PRAAx] rect := Prf.hyp0
            refine .orE (Prf.hyp1 : rect :: Δ1 ⊢[PRAAx] _) ?_ ?_
            · exact lt_irrefl _ _ (lt_of_lt_of_le (Prf.hyp0 : _ ⊢[PRAAx] _) hr0.wk.andE₂.andE₂.andE₁)
            · exact lt_irrefl _ _ (lt_of_lt_of_le hr0.wk.andE₂.andE₂.andE₂ (Prf.hyp0 : _ ⊢[PRAAx] _))
          have hu0 := hUcases.andE₂.andE₂.wk.impE (.andI hne.wk hnot)
          exact (congrMul (.eqRefl _) hu0).eqTrans (mul_zero _)
        · let rowB := Fm.all (lt (var 0) (Syn.shift (Syn.shift m)) ⟶
            entry (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift N)) (Syn.shift (Syn.shift B))
              (Syn.shift (Syn.shift r)) (Syn.shift (Syn.shift a) + var 0) ≐ zero)
          have hrowB : rowB :: Δ ⊢[PRAAx] rowB := Prf.hyp0
          refine .orE (lt_or_le (var 0) (Syn.shift a)) ?_ ?_
          · have hnot : lt (var 0) (Syn.shift a) :: rowB :: Δ ⊢[PRAAx] neg rect :=
              .impI (lt_irrefl _ _ (lt_of_lt_of_le Prf.hyp1 Prf.hyp0.andE₁))
            have hu0 := hUcases.andE₂.andE₂.wk.wk.impE (.andI hne.wk.wk hnot)
            exact (congrMul (.eqRefl _) hu0).eqTrans (mul_zero _)
          · have hal : le (Syn.shift a) (var 0) :: rowB :: Δ ⊢[PRAAx] le (Syn.shift a) (var 0) := Prf.hyp0
            refine .orE (lt_or_le (var 0) (Syn.shift a + Syn.shift m)) ?_ ?_
            · have hlt_am : lt (var 0) (Syn.shift a + Syn.shift m) :: le (Syn.shift a) (var 0) :: rowB :: Δ ⊢[PRAAx]
                  lt (var 0) (Syn.shift a + Syn.shift m) := Prf.hyp0
              let Δ_am := lt (var 0) (Syn.shift a + Syn.shift m) :: le (Syn.shift a) (var 0) :: rowB :: Δ
              have hj : Δ_am ⊢[PRAAx] lt (monus (var 0) (Syn.shift a)) (Syn.shift m) :=
                Order.lt_of_add_lt_add_left (lt_congr (eq_add_of_le hal.wk) (.eqRefl _) hlt_am)
              have hq := Prf.allE (monus (var 0) (Syn.shift a)) (hrowB.wk.wk : Δ_am ⊢[PRAAx] _)
              simp only [Fm.subst_imp, Fm.subst_eq, subst_lt, subst_entry, PTm.subst_add,
                Syn.shift, subst_inst_shift_raw, PTm.subst_zero, Syn.subst_var] at hq
              have hb0 : Δ_am ⊢[PRAAx] entry (Syn.shift p) (Syn.shift N) (Syn.shift B) (Syn.shift r) (var 0) ≐ zero :=
                (entry_congr_col (eq_add_of_le hal.wk)).eqTrans (hq.impE hj)
              exact (congrMul hb0 (.eqRefl _)).eqTrans (zero_mul _)
            · have hnot : le (Syn.shift a + Syn.shift m) (var 0) :: le (Syn.shift a) (var 0) :: rowB :: Δ ⊢[PRAAx] neg rect :=
                .impI (lt_irrefl _ _ (lt_of_lt_of_le Prf.hyp0.andE₂.andE₁ Prf.hyp1))
              have hu0 := hUcases.andE₂.andE₂.wk.wk.wk.impE (.andI hne.wk.wk.wk hnot)
              exact (congrMul (.eqRefl _) hu0).eqTrans (mul_zero _)
      exact hfac.eqTrans hprod0
    have hdiag : Γ ⊢[PRAAx] inst2 factor c zargs ≐ entry p N B r c := by
      have hfac := factor_at (Γ := Γ) p N N B U r c c
      have hu1 := (midUnipotent_entry_cases hp hn hY hc hc).andE₁.impE (.eqRefl c)
      exact hfac.eqTrans ((congrMul (.eqRefl _) hu1).eqTrans (Common.mul_one_right _))
    exact hsing.eqTrans hdiag
  exact hmul.eqTrans ((congrAp2 remF hdot (.eqRefl p)).eqTrans
    (rem_of_lt (Common.pos_of_one_le h1) (entry_lt N B r c h1)))

/-- 15. Right multiplication by `midUnipotent` shears the middle `m × t` block inside
`diagBlock p N a (m + t) b B` by `X ↦ D Y + X` while preserving `D` and `T`. -/
theorem mul_midUnipotent_diagBlock_mid {p N a m t b B Y : PTm n}
    (hp : Γ ⊢[PRAAx] le two p) (hn : Γ ⊢[PRAAx] N ≐ a + (m + t + b))
    (hB : Γ ⊢[PRAAx] lt B (size p N N)) (hY : Γ ⊢[PRAAx] lt Y (size p m t))
    (hB_low_a : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (m + t)) ⟶
      Fm.all (lt (var 0) (Syn.shift (Syn.shift a)) ⟶
        entry (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift N)) (Syn.shift (Syn.shift B))
          (Syn.shift (Syn.shift a) + var 1) (var 0) ≐ zero)))
    (hB_low_am : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift t) ⟶
      Fm.all (lt (var 0) (Syn.shift (Syn.shift m)) ⟶
        entry (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift N)) (Syn.shift (Syn.shift B))
          (Syn.shift (Syn.shift a) + Syn.shift (Syn.shift m) + var 1)
          (Syn.shift (Syn.shift a) + var 0) ≐ zero))) :
    let D := diagBlock p N a m (t + b) B
    let X := topRightBlock p (m + t) m t (diagBlock p N a (m + t) b B)
    let T := diagBlock p N (a + m) t b B
    Γ ⊢[PRAAx] diagBlock p N a (m + t) b (mul p N N N B (midUnipotent p N a m t b Y)) ≐
      triangular p (m + t) m t D (add p m t (mul p m m t D Y) X) T := by
  intro D X T
  have h1 := le_trans Common.one_le_two hp
  let U := midUnipotent p N a m t b Y
  have hU_lt : Γ ⊢[PRAAx] lt U (size p N N) := by
    unfold U midUnipotent
    exact horizontal_lt hn
      (vertical_lt a (unit p a) zero h1 hn)
      (vertical_lt (m + t + b) zero _ h1 hn)
  have hU_low : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift b) ⟶
      Fm.all (lt (var 0) (Syn.shift (Syn.shift (m + t))) ⟶
        entry (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift N)) (Syn.shift (Syn.shift U))
          (Syn.shift (Syn.shift a) + Syn.shift (Syn.shift (m + t)) + var 1)
          (Syn.shift (Syn.shift a) + var 0) ≐ zero)) := by
    dsimp only [U]
    ipra_enter [hi, hj] with [hp, hn, hY] using [subst_lt, subst_entry, subst_midUnipotent, subst_add]
    let p2 := Syn.shift (Syn.shift p); let N2 := Syn.shift (Syn.shift N)
    let a2 := Syn.shift (Syn.shift a); let m2 := Syn.shift (Syn.shift m)
    let t2 := Syn.shift (Syn.shift t); let b2 := Syn.shift (Syn.shift b)
    let Y2 := Syn.shift (Syn.shift Y); let i : PTm (n + 2) := var 1; let j : PTm (n + 2) := var 0
    let Δ := lt j (m2 + t2) :: lt i b2 :: List.map (Fm.shift ∘ Fm.shift) Γ
    have hrN : Δ ⊢[PRAAx] lt (a2 + (m2 + t2) + i) N2 :=
      lt_congr (.eqRefl _) hn.eqSymm (by
        have h1' := LeanProofs.IPRA.Order.add_lt_add_left (m2 + t2) hi
        have h2' := LeanProofs.IPRA.Order.add_lt_add_left a2 h1'
        exact lt_congr (add_assoc a2 (m2 + t2) i).eqSymm (.eqRefl _) h2')
    have hcN : Δ ⊢[PRAAx] lt (a2 + j) N2 :=
      lt_congr (.eqRefl _) hn.eqSymm (LeanProofs.IPRA.Order.add_lt_add_left a2 (lt_of_lt_of_le hj (le_add_right _ _)))
    have hne : Δ ⊢[PRAAx] neg (a2 + (m2 + t2) + i ≐ a2 + j) := by
      refine .impI ?_
      have hbad : (a2 + (m2 + t2) + i ≐ a2 + j) :: Δ ⊢[PRAAx] lt (a2 + j) (a2 + j) :=
        lt_congr (.eqRefl _) Prf.hyp0 (by
          have h1' : (a2 + (m2 + t2) + i ≐ a2 + j) :: Δ ⊢[PRAAx] lt j (m2 + t2 + i) :=
            lt_of_lt_of_le hj.wk (le_add_right _ _)
          exact lt_congr (.eqRefl _) (add_assoc a2 (m2 + t2) i).eqSymm (LeanProofs.IPRA.Order.add_lt_add_left a2 h1'))
      exact lt_irrefl _ _ hbad
    let rect := le a2 (a2 + (m2 + t2) + i) ⋏
      lt (a2 + (m2 + t2) + i) (a2 + m2) ⋏
      le (a2 + m2) (a2 + j) ⋏ lt (a2 + j) (a2 + m2 + t2)
    have hnot : Δ ⊢[PRAAx] neg rect := by
      refine .impI ?_
      have hlt1 : rect :: Δ ⊢[PRAAx] lt (a2 + (m2 + t2) + i) (a2 + m2) := Prf.hyp0.andE₂.andE₁
      have hge1 : rect :: Δ ⊢[PRAAx] le (a2 + m2) (a2 + (m2 + t2) + i) :=
        le_trans (add_le_add_left a2 (le_add_right m2 t2)) (le_add_right (a2 + (m2 + t2)) i)
      exact lt_irrefl _ _ (lt_of_lt_of_le hlt1 hge1)
    exact (midUnipotent_entry_cases hp hn hY hrN hcN).andE₂.andE₂.impE (.andI hne hnot)
  have hmul_d := diagBlock_mul_of_blockUpper h1 hn hB hU_lt hB_low_a hU_low
  have hB_tri := diagBlock_split_is_triangular h1 hn (.eqRefl (m + t)) hB hB_low_am
  have hU_tri : Γ ⊢[PRAAx] diagBlock p N a (m + t) b U ≐
      triangular p (m + t) m t (unit p m) Y (unit p t) := by
    refine LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.ext h1
      (diagBlock_lt p N a (m + t) b U h1)
      (horizontal_lt (.eqRefl _) (vertical_lt m (unit p m) zero h1 (.eqRefl _)) (vertical_lt t Y (unit p t) h1 (.eqRefl _))) ?_
    unfold agree sameColumn
    dsimp only [U] at hU_lt ⊢
    ipra_enter [hc, hr] with [hp, h1, hn, hY, hU_lt]
      using [subst_lt, subst_entry, subst_diagBlock, subst_triangular, subst_midUnipotent, subst_size, PTm.subst_add, subst_unit]
    let p2 := Syn.shift (Syn.shift p); let N2 := Syn.shift (Syn.shift N)
    let a2 := Syn.shift (Syn.shift a); let m2 := Syn.shift (Syn.shift m)
    let t2 := Syn.shift (Syn.shift t); let b2 := Syn.shift (Syn.shift b)
    let Y2 := Syn.shift (Syn.shift Y); let c : PTm (n + 2) := var 1; let r : PTm (n + 2) := var 0
    let Δ2 := lt r (m2 + t2) :: lt c (m2 + t2) :: List.map (Fm.shift ∘ Fm.shift) Γ
    have hrN : Δ2 ⊢[PRAAx] lt (a2 + r) N2 :=
      lt_congr (.eqRefl _) hn.eqSymm (LeanProofs.IPRA.Order.add_lt_add_left a2 (lt_of_lt_of_le hr (le_add_right _ _)))
    have hcN : Δ2 ⊢[PRAAx] lt (a2 + c) N2 :=
      lt_congr (.eqRefl _) hn.eqSymm (LeanProofs.IPRA.Order.add_lt_add_left a2 (lt_of_lt_of_le hc (le_add_right _ _)))
    have hda := diagBlock_at (Γ := Δ2) h1 hn hU_lt hr hc
    have huc := midUnipotent_entry_cases (Γ := Δ2) hp hn hY hrN hcN
    have htc := triangular_entry_at (Γ := Δ2) h1 (.eqRefl (m2 + t2)) (unit_lt m2 h1) hY (unit_lt t2 h1) hr hc
    have hU_entry : Δ2 ⊢[PRAAx]
        entry p2 N2 (midUnipotent p2 N2 a2 m2 t2 b2 Y2) (a2 + r) (a2 + c) ≐
        entry p2 (m2 + t2) (triangular p2 (m2 + t2) m2 t2 (unit p2 m2) Y2 (unit p2 t2)) r c := by
      refine .orE (lt_or_le r m2) ?_ ?_
      · have hrm : lt r m2 :: Δ2 ⊢[PRAAx] lt r m2 := Prf.hyp0
        refine .orE (lt_or_le c m2) ?_ ?_
        · have hcm : lt c m2 :: lt r m2 :: Δ2 ⊢[PRAAx] lt c m2 := Prf.hyp0
          have hrhs := (htc.andE₁.wk.wk.impE (.andI hrm.wk hcm)).eqTrans (unit_at hp.wk.wk hrm.wk hcm)
          refine .orE (eq_or_ne c r) ?_ ?_
          · have heq : (c ≐ r) :: lt c m2 :: lt r m2 :: Δ2 ⊢[PRAAx] c ≐ r := Prf.hyp0
            exact (huc.andE₁.wk.wk.wk.impE (congrAdd (.eqRefl a2) heq.eqSymm)).eqTrans
              ((eqb_of_eq heq).eqSymm.eqTrans hrhs.wk.eqSymm)
          · have hne : neg (c ≐ r) :: lt c m2 :: lt r m2 :: Δ2 ⊢[PRAAx] neg (c ≐ r) := Prf.hyp0
            have hne_a : neg (c ≐ r) :: lt c m2 :: lt r m2 :: Δ2 ⊢[PRAAx] neg (a2 + r ≐ a2 + c) :=
              .impI (hne.wk.impE (add_left_cancel Prf.hyp0).eqSymm)
            have hnot_r : neg (c ≐ r) :: lt c m2 :: lt r m2 :: Δ2 ⊢[PRAAx]
                neg (le a2 (a2 + r) ⋏ lt (a2 + r) (a2 + m2) ⋏
                  le (a2 + m2) (a2 + c) ⋏ lt (a2 + c) (a2 + m2 + t2)) :=
              .impI (lt_irrefl _ _ (lt_of_lt_of_le (LeanProofs.IPRA.Order.add_lt_add_left a2 hcm.wk.wk) Prf.hyp0.andE₂.andE₂.andE₁))
            exact (huc.andE₂.andE₂.wk.wk.wk.impE (.andI hne_a hnot_r)).eqTrans
              ((eqb_zero_of_ne_local hne).eqSymm.eqTrans hrhs.wk.eqSymm)
        · have hmc : le m2 c :: lt r m2 :: Δ2 ⊢[PRAAx] le m2 c := Prf.hyp0
          have hrect : le m2 c :: lt r m2 :: Δ2 ⊢[PRAAx] le a2 (a2 + r) ⋏ lt (a2 + r) (a2 + m2) ⋏
              le (a2 + m2) (a2 + c) ⋏ lt (a2 + c) (a2 + m2 + t2) :=
            .andI (le_add_right a2 r)
              (.andI (LeanProofs.IPRA.Order.add_lt_add_left a2 hrm.wk)
                (.andI (add_le_add_left a2 hmc)
                  (lt_congr (.eqRefl _) (add_assoc a2 m2 t2).eqSymm (LeanProofs.IPRA.Order.add_lt_add_left a2 hc.wk.wk))))
          have hrm_eq : le m2 c :: lt r m2 :: Δ2 ⊢[PRAAx] monus (a2 + r) a2 ≐ r :=
            add_monus' r a2
          have hcm_eq : le m2 c :: lt r m2 :: Δ2 ⊢[PRAAx] monus (a2 + c) (a2 + m2) ≐ monus c m2 :=
            add_left_cancel ((eq_add_of_le (add_le_add_left a2 hmc)).eqSymm.eqTrans
              ((congrAdd (.eqRefl a2) (eq_add_of_le hmc)).eqTrans (add_assoc a2 m2 (monus c m2)).eqSymm))
          exact (huc.andE₂.andE₁.wk.wk.impE hrect).eqTrans
            ((entry_congr_row hrm_eq).eqTrans ((entry_congr_col hcm_eq).eqTrans
              (htc.andE₂.andE₂.andE₁.wk.wk.impE (.andI hrm.wk hmc)).eqSymm))
      · have hmr : le m2 r :: Δ2 ⊢[PRAAx] le m2 r := Prf.hyp0
        refine .orE (lt_or_le c m2) ?_ ?_
        · have hcm : lt c m2 :: le m2 r :: Δ2 ⊢[PRAAx] lt c m2 := Prf.hyp0
          have hne_a : lt c m2 :: le m2 r :: Δ2 ⊢[PRAAx] neg (a2 + r ≐ a2 + c) :=
            .impI (lt_irrefl _ _ (lt_congr (.eqRefl _) Prf.hyp0 (LeanProofs.IPRA.Order.add_lt_add_left a2 (lt_of_lt_of_le hcm.wk hmr.wk.wk))))
          have hnot_r : lt c m2 :: le m2 r :: Δ2 ⊢[PRAAx]
              neg (le a2 (a2 + r) ⋏ lt (a2 + r) (a2 + m2) ⋏
                le (a2 + m2) (a2 + c) ⋏ lt (a2 + c) (a2 + m2 + t2)) :=
            .impI (lt_irrefl _ _ (lt_of_lt_of_le Prf.hyp0.andE₂.andE₁ (add_le_add_left a2 hmr.wk.wk)))
          exact (huc.andE₂.andE₂.wk.wk.impE (.andI hne_a hnot_r)).eqTrans
            (htc.andE₂.andE₁.wk.wk.impE (.andI hmr.wk hcm)).eqSymm
        · have hmc : le m2 c :: le m2 r :: Δ2 ⊢[PRAAx] le m2 c := Prf.hyp0
          have hrhs := (htc.andE₂.andE₂.andE₂.wk.wk.impE (.andI hmr.wk hmc)).eqTrans
            (unit_at hp.wk.wk (Order.lt_of_add_lt_add_left (lt_congr (eq_add_of_le hmr.wk) (.eqRefl _) hr.wk.wk))
              (Order.lt_of_add_lt_add_left (lt_congr (eq_add_of_le hmc) (.eqRefl _) hc.wk.wk)))
          refine .orE (eq_or_ne (monus c m2) (monus r m2)) ?_ ?_
          · have hrc := (eq_add_of_le hmr.wk.wk).eqTrans ((congrAdd (.eqRefl m2) Prf.hyp0.eqSymm).eqTrans (eq_add_of_le hmc.wk).eqSymm)
            exact (huc.andE₁.wk.wk.wk.impE (congrAdd (.eqRefl a2) hrc)).eqTrans
              ((eqb_of_eq Prf.hyp0).eqSymm.eqTrans hrhs.wk.eqSymm)
          · have hne : neg (monus c m2 ≐ monus r m2) :: le m2 c :: le m2 r :: Δ2 ⊢[PRAAx]
                neg (monus c m2 ≐ monus r m2) := Prf.hyp0
            have hne_a : neg (monus c m2 ≐ monus r m2) :: le m2 c :: le m2 r :: Δ2 ⊢[PRAAx]
                neg (a2 + r ≐ a2 + c) :=
              .impI (hne.wk.impE (congr_monus (add_left_cancel Prf.hyp0).eqSymm (.eqRefl m2)))
            have hnot_r : neg (monus c m2 ≐ monus r m2) :: le m2 c :: le m2 r :: Δ2 ⊢[PRAAx]
                neg (le a2 (a2 + r) ⋏ lt (a2 + r) (a2 + m2) ⋏
                  le (a2 + m2) (a2 + c) ⋏ lt (a2 + c) (a2 + m2 + t2)) :=
              .impI (lt_irrefl _ _ (lt_of_lt_of_le Prf.hyp0.andE₂.andE₁ (add_le_add_left a2 hmr.wk.wk.wk)))
            exact (huc.andE₂.andE₂.wk.wk.wk.impE (.andI hne_a hnot_r)).eqTrans
              ((eqb_zero_of_ne_local hne).eqSymm.eqTrans hrhs.wk.eqSymm)
    exact hda.eqTrans hU_entry
  exact hmul_d.eqTrans ((mul_eq p (m + t) (m + t) (m + t) hB_tri hU_tri).eqTrans
    (unipotent_right_mul hp (.eqRefl (m + t)) (diagBlock_lt p N a m (t + b) B h1)
      (upperPart_lt m t t _ h1) (diagBlock_lt p N (a + m) t b B h1)))

/-- 16. Strict-block primary cancellation over an embedded `midUnipotent` right coset of a
conjugated element `A ∈ M_N(𝔽_p)`. -/
theorem midUnipotent_coset_primary_cancel (g : ZB) (K : ZT n)
    {p N P L d H a m t b A y : PTm n}
    (h : Γ ⊢[PRAAx] valid p d H) (hbc : Γ ⊢[PRAAx] basisChange p N P L)
    (hn : Γ ⊢[PRAAx] N ≐ a + (m + t + b))
    (hm : Γ ⊢[PRAAx] le one m) (ht : Γ ⊢[PRAAx] le one t)
    (hA : Γ ⊢[PRAAx] lt A (size p N N))
    (hB_low_a : let B := conjugate p N L P A
      Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (m + t)) ⟶
        Fm.all (lt (var 0) (Syn.shift (Syn.shift a)) ⟶
          entry (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift N)) (Syn.shift (Syn.shift B))
            (Syn.shift (Syn.shift a) + var 1) (var 0) ≐ zero)))
    (hB_low_am : let B := conjugate p N L P A
      Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift t) ⟶
        Fm.all (lt (var 0) (Syn.shift (Syn.shift m)) ⟶
          entry (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift N)) (Syn.shift (Syn.shift B))
            (Syn.shift (Syn.shift a) + Syn.shift (Syn.shift m) + var 1)
            (Syn.shift (Syn.shift a) + var 0) ≐ zero)))
    (hD : Γ ⊢[PRAAx] isGL p m (diagBlock p N a m (t + b) (conjugate p N L P A)))
    (hg : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (size p m t)) ⟶
      ZT.eq (g.val (var 0) (Syn.shift y))
        (K.subst (fun i => var i.succ) *
          primaryValue (Syn.shift p) (Syn.shift (m + t)) (Syn.shift d) (Syn.shift H)
            (diagBlock (Syn.shift p) (Syn.shift N) (Syn.shift a) (Syn.shift (m + t)) (Syn.shift b)
              (conjugate (Syn.shift p) (Syn.shift N) (Syn.shift L) (Syn.shift P)
                (mul (Syn.shift p) (Syn.shift N) (Syn.shift N) (Syn.shift N) (Syn.shift A)
                  (conjugate (Syn.shift p) (Syn.shift N) (Syn.shift P) (Syn.shift L)
                    (midUnipotent (Syn.shift p) (Syn.shift N) (Syn.shift a)
                      (Syn.shift m) (Syn.shift t) (Syn.shift b) (var 0))))))))) :
    Γ ⊢[PRAAx] ZT.eq (g.sum (size p m t) y) (ZT.ofNat zero) := by
  have hp := base h
  have h1 := le_trans Common.one_le_two hp
  let B := conjugate p N L P A
  let D := diagBlock p N a m (t + b) B
  let X := topRightBlock p (m + t) m t (diagBlock p N a (m + t) b B)
  let T := diagBlock p N (a + m) t b B
  let zt := triPrimaryData p (m + t) d H m t D T
  let za := affineData p m t D X
  have hD_lt : Γ ⊢[PRAAx] lt D (size p m m) := hD.andE₁
  have hX_lt : Γ ⊢[PRAAx] lt X (size p m t) := upperPart_lt m t t _ h1
  have hT_lt : Γ ⊢[PRAAx] lt T (size p t t) := diagBlock_lt p N (a + m) t b B h1
  have hB_lt : Γ ⊢[PRAAx] lt B (size p N N) := conjugate_lt N L P A h1
  have hperm := unipotent_left_coset_permutes hp hD hX_lt
  have hreidx : Γ ⊢[PRAAx] ZT.eq (g.sum (size p m t) y)
      (ZT.ofNat zero) := by
    have hsum_eq : ZT.toZ Γ (g.sum (size p m t) y) =
        ZT.toZ Γ K * ZT.toZ Γ (triPrimaryZB.sum (size p m t) zt) := by
      have hg_mid : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (size p m t)) ⟶
          ZT.eq (g.val (var 0) (Syn.shift y))
            (K.subst (fun i => var i.succ) *
              triPrimaryZB.val (inst2 leftAffineBody (var 0) (Syn.shift za)) (Syn.shift zt))) := by
        have hB_low_a_B : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (m + t)) ⟶
            Fm.all (lt (var 0) (Syn.shift (Syn.shift a)) ⟶
              entry (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift N)) (Syn.shift (Syn.shift B))
                (Syn.shift (Syn.shift a) + var 1) (var 0) ≐ zero)) := hB_low_a
        have hB_low_am_B : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift t) ⟶
            Fm.all (lt (var 0) (Syn.shift (Syn.shift m)) ⟶
              entry (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift N)) (Syn.shift (Syn.shift B))
                (Syn.shift (Syn.shift a) + Syn.shift (Syn.shift m) + var 1)
                (Syn.shift (Syn.shift a) + var 0) ≐ zero)) := hB_low_am
        ipra_enter [hY] with [hp, h1, hbc, hn, hA, hB_lt, hB_low_a_B, hB_low_am_B, hg]
          using [subst_size, ZT.subst_eq, ZB.subst_val, ZT.subst_mul, subst_primaryValue,
                 subst_diagBlock, subst_mul, subst_midUnipotent, subst_inst2,
                 subst_up_shift_raw, PTm.subst_add]
        let p' := Syn.shift p; let N' := Syn.shift N; let P' := Syn.shift P; let L' := Syn.shift L
        let d' := Syn.shift d; let H' := Syn.shift H; let a' := Syn.shift a
        let m' := Syn.shift m; let t' := Syn.shift t; let b' := Syn.shift b
        let A' := Syn.shift A; let Y : PTm (n + 1) := var 0
        let U' := midUnipotent p' N' a' m' t' b' Y
        let Δ1 := lt Y (size p' m' t') :: Γ.map Fm.shift
        have hB_sh : Syn.shift B = conjugate p' N' L' P' A' := by
          dsimp only [B, p', N', L', P', A', Syn.shift]
          simp only [subst_conjugate]
        have hD_sh : Syn.shift D = diagBlock p' N' a' m' (t' + b') (Syn.shift B) := by
          dsimp only [D, p', N', a', m', t', b', Syn.shift]
          simp only [subst_diagBlock, PTm.subst_add]
        have hX_sh : Syn.shift X = topRightBlock p' (m' + t') m' t'
            (diagBlock p' N' a' (m' + t') b' (Syn.shift B)) := by
          dsimp only [X, topRightBlock, p', N', a', m', t', b', Syn.shift]
          simp only [subst_upperPart, subst_quo_local, subst_size, subst_diagBlock, PTm.subst_add]
        have hT_sh : Syn.shift T = diagBlock p' N' (a' + m') t' b' (Syn.shift B) := by
          dsimp only [T, p', N', a', m', t', b', Syn.shift]
          simp only [subst_diagBlock, PTm.subst_add]
        have hza_sh : Syn.shift za = affineData p' m' t' (Syn.shift D) (Syn.shift X) := by
          dsimp only [za, p', m', t', Syn.shift]
          simp only [subst_affineData]
        have hzt_sh : Syn.shift zt = triPrimaryData p' (m' + t') d' H' m' t' (Syn.shift D) (Syn.shift T) := by
          dsimp only [zt, p', d', H', m', t', Syn.shift]
          simp only [subst_triPrimaryData, PTm.subst_add]
        have hU'_lt : Δ1 ⊢[PRAAx] lt U' (size p' N' N') := by
          unfold U' midUnipotent
          exact horizontal_lt hn (vertical_lt a' (unit p' a') zero h1 hn)
            (vertical_lt (m' + t' + b') zero _ h1 hn)
        have hcU := conjugate_inverse hp hbc.andE₂.andE₂ hU'_lt
        have hc_mul := (conjugate_mul_compat hp hbc hA (conjugate_lt N' P' L' U' h1)).eqTrans
          (mul_eq p' N' N' N' (.eqRefl _) hcU)
        have hc_mul' : Δ1 ⊢[PRAAx]
            conjugate p' N' L' P' (mul p' N' N' N' A' (conjugate p' N' P' L' U')) ≐
            mul p' N' N' N' (Syn.shift B) U' := by
          rw [hB_sh]; exact hc_mul
        have hB_low_a' : Δ1 ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (m' + t')) ⟶
            Fm.all (lt (var 0) (Syn.shift (Syn.shift a')) ⟶
              entry (Syn.shift (Syn.shift p')) (Syn.shift (Syn.shift N'))
                (Syn.shift (Syn.shift (Syn.shift B)))
                (Syn.shift (Syn.shift a') + var 1) (var 0) ≐ zero)) := by
          dsimp only [p', N', a', m', t', Syn.shift]
          rw [PTm.subst_add]
          exact hB_low_a_B
        have hshear := mul_midUnipotent_diagBlock_mid (B := Syn.shift B)
          hp hn hB_lt hY hB_low_a' hB_low_am_B
        dsimp only [p', N', a', m', t', b', Syn.shift] at hD_sh hX_sh hT_sh
        dsimp only [p', N', a', m', t', b', Syn.shift] at hshear
        rw [← hD_sh, ← hX_sh, ← hT_sh] at hshear
        have haff : Δ1 ⊢[PRAAx] inst2 leftAffineBody Y (affineData p' m' t' (Syn.shift D) (Syn.shift X)) ≐
            add p' m' t' (mul p' m' m' t' (Syn.shift D) Y) (Syn.shift X) := by
          ipra_eval [leftAffineBody, affineData, subst_add, subst_mul]
        rw [← hza_sh] at haff
        have hq := Prf.allE Y hg
        simp only [Fm.subst_imp, subst_lt, subst_size, ZT.subst_eq, ZB.subst_val, ZT.subst_mul,
          subst_primaryValue, subst_diagBlock, subst_conjugate, subst_mul, subst_midUnipotent,
          PTm.subst_add, Syn.subst_var, Syn.inst_zero,
          subst_inst_shift_raw, zt_subst_inst_up_shift] at hq
        have hgv := hq.impE hY
        have hmat : Δ1 ⊢[PRAAx] diagBlock p' N' a' (m' + t') b'
            (conjugate p' N' L' P' (mul p' N' N' N' A' (conjugate p' N' P' L' U'))) ≐
            triangular p' (m' + t') m' t' (Syn.shift D)
              (inst2 leftAffineBody Y (Syn.shift za)) (Syn.shift T) :=
          (diagBlock_congr_mat hc_mul').eqTrans (hshear.eqTrans (triangular_congr_mid haff.eqSymm))
        have htv := triPrimaryZB_val (Γ := Δ1) p' (m' + t') d' H' m' t' (Syn.shift D) (Syn.shift T)
          (inst2 leftAffineBody Y (Syn.shift za))
        rw [← hzt_sh] at htv
        apply ZT.derive
        change ZT.toZ Δ1 (g.val Y (Syn.shift y)) =
          ZT.toZ Δ1 (ZT.subst (fun i => var i.succ) K *
            triPrimaryZB.val (inst2 leftAffineBody Y (Syn.shift za)) (Syn.shift zt))
        rw [ZT.toZ_mul, ZT.toZ_eq htv, ← ZT.toZ_eq (primaryValue_congr_mat hmat), ← ZT.toZ_mul]
        exact ZT.toZ_eq hgv
      let compZB : ZB :=
        ⟨inst2 triPrimaryZB.pos (inst2 leftAffineBody (var 0) (fstT (var 1))) (sndT (var 1)),
         inst2 triPrimaryZB.neg (inst2 leftAffineBody (var 0) (fstT (var 1))) (sndT (var 1))⟩
      have hcomp_val : ∀ {Δ : List (Fm PTm (n + 1))} (Y z1 z2 : PTm (n + 1)),
          Δ ⊢[PRAAx] ZT.eq (compZB.val Y (pairT z1 z2))
            (triPrimaryZB.val (inst2 leftAffineBody Y z1) z2) := by
        intro Δ Y z1 z2
        have hfst : Δ ⊢[PRAAx] fstT (pairT z1 z2) ≐ z1 := by ipra_eval
        have hsnd : Δ ⊢[PRAAx] sndT (pairT z1 z2) ≐ z2 := by ipra_eval
        have hpos_eq : Δ ⊢[PRAAx] inst2 compZB.pos Y (pairT z1 z2) ≐
            inst2 triPrimaryZB.pos (inst2 leftAffineBody Y z1) z2 := by
          change Δ ⊢[PRAAx] Syn.subst ![Y, pairT z1 z2]
            (inst2 triPrimaryZB.pos (inst2 leftAffineBody (var 0) (fstT (var 1))) (sndT (var 1))) ≐ _
          simp only [subst_inst2, subst_fstT, subst_sndT, Syn.subst_var,
            Matrix.cons_val_zero, Matrix.cons_val_one]
          ipra_rw [hfst, hsnd] using [subst_inst2]
        have hneg_eq : Δ ⊢[PRAAx] inst2 compZB.neg Y (pairT z1 z2) ≐
            inst2 triPrimaryZB.neg (inst2 leftAffineBody Y z1) z2 := by
          change Δ ⊢[PRAAx] Syn.subst ![Y, pairT z1 z2]
            (inst2 triPrimaryZB.neg (inst2 leftAffineBody (var 0) (fstT (var 1))) (sndT (var 1))) ≐ _
          simp only [subst_inst2, subst_fstT, subst_sndT, Syn.subst_var,
            Matrix.cons_val_zero, Matrix.cons_val_one]
          ipra_rw [hfst, hsnd] using [subst_inst2]
        apply ZT.derive
        simp only [ZT.toZ, ZB.val]
        rw [natEq hpos_eq, natEq hneg_eq]
      have hsc : ZT.toZ Γ (g.sum (size p m t) y) =
          ZT.toZ Γ K * ZT.toZ Γ (compZB.sum (size p m t) (pairT za zt)) := by
        refine ZB.toZ_sum_scale g compZB K (size p m t) y (pairT za zt) ?_
        ipra_enter [hY] with [hg_mid] using [subst_size, ZT.subst_eq, ZB.subst_val,
          ZT.subst_mul, subst_pairT, subst_inst2]
        have hq := Prf.allE (var 0) hg_mid
        simp only [Fm.subst_imp, subst_lt, subst_size, ZT.subst_eq, ZB.subst_val, ZT.subst_mul,
          subst_inst2, Syn.subst_var, Syn.inst_zero, subst_up_shift_raw, subst_inst_shift_raw, zt_subst_inst_up_shift] at hq
        have h1' := hq.impE hY
        have h2' := hcomp_val (Δ := lt (var 0) (size (Syn.shift p) (Syn.shift m) (Syn.shift t)) :: List.map Fm.shift Γ)
          (var 0) (Syn.shift za) (Syn.shift zt)
        apply ZT.derive
        dsimp only [Syn.shift] at h2'
        rw [ZT.toZ_eq h1', ZT.toZ_mul, ZT.toZ_mul, ← ZT.toZ_eq h2']
      have hs : ZT.toZ Γ (compZB.sum (size p m t) (pairT za zt)) =
          ZT.toZ Γ (triPrimaryZB.sum (size p m t) zt) := by
        refine ZT.toZ_eq (signed_sum (embeds_of_permutes hperm) ?_)
        ipra_enter [_hY] using [subst_size, ZT.subst_eq, ZB.subst_val, subst_pairT, subst_inst2]
        have hza_eq : Syn.subst (fun i => var i.succ) za =
            affineData (Syn.shift p) (Syn.shift m) (Syn.shift t)
              (diagBlock (Syn.shift p) (Syn.shift N) (Syn.shift a) (Syn.shift m)
                (Syn.shift t + Syn.shift b) (conjugate (Syn.shift p) (Syn.shift N) (Syn.shift L) (Syn.shift P) (Syn.shift A)))
              (Syn.shift X) := by
          simp only [za, D, B, subst_affineData, subst_diagBlock, subst_conjugate, PTm.subst_add, Syn.shift]
        simpa only [hza_eq, Syn.shift] using hcomp_val (var 0) (Syn.shift za) (Syn.shift zt)
      rw [hsc, hs]
    have hsum0 : Γ ⊢[PRAAx] ZT.eq (triPrimaryZB.sum (size p m t) zt) (ZT.ofNat zero) := by
      refine primary_triangular_sum h (.eqRefl (m + t)) hm ht hD_lt hT_lt ?_
      unfold triangularValues
      dsimp only [zt]
      ipra_enter [_hY] using [subst_size, ZT.subst_eq, ZB.subst_val, subst_primaryValue,
        subst_triangular, subst_triPrimaryData, PTm.subst_add]
      exact triPrimaryZB_val (Syn.shift p) (Syn.shift m + Syn.shift t) (Syn.shift d) (Syn.shift H)
        (Syn.shift m) (Syn.shift t) (Syn.shift D) (Syn.shift T) (var 0)
    apply ZT.derive
    rw [hsum_eq, ZT.toZ_eq hsum0, ZT.toZ_ofNat]
    simp
  exact hreidx

/-! ## Axiom checks (16 public theorems) -/

#print axioms primaryZB_val
#print axioms primary_conjugate_eq
#print axioms primary_distinct_mul_zero
#print axioms primary_twoBlock_weighted_cancel
#print axioms primary_weighted_right_coset_cancel
#print axioms diagBlock_lt
#print axioms diagBlock_at
#print axioms diagBlock_unit
#print axioms diagBlock_mul_of_blockUpper
#print axioms diagBlock_split_is_triangular
#print axioms midUnipotent_isGL
#print axioms midUnipotent_entry_cases
#print axioms midUnipotent_isMaskedBlockUpper
#print axioms mul_midUnipotent_entry_unchanged
#print axioms mul_midUnipotent_diagBlock_mid
#print axioms midUnipotent_coset_primary_cancel

end LeanProofs.IPRA.Algebra.FiniteFields.StrictBlockCancellation
