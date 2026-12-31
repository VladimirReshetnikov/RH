import IPRADerivations.Algebra.FiniteFields.FiniteFieldMaskedBlockTriangular
import IPRADerivations.Algebra.FiniteFields.FiniteFieldTwoFlagRectangles
import IPRADerivations.Combinatorics.TwoFlagStabilizer
import IPRADerivations.Core.Fubini
import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.ProdLemmas
import IPRADerivations.Core.SumTactics

/-! # Concrete two-flag joint stabilizer in `GL_N(𝔽_p)` in iPRA

General finite-field linear-algebra module (`0` direct or transitive `GRH/` imports;
`0` `sorryAx`; standard Lean axioms `[propext, Classical.choice, Quot.sound]`)
bridging `FiniteFieldTwoFlagRectangles` (`twoFlag_concrete_joint_stabilizer_iff`)
and `FiniteFieldMaskedBlockTriangular` (`maskedBlockUpper_gl_card`,
`maskedBlockUpper_{unit,mul,inv}`) to `Combinatorics.TwoFlagStabilizer`
(`twoFlagStabOrder`):

1. **Section 1 — Lex-flattened cell composition & dominant block mask** (5 theorems):
   - `lexCellWidth_at`, `lexDomMask_at`, `lexDomMask_isBool`,
     `lexDomMask_isTransitive`, `lexDomMask_forbidden_iff`.
2. **Section 2 — Exact combinatorial match to `Combinatorics.TwoFlagStabilizer`** (5 theorems):
   - `compSum_lexCellWidth_row`, `compProdGLOrder_lexCellWidth`,
     `maskedColRows_lexDomMask`, `maskedUpperArea_lexDomMask`,
     `maskedBlockUpper_twoFlag_card`.
3. **Section 3 — Conjugation transport on `GL_N(𝔽_p)`** (3 theorems):
   - `conjugate_mul_compat`, `conjugate_frameInverse`, `rank_conjInd_eq`.
4. **Section 4 — Concrete two-flag joint stabilizer reflection, cardinality & inversion** (5 theorems):
   - `compSum_twoFlag_eq_iter`, `blockOf_twoFlag_eq_colCellIdx`,
     `twoFlagJointStabInd_eq_one_iff`, `twoFlag_joint_stabilizer_card`,
     `twoFlag_joint_stabilizer_inv`. -/

set_option autoImplicit false

open private twoFlagBasisIter_zero twoFlagBasisIter_succ
  from IPRADerivations.Algebra.FiniteFields.FiniteFieldTwoFlagCommonBasis

namespace LeanProofs.IPRA.Algebra.FiniteFields.TwoFlagStabilizer

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
  (size subst_size unit subst_unit mul subst_mul entry subst_entry
   conjugate subst_conjugate basisChange subst_basisChange basisChange_reverse
   frameTest subst_frameTest frameTest_cases frameTest_of
   frameInverse subst_frameInverse frameInverse_spec
   reverse_inverse mul_unit unit_mul mul_eq
   conjugate_lt conjugate_inverse)
open LeanProofs.IPRA.Algebra.FiniteFields.BlockTriangular
  (isGL subst_isGL isGL_inv isGL_conjugate_iff)
open LeanProofs.IPRA.Algebra.FiniteFields.TwoFlagBruhat
  (isFlag subst_isFlag isFlag_subspace isFlag_zero isFlag_top
   preservesFlag subst_preservesFlag subst_preservesSubspace preservesSubspace_unit)
open LeanProofs.IPRA.Combinatorics.FlagGridSplitting (cellDimBody)
open LeanProofs.IPRA.Algebra.FiniteFields.TwoFlagCommonBasis
  (twoFlagData subst_twoFlagData twoFlagDimTable cellWidth cellWidth_eq_cellDim
   twoFlagBasis subst_twoFlagBasis twoFlagBasisInv subst_twoFlagBasisInv
   twoFlagBasis_spec colCellIdx subst_colCellIdx colCellIdx_spec
   twoFlagBasisIter subst_twoFlagBasisIter)
open LeanProofs.IPRA.Algebra.FiniteFields.TwoFlagRectangles
  (twoFlag_concrete_joint_stabilizer_iff)
open LeanProofs.IPRA.Algebra.FiniteFields.MaskedBlockTriangular
  (blockOf subst_blockOf blockOf_eq_of_interval
   colMaskRowBody colMaskRowBody_at maskedColRows
   maskedUpperAreaStep maskedUpperAreaStep_at maskedUpperArea
   isBoolBlockMask isTransitiveMask isMaskedBlockUpper subst_isMaskedBlockUpper
   mbuData subst_mbuData maskedBlockUpperInd maskedBlockUpperGLInd
   maskedBlockUpperInd_eq_one_iff maskedBlockUpper_gl_card maskedBlockUpper_inv)
open LeanProofs.IPRA.Combinatorics.ParabolicFlags
  (compSum compProdGLOrder compGLBody compGLBody_at glOrder subst_glOrder
   vecSum vecOffDiag vecOffDiagBody vecOffDiagBody_at)
open LeanProofs.IPRA.Combinatorics.TwoFlagMatching
  (cellVal subst_cellVal transposeCell transposeCell_at rowSum subst_rowSum colSum subst_colSum
   rowSumBody rowSumBody_at colSumBody colSumBody_at colOffDiag
   totalByRows totalByCols)
open LeanProofs.IPRA.Combinatorics.TwoFlagStabilizer
  (rowUpperArea rowUpperBody rowUpperBody_at colUpperArea colUpperBody colUpperBody_at
   diagCellBody diagCellBody_at domCellBody domCellBody_at
   domUpperArea cellProdGLOrder subst_cellProdGLOrder rowProdGLBody rowProdGLBody_at
   twoFlagStabOrder)
open LeanProofs.IPRA.Foundations.BoundedReflection (sgB inst2_sgB)
open LeanProofs.IPRA.Foundations.FilteredEnumeration (rank retractsVia rank_eq_via)
open LeanProofs.IPRA.Foundations.FiniteSetExponential (pair_fst pair_snd pair_eta fst_lt)
open LeanProofs.IPRA.SumTactics (sum_split_of_eq prod_one_of_bounded inst2_zero inst2_one)
open LeanProofs.IPRA.Foundations.BoundedReflection (one_ne_zero)
open LeanProofs.IPRA.Signum (sg sg_zero sg_succ)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Private substitution and arithmetic helpers -/

private theorem subst_quo_local {k r : ℕ} (σ : Fin k → PTm r) (a b : PTm k) :
    Syn.subst σ (quo a b) = quo (Syn.subst σ a) (Syn.subst σ b) := by
  simp [quo, subst_ap2]

private theorem subst_rem_local {k r : ℕ} (σ : Fin k → PTm r) (a b : PTm k) :
    Syn.subst σ (rem a b) = rem (Syn.subst σ a) (Syn.subst σ b) := by
  simp [rem, subst_ap2]

private theorem subst_pw_local {k r : ℕ} (σ : Fin k → PTm r) (a b : PTm k) :
    Syn.subst σ (pw a b) = pw (Syn.subst σ a) (Syn.subst σ b) := by
  simp [pw, subst_ap2]

private theorem subst_one_local {k r : ℕ} (σ : Fin k → PTm r) :
    Syn.subst σ (one : PTm k) = one := by
  simp [one]

private theorem subst_compSum_local {k r : ℕ} (σ : Fin k → PTm r) (w : PTm 2) (s x : PTm k) :
    Syn.subst σ (compSum w s x) = compSum w (Syn.subst σ s) (Syn.subst σ x) := by
  simp [compSum, subst_ap2]

private theorem subst_compProdGLOrder_local {k r : ℕ} (σ : Fin k → PTm r) (w : PTm 2) (Q s x : PTm k) :
    Syn.subst σ (compProdGLOrder w Q s x) =
      compProdGLOrder w (Syn.subst σ Q) (Syn.subst σ s) (Syn.subst σ x) := by
  simp [compProdGLOrder, subst_ap2, subst_pairT]

private theorem subst_totalByRows_local {k r : ℕ} (σ : Fin k → PTm r) (A : PTm 2) (a c x : PTm k) :
    Syn.subst σ (totalByRows A a c x) =
      totalByRows A (Syn.subst σ a) (Syn.subst σ c) (Syn.subst σ x) := by
  simp [totalByRows, subst_ap2, subst_pairT]

private theorem subst_totalByCols_local {k r : ℕ} (σ : Fin k → PTm r) (A : PTm 2) (a c x : PTm k) :
    Syn.subst σ (totalByCols A a c x) =
      totalByCols A (Syn.subst σ a) (Syn.subst σ c) (Syn.subst σ x) := by
  simp [totalByCols, subst_ap2, subst_pairT]

private theorem subst_up_shift_raw {k r : ℕ} (σ : Fin k → PTm r) (t : PTm k) :
    Syn.subst (Syn.up σ) (Syn.subst (fun i : Fin k => var i.succ) t) =
      Syn.subst (fun i : Fin r => var i.succ) (Syn.subst σ t) :=
  Syn.subst_up_shift σ t

private theorem subst_inst_shift_raw {k : ℕ} (t u : PTm k) :
    Syn.subst (Syn.inst t) (Syn.subst (fun i : Fin k => var i.succ) u) = u :=
  Syn.subst_inst_shift t u

private theorem inst2_unfold (body : PTm 2) (i x : PTm n) :
    inst2 body i x = Syn.subst ![i, x] body := rfl

private theorem congrPairT {a₁ a₂ b₁ b₂ : PTm n}
    (ha : Γ ⊢[PRAAx] a₁ ≐ a₂) (hb : Γ ⊢[PRAAx] b₁ ≐ b₂) :
    Γ ⊢[PRAAx] pairT a₁ b₁ ≐ pairT a₂ b₂ := by
  ipra_congr (pairT (var 0) (var 1) : PTm 2) with [ha, hb] using [subst_pairT]

private theorem fst_congr {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] fstT a ≐ fstT b := by
  ipra_rw [h] using [subst_fstT]

private theorem snd_congr {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] sndT a ≐ sndT b := by
  ipra_rw [h] using [subst_sndT]

private theorem eqb_congr_left {a₁ a₂ b : PTm n} (h : Γ ⊢[PRAAx] a₁ ≐ a₂) :
    Γ ⊢[PRAAx] eqb a₁ b ≐ eqb a₂ b := by
  ipra_rw [h] using [subst_eqb]

private theorem glOrder_congr_dim {Q m₁ m₂ : PTm n} (h : Γ ⊢[PRAAx] m₁ ≐ m₂) :
    Γ ⊢[PRAAx] glOrder Q m₁ ≐ glOrder Q m₂ := by
  ipra_rw [h] using [subst_glOrder]

private theorem size_congr_sq {p N₁ N₂ : PTm n} (h : Γ ⊢[PRAAx] N₁ ≐ N₂) :
    Γ ⊢[PRAAx] size p N₁ N₁ ≐ size p N₂ N₂ := by
  ipra_rw [h] using [subst_size]

private theorem pos_of_le_one {c : PTm n} (hc : Γ ⊢[PRAAx] le one c) :
    Γ ⊢[PRAAx] c ≐ (pred c).succ :=
  Common.pos_of_one_le hc

private theorem lt_succ_self (a : PTm n) : Γ ⊢[PRAAx] lt a (succ a) :=
  Common.lt_succ_of_le (le_refl a)

private theorem one_le_succ (a : PTm n) : Γ ⊢[PRAAx] le one (succ a) := by
  show Γ ⊢[PRAAx] monus (succ zero) (succ a) ≐ zero
  exact (succ_monus_succ zero a).eqTrans (zero_monus a)

private theorem one_le_pw_local {p : PTm n} (h1 : Γ ⊢[PRAAx] le one p) (k : PTm n) :
    Γ ⊢[PRAAx] le one (pw p k) := by
  ipra_induct k using [subst_le, subst_pw_local, subst_one_local]
  · exact le_congr (.eqRefl one) (pw_zero p).eqSymm (le_refl one)
  · ipra_step [ih] with [h1] using [subst_le, subst_pw_local, subst_one_local]
    ipra_scope m sh Δ shifting [p]
    have hs1 : Δ ⊢[PRAAx] le (one * one) (p' * one) := mul_le_mul_right one h1
    have hs2 : Δ ⊢[PRAAx] le (p' * one) (p' * pw p' m) := mul_le_mul_left p' ih
    have hs3 : Δ ⊢[PRAAx] le (p' * pw p' m) (pw p' m * p') :=
      le_congr (.eqRefl _) (mul_comm p' (pw p' m)) (le_refl _)
    exact le_congr (one_mul one) (pw_succ p' m).eqSymm (le_trans (le_trans hs1 hs2) hs3)

private theorem eq_zero_of_lt_one {a : PTm n} (h : Γ ⊢[PRAAx] lt a one) :
    Γ ⊢[PRAAx] a ≐ zero :=
  (monus_zero a).eqSymm.eqTrans ((succ_monus_succ a zero).eqSymm.eqTrans h)

private theorem rem_lt_of_one_le {a c : PTm n} (hc : Γ ⊢[PRAAx] le one c) :
    Γ ⊢[PRAAx] lt (rem a c) c :=
  (div_mod_at (x := a) (pos_of_le_one hc)).andE₂

private theorem lt_zero_monus_of_lt {a b : PTm n} (h : Γ ⊢[PRAAx] lt b a) :
    Γ ⊢[PRAAx] lt zero (monus a b) := by
  have heq : Γ ⊢[PRAAx] a ≐ b + monus a b := eq_add_of_le (le_of_lt h)
  refine .orE (zero_or_succ (monus a b)) ?_ ?_
  · have ha : ((monus a b ≐ zero) :: Γ) ⊢[PRAAx] a ≐ b :=
      heq.wk.eqTrans ((congrAdd (.eqRefl b) Prf.hyp0).eqTrans (add_zero b))
    exact .botE _ (lt_irrefl b _ (lt_congr (.eqRefl b) ha h.wk))
  · exact le_congr (.eqRefl one) Prf.hyp0.eqSymm (one_le_succ (pred (monus a b)))

private theorem rem_mul_add_lt {c i j : PTm n} (hc : Γ ⊢[PRAAx] le one c) (hj : Γ ⊢[PRAAx] lt j c) :
    Γ ⊢[PRAAx] rem (i * c + j) c ≐ j :=
  pair_snd (pos_of_le_one hc) hj

private theorem quo_mul_add_lt {c i j : PTm n} (hc : Γ ⊢[PRAAx] le one c) (hj : Γ ⊢[PRAAx] lt j c) :
    Γ ⊢[PRAAx] quo (i * c + j) c ≐ i :=
  pair_fst (pos_of_le_one hc) hj

private theorem succ_mul_eq_mul_add (r c : PTm n) :
    Γ ⊢[PRAAx] succ r * c ≐ r * c + c :=
  (mul_comm (succ r) c).eqTrans ((mul_succ c r).eqTrans (congrAdd (mul_comm c r) (.eqRefl c)))

private theorem mul_add_lt_mul_of_lt {c i r j : PTm n}
    (hi : Γ ⊢[PRAAx] lt i r) (hj : Γ ⊢[PRAAx] lt j c) :
    Γ ⊢[PRAAx] lt (i * c + j) (r * c) := by
  have h1 : Γ ⊢[PRAAx] lt (i * c + j) (i * c + c) :=
    LeanProofs.IPRA.Order.add_lt_add_left (i * c) hj
  have h3 : Γ ⊢[PRAAx] le (succ i * c) (r * c) := mul_le_mul_right c hi
  have h4 : Γ ⊢[PRAAx] le (i * c + c) (r * c) :=
    le_congr (succ_mul_eq_mul_add i c) (.eqRefl (r * c)) h3
  exact lt_of_lt_of_le h1 h4

private theorem eqb_monus_zero_eq_one_iff {a b : PTm n} :
    (Γ ⊢[PRAAx] eqb (monus a b) zero ≐ one) ↔ (Γ ⊢[PRAAx] le a b) := by
  constructor
  · intro h; exact Common.eq_of_eqb h
  · intro h; exact eqb_of_eq h

private theorem eqb_monus_zero_eq_zero_iff {a b : PTm n} :
    (Γ ⊢[PRAAx] eqb (monus a b) zero ≐ zero) ↔ (Γ ⊢[PRAAx] lt b a) := by
  constructor
  · intro h
    refine .orE (lt_or_le b a) Prf.hyp0 ?_
    have h1 : ((le a b) :: Γ) ⊢[PRAAx] eqb (monus a b) zero ≐ one := eqb_of_eq Prf.hyp0
    exact .botE _ (one_ne_zero _ (h1.eqSymm.eqTrans h.wk))
  · intro h
    exact (eqb_comm (monus a b) zero).eqTrans (eqb_zero_of_lt (lt_zero_monus_of_lt h))

private theorem isMaskedBlockUpper_at {w M : PTm 2} {p k x zM A r c : PTm n}
    (h : Γ ⊢[PRAAx] isMaskedBlockUpper w M p k x zM A)
    (hr : Γ ⊢[PRAAx] lt r (compSum w k x))
    (hc : Γ ⊢[PRAAx] lt c (compSum w k x))
    (hforb : Γ ⊢[PRAAx]
      lt (blockOf w k x c) (blockOf w k x r) ⋎
        (lt (blockOf w k x r) (blockOf w k x c) ⋏
          inst2 M (pairT (blockOf w k x r) (blockOf w k x c)) zM ≐ zero)) :
    Γ ⊢[PRAAx] entry p (compSum w k x) A r c ≐ zero := by
  have h1 := Prf.allE r h
  simp only [Fm.subst_imp, Fm.subst_all, Fm.subst_or, Fm.subst_and, Fm.subst_eq,
    subst_lt, subst_inst2, subst_pairT, subst_blockOf, subst_compSum_local, subst_entry,
    subst_up_shift_raw, subst_inst_shift_raw, ConciseIPRA.PTm.subst_zero,
    Syn.subst_var, Syn.up, Syn.inst, Fin.cases_zero, Syn.shift] at h1
  have h2 := Prf.allE c (h1.impE hr)
  simp only [Fm.subst_imp, Fm.subst_or, Fm.subst_and, Fm.subst_eq,
    subst_lt, subst_inst2, subst_pairT, subst_blockOf, subst_compSum_local, subst_entry,
    subst_inst_shift_raw, ConciseIPRA.PTm.subst_zero,
    Syn.subst_var, Syn.inst, Fin.cases_zero] at h2
  have hidx_eq : Syn.subst (Syn.inst c)
      (Fin.cases (var 0) (fun i_1 => Syn.subst (fun i => var i.succ) (Fin.cases r var i_1)) 1) = r := by
    change Syn.subst (Syn.inst c) (Syn.subst (fun i => var i.succ) r) = r
    exact subst_inst_shift_raw c r
  rw [hidx_eq] at h2
  exact (h2.impE hc).impE hforb

private theorem isGL_congr_size {p N₁ N₂ A : PTm n} (h : Γ ⊢[PRAAx] N₁ ≐ N₂) :
    (Γ ⊢[PRAAx] isGL p N₁ A) ↔ (Γ ⊢[PRAAx] isGL p N₂ A) := by
  constructor <;> intro hg
  · ipra_rw [h] at hg using [subst_isGL]; exact hg
  · ipra_rw [h.eqSymm] at hg using [subst_isGL]; exact hg

private theorem isMaskedBlockUpper_congr_mat {w M : PTm 2} {p k x zM A₁ A₂ : PTm n}
    (h : Γ ⊢[PRAAx] A₁ ≐ A₂) :
    (Γ ⊢[PRAAx] isMaskedBlockUpper w M p k x zM A₁) ↔
    (Γ ⊢[PRAAx] isMaskedBlockUpper w M p k x zM A₂) := by
  constructor <;> intro hm
  · ipra_rw [h] at hm using [subst_isMaskedBlockUpper]; exact hm
  · ipra_rw [h.eqSymm] at hm using [subst_isMaskedBlockUpper]; exact hm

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

private theorem entry_congr_size {p N₁ N₂ A r c : PTm n} (h : Γ ⊢[PRAAx] N₁ ≐ N₂) :
    Γ ⊢[PRAAx] entry p N₁ A r c ≐ entry p N₂ A r c := by
  ipra_rw [h] using [subst_entry]

private theorem entry_zero_of_size_eq {p N₁ N₂ A r c : PTm n}
    (h : Γ ⊢[PRAAx] N₁ ≐ N₂) (h0 : Γ ⊢[PRAAx] entry p N₂ A r c ≐ zero) :
    Γ ⊢[PRAAx] entry p N₁ A r c ≐ zero :=
  (entry_congr_size h).eqTrans h0

private theorem frameTest_congr_size {p N₁ N₂ A : PTm n} (h : Γ ⊢[PRAAx] N₁ ≐ N₂) :
    Γ ⊢[PRAAx] frameTest p N₁ N₁ A ≐ frameTest p N₂ N₂ A := by
  ipra_rw [h] using [subst_frameTest]

private theorem isFlag_imp_N_zero {G : PTm 2} {p N zG : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hG : Γ ⊢[PRAAx] isFlag G p N zero zG) :
    Γ ⊢[PRAAx] N ≐ zero := by
  refine .orE (zero_or_succ N) Prf.hyp0 ?_
  let Δ := (N ≐ succ (pred N)) :: Γ
  have h1 : Δ ⊢[PRAAx] le one p := le_trans Common.one_le_two hp.wk.andE₁
  have hsz : Δ ⊢[PRAAx] le two (size p N one) := by
    have hpw : Δ ⊢[PRAAx] le p (pw p N) := by
      have hpN : Δ ⊢[PRAAx] pw p N ≐ pw p (succ (pred N)) :=
        congrAp2 powF Prf.hyp0 (.eqRefl p)
      have hmul : Δ ⊢[PRAAx] pw p (succ (pred N)) ≐ pw p (pred N) * p := pw_succ p (pred N)
      have hpos : Δ ⊢[PRAAx] le one (pw p (pred N)) := one_le_pw_local h1 (pred N)
      have hle : Δ ⊢[PRAAx] le (one * p) (pw p (pred N) * p) := mul_le_mul_right p hpos
      exact le_congr (one_mul p) (hpN.eqTrans hmul).eqSymm hle
    have hsz1 : Δ ⊢[PRAAx] size p N one ≐ pw p N := by
      unfold size
      exact (congrAp2 powF (.eqRefl one) (.eqRefl _)).eqTrans (pw_one (pw p N))
    exact le_congr (.eqRefl two) hsz1.eqSymm (le_trans hp.wk.andE₁ hpw)
  have htop := isFlag_top hG.wk hsz
  have hzero := isFlag_zero hG.wk hsz htop
  exact .botE _ (one_ne_zero _ hzero)

private theorem isFlag_preserves_of_N_zero {F : PTm 2} {p N r A zF : PTm n}
    (hp : Γ ⊢[PRAAx] le two p) (_hF : Γ ⊢[PRAAx] isFlag F p N r zF)
    (hN : Γ ⊢[PRAAx] N ≐ zero) (hA : Γ ⊢[PRAAx] lt A (size p N N)) :
    Γ ⊢[PRAAx] preservesFlag F p N r A zF := by
  have h1 := le_trans Common.one_le_two hp
  have hsz0 : Γ ⊢[PRAAx] size p N N ≐ one := by
    unfold size
    exact (congrAp2 powF hN (.eqRefl _)).eqTrans (pw_zero _)
  have hA0 : Γ ⊢[PRAAx] A ≐ zero := eq_zero_of_lt_one (lt_congr (.eqRefl A) hsz0 hA)
  have hu0 : Γ ⊢[PRAAx] unit p N ≐ zero := by
    have hlt := LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.unit_lt N h1
    exact eq_zero_of_lt_one (lt_congr (.eqRefl _) hsz0 hlt)
  have hAu : Γ ⊢[PRAAx] A ≐ unit p N := hA0.eqTrans hu0.eqSymm
  unfold preservesFlag
  ipra_enter [_hj] with [hAu, hp] using [subst_le, subst_preservesSubspace, subst_pairT]
  ipra_rw [hAu] using [subst_preservesSubspace]
  exact preservesSubspace_unit hp

private theorem isGL_of_N_zero {p N A : PTm n}
    (hp : Γ ⊢[PRAAx] le one p) (hN : Γ ⊢[PRAAx] N ≐ zero)
    (hA : Γ ⊢[PRAAx] lt A (size p N N)) :
    Γ ⊢[PRAAx] isGL p N A := by
  have hsz : Γ ⊢[PRAAx] size p N N ≐ one := by
    unfold size
    exact (congrAp2 powF hN (.eqRefl _)).eqTrans (pw_zero _)
  have hlt_u := LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.unit_lt N hp
  have hu0 : Γ ⊢[PRAAx] unit p N ≐ zero := eq_zero_of_lt_one (lt_congr (.eqRefl _) hsz hlt_u)
  have hmul : Γ ⊢[PRAAx] mul p N N N (unit p N) A ≐ unit p N := by
    have hltm := LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.mul_lt
      N N N (unit p N) A hp
    exact (eq_zero_of_lt_one (lt_congr (.eqRefl _) hsz hltm)).eqTrans hu0.eqSymm
  exact .andI hA (frameTest_of hlt_u hmul)

private theorem sum_add_eq (f g h : PTm 2) (x y z N : PTm n)
    (hpt : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      inst2 h (var 0) (Syn.shift z) ≐
        inst2 f (var 0) (Syn.shift x) + inst2 g (var 0) (Syn.shift y))) :
    Γ ⊢[PRAAx] ap2 (sumF h) N z ≐ ap2 (sumF f) N x + ap2 (sumF g) N y := by
  ipra_qfind_upto N with
    (ap2 (sumF h) (var 0) (Syn.shift z) ≐
      ap2 (sumF f) (var 0) (Syn.shift x) + ap2 (sumF g) (var 0) (Syn.shift y))
  · exact (sum_zero h z).eqTrans ((congrAdd (sum_zero f x) (sum_zero g y)).eqTrans (add_zero zero)).eqSymm
  · let a := ap2 (sumF f) (var 0) (Syn.shift x)
    let b := ap2 (sumF g) (var 0) (Syn.shift y)
    let c := inst2 f (var 0) (Syn.shift x)
    let d := inst2 g (var 0) (Syn.shift y)
    have hstep : _ ⊢[PRAAx] inst2 h (var 0) (Syn.shift z) ≐ c + d :=
      hpt.atBoundedStep (P := ap2 (sumF h) (var 0) (Syn.shift z) ≐ a + b)
    have hL : (lt (var 0) (Syn.shift N) :: (ap2 (sumF h) (var 0) (Syn.shift z) ≐ a + b) :: Γ.map Fm.shift) ⊢[PRAAx]
        ap2 (sumF h) (succ (var 0)) (Syn.shift z) ≐ (a + b) + (c + d) :=
      (sum_succ' h (var 0) (Syn.shift z)).eqTrans (congrAdd Prf.hyp1 hstep)
    let Δs := lt (var 0) (Syn.shift N) :: (ap2 (sumF h) (var 0) (Syn.shift z) ≐ a + b) :: Γ.map Fm.shift
    have hR : Δs ⊢[PRAAx] ap2 (sumF f) (succ (var 0)) (Syn.shift x) + ap2 (sumF g) (succ (var 0)) (Syn.shift y) ≐
        (a + c) + (b + d) :=
      congrAdd (sum_succ' f (var 0) (Syn.shift x)) (sum_succ' g (var 0) (Syn.shift y))
    have hrearr : Δs ⊢[PRAAx] (a + b) + (c + d) ≐ (a + c) + (b + d) :=
      (add_assoc a b (c + d)).eqTrans
        ((congrAdd (.eqRefl a) ((add_assoc b c d).eqSymm.eqTrans
          ((congrAdd (add_comm b c) (.eqRefl d)).eqTrans (add_assoc c b d)))).eqTrans
          (add_assoc a c (b + d)).eqSymm)
    exact hL.eqTrans (hrearr.eqTrans hR.eqSymm)

private theorem diag_sum_eq_colUpperArea_local (A : PTm 2) (r c x : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF (oB (diagCellBody A))) r (pairT c x) ≐ colUpperArea A r c x := by
  refine (fubini (diagCellBody A) r c x).eqTrans ?_
  unfold colUpperArea
  refine sum_congr_bounded (pB (diagCellBody A)) (colUpperBody A)
    (pairT r x) (pairT r x) c ?_
  ipra_enter [hj] using [subst_inst2, subst_pairT]
  ipra_scope j sh Δ shifting [r, x]
  refine (pB_at (diagCellBody A) j r' x').eqTrans
    (.eqTrans ?_ (colUpperBody_at A j r' x').eqSymm)
  unfold colOffDiag vecOffDiag
  refine sum_congr_bounded (colB (diagCellBody A)) (vecOffDiagBody (transposeCell A))
    (pairT j x') (pairT j x') r' ?_
  ipra_enter [hi] using [subst_inst2, subst_pairT]
  ipra_scope i sh₂ Δ₂ shifting [j, x']
  exact (Fubini.col_pt (diagCellBody A) i j' x'').eqTrans
    ((diagCellBody_at A i j' x'').eqTrans
      ((congrMul (.eqRefl _) (transposeCell_at A i j' x'').eqSymm).eqTrans
        (vecOffDiagBody_at (transposeCell A) i (pairT j' x'')).eqSymm))

private theorem colSum_succ_eq (A : PTm 2) (i j x : PTm n) :
    Γ ⊢[PRAAx] colSum A (succ i) j x ≐ colSum A i j x + cellVal A i j x := by
  unfold colSum vecSum
  exact (sum_succ (transposeCell A) i (pairT j x)).eqTrans
    (congrAdd (.eqRefl _) (transposeCell_at A i j x))

private theorem totalByRows_succ_eq (A : PTm 2) (i c x : PTm n) :
    Γ ⊢[PRAAx] totalByRows A (succ i) c x ≐ totalByRows A i c x + rowSum A c i x := by
  unfold totalByRows
  exact (sum_succ (rowSumBody A) i (pairT c x)).eqTrans
    (congrAdd (.eqRefl _) (rowSumBody_at A i c x))

private theorem totalByCols_succ_eq (A : PTm 2) (i j x : PTm n) :
    Γ ⊢[PRAAx] totalByCols A i (succ j) x ≐ totalByCols A i j x + colSum A i j x := by
  unfold totalByCols
  exact (sum_succ (colSumBody A) j (pairT i x)).eqTrans
    (congrAdd (.eqRefl _) (colSumBody_at A j i x))

/-! ## Section 1 — Lex-flattened cell composition & dominant block mask -/

/-- Lex-flattened composition body: `t ↦ A(quo t c, rem t c, x)` with parameter `⟨c, x⟩`. -/
def lexCellWidth (A : PTm 2) : PTm 2 :=
  cellVal A (quo (var 0) (fstT (var 1))) (rem (var 0) (fstT (var 1))) (sndT (var 1))

/-- Dominant two-flag block mask: `M(⟨a, b⟩, c) = [rem a c ≤ rem b c] ∈ {0, 1}`. -/
def lexDomMask : PTm 2 :=
  eqb (monus (rem (fstT (var 0)) (var 1)) (rem (sndT (var 0)) (var 1))) zero

/-- 1. Pointwise evaluation of `lexCellWidth`. -/
theorem lexCellWidth_at (A : PTm 2) (t c x : PTm n) :
    Γ ⊢[PRAAx] inst2 (lexCellWidth A) t (pairT c x) ≐
      cellVal A (quo t c) (rem t c) x := by
  have hEq : inst2 (lexCellWidth A) t (pairT c x) =
      cellVal A (quo t (fstT (pairT c x))) (rem t (fstT (pairT c x))) (sndT (pairT c x)) := by
    rw [inst2_unfold]
    simp only [lexCellWidth, subst_cellVal, subst_quo_local, subst_rem_local,
      subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hEq]
  have hq : Γ ⊢[PRAAx] quo t (fstT (pairT c x)) ≐ quo t c := by
    ipra_rw [fst_pair c x] using [subst_quo_local]
  have hr : Γ ⊢[PRAAx] rem t (fstT (pairT c x)) ≐ rem t c := by
    ipra_rw [fst_pair c x] using [subst_rem_local]
  exact congrInst2 A hr (congrPairT hq (snd_pair c x))

/-- 2. Pointwise evaluation of `lexDomMask`. -/
theorem lexDomMask_at (a b c : PTm n) :
    Γ ⊢[PRAAx] inst2 lexDomMask (pairT a b) c ≐
      eqb (monus (rem a c) (rem b c)) zero := by
  have hEq : inst2 lexDomMask (pairT a b) c =
      eqb (monus (rem (fstT (pairT a b)) c) (rem (sndT (pairT a b)) c)) zero := by
    rw [inst2_unfold]
    simp only [lexDomMask, subst_eqb, PTm.subst_monus, subst_rem_local,
      subst_fstT, subst_sndT, ConciseIPRA.PTm.subst_zero, Syn.subst_var,
      Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hEq]
  have h1 : Γ ⊢[PRAAx] rem (fstT (pairT a b)) c ≐ rem a c := by
    ipra_rw [fst_pair a b] using [subst_rem_local]
  have h2 : Γ ⊢[PRAAx] rem (sndT (pairT a b)) c ≐ rem b c := by
    ipra_rw [snd_pair a b] using [subst_rem_local]
  have h3 : Γ ⊢[PRAAx] monus (rem (fstT (pairT a b)) c) (rem (sndT (pairT a b)) c) ≐
      monus (rem a c) (rem b c) := by
    ipra_rw [h1, h2] using [PTm.subst_monus]
  exact eqb_congr_left h3

/-- 3. `lexDomMask` takes boolean values `{0, 1}`. -/
theorem lexDomMask_isBool (k c : PTm n) :
    Γ ⊢[PRAAx] isBoolBlockMask lexDomMask k c := by
  unfold isBoolBlockMask
  ipra_enter [_ha, _hb, _hab] using [subst_lt, subst_inst2, subst_pairT, subst_one_local]
  refine .orE (Common.eqb_zero_or_one
    (monus (rem (var 1) (Syn.shift (Syn.shift c))) (rem (var 0) (Syn.shift (Syn.shift c)))) zero)
    ?_ ?_
  · exact .orI₁ ((lexDomMask_at (var 1) (var 0) (Syn.shift (Syn.shift c))).eqTrans Prf.hyp0)
  · exact .orI₂ ((lexDomMask_at (var 1) (var 0) (Syn.shift (Syn.shift c))).eqTrans Prf.hyp0)

/-- 4. `lexDomMask` is transitive on strict-upper pairs. -/
theorem lexDomMask_isTransitive (k c : PTm n) :
    Γ ⊢[PRAAx] isTransitiveMask lexDomMask k c := by
  unfold isTransitiveMask
  ipra_enter [_ha, _hb, _hc, _hab, _hbc, hMab, hMbc] using [subst_lt, subst_inst2, subst_pairT]
  let c3 := Syn.shift (Syn.shift (Syn.shift c))
  let a : PTm (n + 3) := var 2
  let b : PTm (n + 3) := var 1
  let d : PTm (n + 3) := var 0
  have hle_of_ne : ∀ {m : ℕ} {Δ : List (Fm PTm m)} {u v w : PTm m},
      (Δ ⊢[PRAAx] neg (inst2 lexDomMask (pairT u v) w ≐ zero)) →
      (Δ ⊢[PRAAx] le (rem u w) (rem v w)) := fun hne =>
    .orE (Common.eqb_zero_or_one (monus (rem _ _) (rem _ _)) zero)
      (.botE _ (hne.wk.impE ((lexDomMask_at _ _ _).eqTrans Prf.hyp0)))
      (eqb_monus_zero_eq_one_iff.mp Prf.hyp0)
  have h3 := eqb_monus_zero_eq_one_iff.mpr (le_trans (hle_of_ne hMab) (hle_of_ne hMbc))
  exact .impI (one_ne_zero _ (((lexDomMask_at a d c3).eqTrans h3).wk.eqSymm.eqTrans Prf.hyp0))

/-- 5. Exact equivalence between the `twoFlag_concrete_joint_stabilizer_iff` forbidden
condition `(quo b c < quo a c ∨ rem b c < rem a c)` and the masked block-upper forbidden
condition `(b < a ∨ (a < b ∧ lexDomMask(⟨a, b⟩, c) = 0))`. -/
theorem lexDomMask_forbidden_iff {a b c : PTm n} (hc : Γ ⊢[PRAAx] le one c) :
    (Γ ⊢[PRAAx] lt (quo b c) (quo a c) ⋎ lt (rem b c) (rem a c)) ↔
    (Γ ⊢[PRAAx] lt b a ⋎ (lt a b ⋏ inst2 lexDomMask (pairT a b) c ≐ zero)) := by
  have hpos := pos_of_le_one hc
  have hda : Γ ⊢[PRAAx] a ≐ quo a c * c + rem a c := pair_eta hpos a
  have hdb : Γ ⊢[PRAAx] b ≐ quo b c * c + rem b c := pair_eta hpos b
  have hra : Γ ⊢[PRAAx] lt (rem a c) c := rem_lt_of_one_le hc
  have hrb : Γ ⊢[PRAAx] lt (rem b c) c := rem_lt_of_one_le hc
  constructor
  · intro h
    refine .orE (lt_or_le b a) (.orI₁ Prf.hyp0) ?_
    refine .orE (lt_or_eq_of_le Prf.hyp0) ?_ ?_
    · let Δ1 := lt a b :: le a b :: Γ
      refine .orI₂ (.andI Prf.hyp0 ?_)
      have hqb_ge : Δ1 ⊢[PRAAx] le (quo a c) (quo b c) := by
        refine .orE (lt_or_le (quo b c) (quo a c)) ?_ Prf.hyp0
        let Δ1' := lt (quo b c) (quo a c) :: Δ1
        have hqba : Δ1' ⊢[PRAAx] lt (quo b c) (quo a c) := Prf.hyp0
        have hab : Δ1' ⊢[PRAAx] lt a b := Prf.hyp1
        have hlt : Δ1' ⊢[PRAAx] lt (quo b c * c + rem b c) (quo a c * c) :=
          mul_add_lt_mul_of_lt (c := c) hqba hrb.wk.wk.wk
        have hb_lt : Δ1' ⊢[PRAAx] lt b (quo a c * c) :=
          lt_congr hdb.wk.wk.wk.eqSymm (.eqRefl _) hlt
        have ha_ge : Δ1' ⊢[PRAAx] le (quo a c * c) a :=
          le_congr (.eqRefl _) hda.wk.wk.wk.eqSymm (le_add_right (quo a c * c) (rem a c))
        exact .botE _ (lt_irrefl _ _ (LeanProofs.IPRA.Order.lt_trans (lt_of_lt_of_le hb_lt ha_ge) hab))
      have hrem : Δ1 ⊢[PRAAx] lt (rem b c) (rem a c) :=
        .orE h.wk.wk (.botE _ (lt_irrefl _ _ (lt_of_lt_of_le Prf.hyp0 hqb_ge.wk))) Prf.hyp0
      exact (lexDomMask_at a b c).eqTrans (eqb_monus_zero_eq_zero_iff.mpr hrem)
    · let Δ2 := (a ≐ b) :: le a b :: Γ
      have heq : Δ2 ⊢[PRAAx] a ≐ b := Prf.hyp0
      have hqeq : Δ2 ⊢[PRAAx] quo b c ≐ quo a c := by ipra_rw [heq.eqSymm] using [subst_quo_local]
      have hreq : Δ2 ⊢[PRAAx] rem b c ≐ rem a c := by ipra_rw [heq.eqSymm] using [subst_rem_local]
      refine .orE h.wk.wk ?_ ?_
      · exact .botE _ (lt_irrefl _ _ (lt_congr hqeq.wk (.eqRefl _) Prf.hyp0))
      · exact .botE _ (lt_irrefl _ _ (lt_congr hreq.wk (.eqRefl _) Prf.hyp0))
  · intro h
    refine .orE h ?_ ?_
    · refine .orE (lt_or_le (quo b c) (quo a c)) (.orI₁ Prf.hyp0) ?_
      refine .orE (lt_or_eq_of_le Prf.hyp0) ?_ ?_
      · let Δ3 := lt (quo a c) (quo b c) :: le (quo a c) (quo b c) :: lt b a :: Γ
        have hqab : Δ3 ⊢[PRAAx] lt (quo a c) (quo b c) := Prf.hyp0
        have hba : Δ3 ⊢[PRAAx] lt b a := Prf.hyp2
        have hlt : Δ3 ⊢[PRAAx] lt (quo a c * c + rem a c) (quo b c * c) :=
          mul_add_lt_mul_of_lt (c := c) hqab hra.wk.wk.wk
        have ha_lt : Δ3 ⊢[PRAAx] lt a (quo b c * c) :=
          lt_congr hda.wk.wk.wk.eqSymm (.eqRefl _) hlt
        have hb_ge : Δ3 ⊢[PRAAx] le (quo b c * c) b :=
          le_congr (.eqRefl _) hdb.wk.wk.wk.eqSymm (le_add_right (quo b c * c) (rem b c))
        exact .botE _ (lt_irrefl _ _ (LeanProofs.IPRA.Order.lt_trans (lt_of_lt_of_le ha_lt hb_ge) hba))
      · let Δ4 := (quo a c ≐ quo b c) :: le (quo a c) (quo b c) :: lt b a :: Γ
        have hqeq : Δ4 ⊢[PRAAx] quo a c ≐ quo b c := Prf.hyp0
        have hba : Δ4 ⊢[PRAAx] lt b a := Prf.hyp2
        have h1 : Δ4 ⊢[PRAAx] lt (quo a c * c + rem b c) (quo a c * c + rem a c) :=
          lt_congr (hdb.wk.wk.wk.eqTrans (congrAdd (congrMul hqeq.eqSymm (.eqRefl c)) (.eqRefl _)))
            hda.wk.wk.wk hba
        exact .orI₂ (LeanProofs.IPRA.Order.lt_of_add_lt_add_left h1)
    · let Δ5 := (lt a b ⋏ inst2 lexDomMask (pairT a b) c ≐ zero) :: Γ
      have h5 : Δ5 ⊢[PRAAx] lt a b ⋏ inst2 lexDomMask (pairT a b) c ≐ zero := Prf.hyp0
      have hm0 : Δ5 ⊢[PRAAx] eqb (monus (rem a c) (rem b c)) zero ≐ zero :=
        (lexDomMask_at a b c).eqSymm.eqTrans h5.andE₂
      exact .orI₂ (eqb_monus_zero_eq_zero_iff.mp hm0)

/-! ## Section 2 — Exact combinatorial match to `Combinatorics.TwoFlagStabilizer` -/

/-- 6. Partial sum of `lexCellWidth` over `i` full rows equals `totalByRows`. -/
theorem compSum_lexCellWidth_row (A : PTm 2) {c : PTm n} (i x : PTm n)
    (hc : Γ ⊢[PRAAx] le one c) :
    Γ ⊢[PRAAx] compSum (lexCellWidth A) (i * c) (pairT c x) ≐
      totalByRows A i c x := by
  ipra_induct i using [PTm.subst_mul, subst_compSum_local, subst_totalByRows_local, subst_pairT]
  · unfold compSum totalByRows
    exact (congrAp2 (sumF (lexCellWidth A)) (zero_mul c) (.eqRefl _)).eqTrans
      ((sum_zero (lexCellWidth A) (pairT c x)).eqTrans (sum_zero (rowSumBody A) (pairT c x)).eqSymm)
  · ipra_step [ih] with [hc] using [PTm.subst_mul, subst_compSum_local, subst_totalByRows_local, subst_pairT]
    ipra_scope m sh Δ shifting [c, x]
    have hsplit : Δ ⊢[PRAAx] compSum (lexCellWidth A) (succ m * c') (pairT c' x') ≐
        compSum (lexCellWidth A) (m * c') (pairT c' x') +
          ap2 (sumF (offB (lexCellWidth A))) c' (pairT (m * c') (pairT c' x')) :=
      sum_split_of_eq (lexCellWidth A) (succ_mul_eq_mul_add m c')
    have htail : Δ ⊢[PRAAx]
        ap2 (sumF (offB (lexCellWidth A))) c' (pairT (m * c') (pairT c' x')) ≐
          rowSum A c' m x' := by
      unfold rowSum vecSum
      refine sum_congr_bounded (offB (lexCellWidth A)) A
        (pairT (m * c') (pairT c' x')) (pairT m x') c' ?_
      ipra_enter [hj] with [hc] using [subst_lt, subst_inst2, subst_pairT, PTm.subst_mul]
      let j : PTm (n + 2) := var 0
      let m'' := Syn.shift m; let c'' := Syn.shift c'; let x'' := Syn.shift x'
      exact (inst2_offB_pair (lexCellWidth A) j (m'' * c'') (pairT c'' x'')).eqTrans
        ((lexCellWidth_at A (m'' * c'' + j) c'' x'').eqTrans
          (congrInst2 A (rem_mul_add_lt hc hj)
            (congrPairT (quo_mul_add_lt hc hj) (.eqRefl x''))))
    exact hsplit.eqTrans ((congrAdd ih htail).eqTrans (totalByRows_succ_eq A m c' x').eqSymm)

/-- 7. Product of `GL` orders over `r * c` lex-flattened cells equals `cellProdGLOrder`. -/
theorem compProdGLOrder_lexCellWidth (A : PTm 2) {Q c : PTm n} (r x : PTm n)
    (hc : Γ ⊢[PRAAx] le one c) :
    Γ ⊢[PRAAx] compProdGLOrder (lexCellWidth A) Q (r * c) (pairT c x) ≐
      cellProdGLOrder A Q r c x := by
  ipra_induct r using [PTm.subst_mul, subst_compProdGLOrder_local, subst_cellProdGLOrder, subst_pairT]
  · unfold compProdGLOrder cellProdGLOrder
    exact (congrAp2 (prodF (compGLBody (lexCellWidth A))) (zero_mul c) (.eqRefl _)).eqTrans
      ((prod_zero _ _).eqTrans (prod_zero _ _).eqSymm)
  · ipra_step [ih] with [hc] using [PTm.subst_mul, subst_compProdGLOrder_local, subst_cellProdGLOrder, subst_pairT]
    ipra_scope m sh Δ shifting [Q, c, x]
    have hsplit : Δ ⊢[PRAAx]
        ap2 (prodF (compGLBody (lexCellWidth A))) (succ m * c') (pairT Q' (pairT c' x')) ≐
        ap2 (prodF (compGLBody (lexCellWidth A))) (m * c') (pairT Q' (pairT c' x')) *
          ap2 (prodF (offB (compGLBody (lexCellWidth A)))) c' (pairT (m * c') (pairT Q' (pairT c' x'))) :=
      prod_split_of_eq (compGLBody (lexCellWidth A)) (succ_mul_eq_mul_add m c')
    have htail : Δ ⊢[PRAAx]
        ap2 (prodF (offB (compGLBody (lexCellWidth A)))) c' (pairT (m * c') (pairT Q' (pairT c' x'))) ≐
          compProdGLOrder A Q' c' (pairT m x') := by
      unfold compProdGLOrder
      refine prod_congr_bounded (offB (compGLBody (lexCellWidth A))) (compGLBody A)
        (pairT (m * c') (pairT Q' (pairT c' x'))) (pairT Q' (pairT m x')) c' ?_
      ipra_enter [hj] with [hc] using [subst_lt, subst_inst2, subst_pairT, PTm.subst_mul]
      let j : PTm (n + 2) := var 0
      let m'' := Syn.shift m; let Q'' := Syn.shift Q'; let c'' := Syn.shift c'; let x'' := Syn.shift x'
      have hcell : _ ⊢[PRAAx]
          inst2 (lexCellWidth A) (m'' * c'' + j) (pairT c'' x'') ≐ cellVal A m'' j x'' :=
        (lexCellWidth_at A (m'' * c'' + j) c'' x'').eqTrans
          (congrInst2 A (rem_mul_add_lt hc hj)
            (congrPairT (quo_mul_add_lt hc hj) (.eqRefl x'')))
      exact (inst2_offB_pair (compGLBody (lexCellWidth A)) j (m'' * c'') (pairT Q'' (pairT c'' x''))).eqTrans
        ((compGLBody_at (lexCellWidth A) Q'' (pairT c'' x'') (m'' * c'' + j)).eqTrans
          ((glOrder_congr_dim hcell).eqTrans
            (compGLBody_at A Q'' (pairT m'' x'') j).eqSymm))
    have hrow : Δ ⊢[PRAAx] cellProdGLOrder A Q' (succ m) c' x' ≐
        cellProdGLOrder A Q' m c' x' * compProdGLOrder A Q' c' (pairT m x') := by
      unfold cellProdGLOrder
      exact (prod_succ (rowProdGLBody A) m (pairT Q' (pairT c' x'))).eqTrans
        (congrMul (.eqRefl _) (rowProdGLBody_at A Q' c' x' m))
    exact hsplit.eqTrans ((congrMul ih htail).eqTrans hrow.eqSymm)

/-- Helper: sum over `i` full rows of masked cells with `rem a c < m` equals `totalByCols A i m x`. -/
private theorem maskedPrefix_eq_totalByCols (A : PTm 2) {c m : PTm n} (i x : PTm n)
    (hc : Γ ⊢[PRAAx] le one c) (hm : Γ ⊢[PRAAx] le m c) :
    Γ ⊢[PRAAx]
      ap2 (sumF (eqb (monus (succ (rem (var 0) (fstT (fstT (var 1))))) (sndT (fstT (var 1)))) zero *
        inst2 (lexCellWidth A) (var 0) (pairT (fstT (fstT (var 1))) (sndT (var 1)))))
        (i * c) (pairT (pairT c m) x) ≐
      totalByCols A i m x := by
  let body : PTm 2 :=
    eqb (monus (succ (rem (var 0) (fstT (fstT (var 1))))) (sndT (fstT (var 1)))) zero *
      inst2 (lexCellWidth A) (var 0) (pairT (fstT (fstT (var 1))) (sndT (var 1)))
  have hbody_at : ∀ {k : ℕ} {Δ : List (Fm PTm k)} (a c₁ m₁ x₁ : PTm k),
      Δ ⊢[PRAAx] inst2 body a (pairT (pairT c₁ m₁) x₁) ≐
        eqb (monus (succ (rem a c₁)) m₁) zero * cellVal A (quo a c₁) (rem a c₁) x₁ := by
    intro k Δ a c₁ m₁ x₁
    have hEq : inst2 body a (pairT (pairT c₁ m₁) x₁) =
        eqb (monus (succ (rem a (fstT (fstT (pairT (pairT c₁ m₁) x₁)))))
              (sndT (fstT (pairT (pairT c₁ m₁) x₁)))) zero *
          inst2 (lexCellWidth A) a
            (pairT (fstT (fstT (pairT (pairT c₁ m₁) x₁))) (sndT (pairT (pairT c₁ m₁) x₁))) := by
      rw [inst2_unfold]
      simp only [body, PTm.subst_mul, subst_eqb, PTm.subst_monus, ConciseIPRA.PTm.subst_succ,
        ConciseIPRA.PTm.subst_zero, subst_rem_local, subst_inst2, subst_pairT,
        subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hEq]
    have hc1 : Δ ⊢[PRAAx] fstT (fstT (pairT (pairT c₁ m₁) x₁)) ≐ c₁ :=
      (fst_congr (fst_pair (pairT c₁ m₁) x₁)).eqTrans (fst_pair c₁ m₁)
    have hm1 : Δ ⊢[PRAAx] sndT (fstT (pairT (pairT c₁ m₁) x₁)) ≐ m₁ :=
      (snd_congr (fst_pair (pairT c₁ m₁) x₁)).eqTrans (snd_pair c₁ m₁)
    have hx1 : Δ ⊢[PRAAx] sndT (pairT (pairT c₁ m₁) x₁) ≐ x₁ := snd_pair (pairT c₁ m₁) x₁
    have hbit : Δ ⊢[PRAAx]
        eqb (monus (succ (rem a (fstT (fstT (pairT (pairT c₁ m₁) x₁)))))
              (sndT (fstT (pairT (pairT c₁ m₁) x₁)))) zero ≐
        eqb (monus (succ (rem a c₁)) m₁) zero := by
      ipra_rw [hc1, hm1] using [subst_eqb, PTm.subst_monus, ConciseIPRA.PTm.subst_succ,
        ConciseIPRA.PTm.subst_zero, subst_rem_local]
    have hval : Δ ⊢[PRAAx]
        inst2 (lexCellWidth A) a
          (pairT (fstT (fstT (pairT (pairT c₁ m₁) x₁))) (sndT (pairT (pairT c₁ m₁) x₁))) ≐
        cellVal A (quo a c₁) (rem a c₁) x₁ :=
      (congrInst2 (lexCellWidth A) (.eqRefl a) (congrPairT hc1 hx1)).eqTrans
        (lexCellWidth_at A a c₁ x₁)
    exact congrMul hbit hval
  change Γ ⊢[PRAAx] ap2 (sumF body) (i * c) (pairT (pairT c m) x) ≐ totalByCols A i m x
  ipra_induct i using [PTm.subst_mul, subst_ap2, subst_totalByCols_local, subst_pairT]
  · have hR : Γ ⊢[PRAAx] totalByCols A zero m x ≐ zero := by
      unfold totalByCols
      refine sum_zero_of_bounded (colSumBody A) (pairT zero x) m ?_
      ipra_enter [_hj] using [subst_lt, subst_inst2, subst_pairT]
      exact (colSumBody_at A (var 0) zero (Syn.shift x)).eqTrans (sum_zero (transposeCell A) _)
    exact (congrAp2 (sumF body) (zero_mul c) (.eqRefl _)).eqTrans ((sum_zero body _).eqTrans hR.eqSymm)
  · ipra_step [ih] with [hc, hm] using [PTm.subst_mul, subst_ap2, subst_totalByCols_local, subst_pairT]
    ipra_scope r sh Δ shifting [c, m, x]
    have hsplit : Δ ⊢[PRAAx] ap2 (sumF body) (succ r * c') (pairT (pairT c' m') x') ≐
        ap2 (sumF body) (r * c') (pairT (pairT c' m') x') +
          ap2 (sumF (offB body)) c' (pairT (r * c') (pairT (pairT c' m') x')) :=
      sum_split_of_eq body (succ_mul_eq_mul_add r c')
    have htail_split : Δ ⊢[PRAAx]
        ap2 (sumF (offB body)) c' (pairT (r * c') (pairT (pairT c' m') x')) ≐
        ap2 (sumF (offB body)) m' (pairT (r * c') (pairT (pairT c' m') x')) +
          ap2 (sumF (offB (offB body))) (monus c' m') (pairT m' (pairT (r * c') (pairT (pairT c' m') x'))) :=
      sum_split_of_eq (offB body) (eq_add_of_le hm)
    have htail_low : Δ ⊢[PRAAx]
        ap2 (sumF (offB body)) m' (pairT (r * c') (pairT (pairT c' m') x')) ≐ rowSum A m' r x' := by
      unfold rowSum vecSum
      refine sum_congr_bounded (offB body) A (pairT (r * c') (pairT (pairT c' m') x')) (pairT r x') m' ?_
      ipra_enter [hl] with [hc, hm] using [subst_lt, subst_inst2, subst_pairT, PTm.subst_mul]
      let l : PTm (n + 2) := var 0
      let r'' := Syn.shift r; let c'' := Syn.shift c'; let m'' := Syn.shift m'; let x'' := Syn.shift x'
      have hlc : _ ⊢[PRAAx] lt l c'' := lt_of_lt_of_le hl hm
      have hq := quo_mul_add_lt (i := r'') hc hlc
      have hr := rem_mul_add_lt (i := r'') hc hlc
      have hbit : _ ⊢[PRAAx] eqb (monus (succ (rem (r'' * c'' + l) c'')) m'') zero ≐ one :=
        eqb_monus_zero_eq_one_iff.mpr (le_congr (congrSucc hr.eqSymm) (.eqRefl m'') hl)
      exact (inst2_offB_pair body l (r'' * c'') (pairT (pairT c'' m'') x'')).eqTrans
        ((hbody_at (r'' * c'' + l) c'' m'' x'').eqTrans
          ((congrMul hbit (congrInst2 A hr (congrPairT hq (.eqRefl x'')))).eqTrans
            (one_mul _)))
    have htail_hi : Δ ⊢[PRAAx]
        ap2 (sumF (offB (offB body))) (monus c' m') (pairT m' (pairT (r * c') (pairT (pairT c' m') x'))) ≐ zero := by
      refine sum_zero_of_bounded (offB (offB body)) (pairT m' (pairT (r * c') (pairT (pairT c' m') x'))) (monus c' m') ?_
      ipra_enter [hd] with [hc, hm] using [subst_lt, subst_inst2, subst_pairT, PTm.subst_mul, PTm.subst_monus]
      let d : PTm (n + 2) := var 0
      let r'' := Syn.shift r; let c'' := Syn.shift c'; let m'' := Syn.shift m'; let x'' := Syn.shift x'
      have hlc : _ ⊢[PRAAx] lt (m'' + d) c'' :=
        lt_congr (.eqRefl _) (eq_add_of_le hm).eqSymm (LeanProofs.IPRA.Order.add_lt_add_left m'' hd)
      have hr := rem_mul_add_lt (i := r'') hc hlc
      have hbit : _ ⊢[PRAAx] eqb (monus (succ (rem (r'' * c'' + (m'' + d)) c'')) m'') zero ≐ zero :=
        eqb_monus_zero_eq_zero_iff.mpr
          (lt_congr (.eqRefl m'') (congrSucc hr).eqSymm
            (lt_of_le_of_lt (le_add_right m'' d) (lt_succ_self (m'' + d))))
      exact (inst2_offB_pair (offB body) d m'' (pairT (r'' * c'') (pairT (pairT c'' m'') x''))).eqTrans
        ((inst2_offB_pair body (m'' + d) (r'' * c'') (pairT (pairT c'' m'') x'')).eqTrans
          ((hbody_at (r'' * c'' + (m'' + d)) c'' m'' x'').eqTrans
            (mul_eq_zero_of_left hbit)))
    have htail : Δ ⊢[PRAAx] ap2 (sumF (offB body)) c' (pairT (r * c') (pairT (pairT c' m') x')) ≐ rowSum A m' r x' :=
      htail_split.eqTrans ((congrAdd htail_low htail_hi).eqTrans (add_zero _))
    have htbc : Δ ⊢[PRAAx] totalByCols A (succ r) m' x' ≐ totalByCols A r m' x' + rowSum A m' r x' := by
      unfold totalByCols rowSum vecSum
      refine sum_add_eq (colSumBody A) A (colSumBody A)
        (pairT r x') (pairT r x') (pairT (succ r) x') m' ?_
      ipra_enter [_hl] using [subst_lt, subst_inst2, subst_pairT, ConciseIPRA.PTm.subst_succ]
      let l : PTm (n + 2) := var 0
      let r'' := Syn.shift r; let x'' := Syn.shift x'
      exact (colSumBody_at A l (succ r'') x'').eqTrans
        ((colSum_succ_eq A r'' l x'').eqTrans
          (congrAdd (colSumBody_at A l r'' x'').eqSymm (.eqRefl _)))
    exact hsplit.eqTrans ((congrAdd ih htail).eqTrans htbc.eqSymm)

/-- 8. Free rows above column block `i * c + j` equal `rowSum + (colSum + totalByCols)`. -/
theorem maskedColRows_lexDomMask (A : PTm 2) {c i j : PTm n} (x : PTm n)
    (hc : Γ ⊢[PRAAx] le one c) (hj : Γ ⊢[PRAAx] lt j c) :
    Γ ⊢[PRAAx] maskedColRows (lexCellWidth A) lexDomMask (i * c + j) (pairT c x) c ≐
      rowSum A j i x + (colSum A i j x + totalByCols A i j x) := by
  unfold maskedColRows
  let b := i * c + j
  let w := lexCellWidth A
  let px := pairT b (pairT (pairT c x) c)
  have hsplit : Γ ⊢[PRAAx] ap2 (sumF (colMaskRowBody w lexDomMask)) b px ≐
      ap2 (sumF (colMaskRowBody w lexDomMask)) (i * c) px +
        ap2 (sumF (offB (colMaskRowBody w lexDomMask))) j (pairT (i * c) px) :=
    sum_split_of_eq (colMaskRowBody w lexDomMask) (.eqRefl (i * c + j))
  have hrb : Γ ⊢[PRAAx] rem b c ≐ j := rem_mul_add_lt hc hj
  have hprefix : Γ ⊢[PRAAx] ap2 (sumF (colMaskRowBody w lexDomMask)) (i * c) px ≐
      totalByCols A i (succ j) x := by
    let pbody : PTm 2 :=
      eqb (monus (succ (rem (var 0) (fstT (fstT (var 1))))) (sndT (fstT (var 1)))) zero *
        inst2 w (var 0) (pairT (fstT (fstT (var 1))) (sndT (var 1)))
    have hcongr : Γ ⊢[PRAAx]
        ap2 (sumF (colMaskRowBody w lexDomMask)) (i * c) px ≐
        ap2 (sumF pbody) (i * c) (pairT (pairT c (succ j)) x) := by
      refine sum_congr_bounded (colMaskRowBody w lexDomMask) pbody
        px (pairT (pairT c (succ j)) x) (i * c) ?_
      ipra_enter [_ha] with [hrb] using [subst_lt, subst_inst2, subst_pairT, ConciseIPRA.PTm.subst_succ]
      let a : PTm (n + 1) := var 0
      let b' := Syn.shift b; let c' := Syn.shift c; let j' := Syn.shift j; let x' := Syn.shift x
      let Δa := lt a (Syn.subst (fun k => var k.succ) i * Syn.subst (fun k => var k.succ) c) :: Γ.map Fm.shift
      have hmask : Δa ⊢[PRAAx] inst2 lexDomMask (pairT a b') c' ≐
          eqb (monus (succ (rem a c')) (succ j')) zero := by
        have h1 := lexDomMask_at (Γ := Δa) a b' c'
        have h2 : Δa ⊢[PRAAx] monus (rem a c') (rem b' c') ≐ monus (rem a c') j' := by
          ipra_rw [hrb] using [PTm.subst_monus]
        have h3 : Δa ⊢[PRAAx] monus (rem a c') j' ≐ monus (succ (rem a c')) (succ j') :=
          (succ_monus_succ (rem a c') j').eqSymm
        exact h1.eqTrans (eqb_congr_left (h2.eqTrans h3))
      have hR : Δa ⊢[PRAAx] inst2 pbody a (pairT (pairT c' (succ j')) x') ≐
          eqb (monus (succ (rem a c')) (succ j')) zero * inst2 w a (pairT c' x') := by
        have hEq : inst2 pbody a (pairT (pairT c' (succ j')) x') =
            eqb (monus (succ (rem a (fstT (fstT (pairT (pairT c' (succ j')) x')))))
                  (sndT (fstT (pairT (pairT c' (succ j')) x')))) zero *
              inst2 w a (pairT (fstT (fstT (pairT (pairT c' (succ j')) x')))
                (sndT (pairT (pairT c' (succ j')) x'))) := by
          rw [inst2_unfold]
          simp only [pbody, PTm.subst_mul, subst_eqb, PTm.subst_monus, ConciseIPRA.PTm.subst_succ,
            ConciseIPRA.PTm.subst_zero, subst_rem_local, subst_inst2, subst_pairT,
            subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [hEq]
        have hc1 : Δa ⊢[PRAAx] fstT (fstT (pairT (pairT c' (succ j')) x')) ≐ c' :=
          (fst_congr (fst_pair (pairT c' (succ j')) x')).eqTrans (fst_pair c' (succ j'))
        have hm1 : Δa ⊢[PRAAx] sndT (fstT (pairT (pairT c' (succ j')) x')) ≐ succ j' :=
          (snd_congr (fst_pair (pairT c' (succ j')) x')).eqTrans (snd_pair c' (succ j'))
        have hx1 : Δa ⊢[PRAAx] sndT (pairT (pairT c' (succ j')) x') ≐ x' :=
          snd_pair (pairT c' (succ j')) x'
        have hbit : Δa ⊢[PRAAx]
            eqb (monus (succ (rem a (fstT (fstT (pairT (pairT c' (succ j')) x')))))
                  (sndT (fstT (pairT (pairT c' (succ j')) x')))) zero ≐
            eqb (monus (succ (rem a c')) (succ j')) zero := by
          ipra_rw [hc1, hm1] using [subst_eqb, PTm.subst_monus, ConciseIPRA.PTm.subst_succ,
            ConciseIPRA.PTm.subst_zero, subst_rem_local]
        exact congrMul hbit (congrInst2 w (.eqRefl a) (congrPairT hc1 hx1))
      have hpx : Syn.subst (fun k => var k.succ) px = pairT b' (pairT (pairT c' x') c') := by
        dsimp only [px, b', c', x', Syn.shift]
        simp only [subst_pairT]
      rw [hpx]
      exact (colMaskRowBody_at w lexDomMask b' (pairT c' x') c' a).eqTrans
        ((congrMul hmask (.eqRefl _)).eqTrans hR.eqSymm)
    exact hcongr.eqTrans (maskedPrefix_eq_totalByCols A i x hc hj)
  have htail : Γ ⊢[PRAAx]
      ap2 (sumF (offB (colMaskRowBody w lexDomMask))) j (pairT (i * c) px) ≐
        rowSum A j i x := by
    unfold rowSum vecSum
    refine sum_congr_bounded (offB (colMaskRowBody w lexDomMask)) A
      (pairT (i * c) px) (pairT i x) j ?_
    ipra_enter [hl] with [hc, hj, hrb] using [subst_lt, subst_inst2, subst_pairT, PTm.subst_mul]
    let l : PTm (n + 1) := var 0
    let i' := Syn.shift i; let j' := Syn.shift j; let c' := Syn.shift c; let x' := Syn.shift x
    let b' := Syn.shift b
    have hlc : _ ⊢[PRAAx] lt l c' := LeanProofs.IPRA.Order.lt_trans hl hj
    have hq := quo_mul_add_lt (i := i') hc hlc
    have hr := rem_mul_add_lt (i := i') hc hlc
    let Δl := lt l (Syn.subst (fun k => var k.succ) j) :: Γ.map Fm.shift
    have hbit : Δl ⊢[PRAAx] inst2 lexDomMask (pairT (i' * c' + l) b') c' ≐ one := by
      have h1 := lexDomMask_at (Γ := Δl) (i' * c' + l) b' c'
      have hle : Δl ⊢[PRAAx] le (rem (i' * c' + l) c') (rem b' c') :=
        le_congr hr.eqSymm hrb.eqSymm (le_of_lt hl)
      exact h1.eqTrans (eqb_monus_zero_eq_one_iff.mpr hle)
    have hpx : Syn.subst (fun k => var k.succ) px = pairT b' (pairT (pairT c' x') c') := by
      dsimp only [px, b', c', x', Syn.shift]; simp only [subst_pairT]
    rw [hpx]
    exact (inst2_offB_pair (colMaskRowBody w lexDomMask) l (i' * c') (pairT b' (pairT (pairT c' x') c'))).eqTrans
      ((colMaskRowBody_at w lexDomMask b' (pairT c' x') c' (i' * c' + l)).eqTrans
        ((congrMul hbit (lexCellWidth_at A (i' * c' + l) c' x')).eqTrans
          ((one_mul _).eqTrans (congrInst2 A hr (congrPairT hq (.eqRefl x'))))))
  have h1 := hsplit.eqTrans (congrAdd (hprefix.eqTrans (totalByCols_succ_eq A i j x)) htail)
  set P := totalByCols A i j x
  set C := colSum A i j x
  set R := rowSum A j i x
  exact h1.eqTrans ((add_comm (P + C) R).eqTrans (congrAdd (.eqRefl R) (add_comm P C)))

/-- 9. Masked strict-upper block area equals `rowUpperArea + colUpperArea + domUpperArea`. -/
theorem maskedUpperArea_lexDomMask (A : PTm 2) {c : PTm n} (r x : PTm n)
    (hc : Γ ⊢[PRAAx] le one c) :
    Γ ⊢[PRAAx] maskedUpperArea (lexCellWidth A) lexDomMask (r * c) (pairT c x) c ≐
      rowUpperArea A r c x + colUpperArea A r c x + domUpperArea A r c x := by
  let diagSum (k : PTm n) := ap2 (sumF (oB (diagCellBody A))) k (pairT c x)
  have hraw : Γ ⊢[PRAAx] maskedUpperArea (lexCellWidth A) lexDomMask (r * c) (pairT c x) c ≐
      rowUpperArea A r c x + diagSum r + domUpperArea A r c x := by
    dsimp only [diagSum]
    unfold maskedUpperArea rowUpperArea domUpperArea
    ipra_induct r using [PTm.subst_mul, PTm.subst_add, subst_ap2, subst_pairT]
    · exact (congrAp2 (sumF (maskedUpperAreaStep (lexCellWidth A) lexDomMask)) (zero_mul c) (.eqRefl _)).eqTrans
        ((sum_zero _ _).eqTrans
          ((congrAdd (congrAdd (sum_zero _ _) (sum_zero _ _)) (sum_zero _ _)).eqTrans
            ((congrAdd (add_zero zero) (.eqRefl zero)).eqTrans (add_zero zero))).eqSymm)
    · ipra_step [ih] with [hc] using [PTm.subst_mul, PTm.subst_add, subst_ap2, subst_pairT]
      ipra_scope m sh Δ shifting [c, x]
      let param := pairT (pairT c' x') c'
      have hsplit : Δ ⊢[PRAAx]
          ap2 (sumF (maskedUpperAreaStep (lexCellWidth A) lexDomMask)) (succ m * c') param ≐
          ap2 (sumF (maskedUpperAreaStep (lexCellWidth A) lexDomMask)) (m * c') param +
            ap2 (sumF (offB (maskedUpperAreaStep (lexCellWidth A) lexDomMask))) c' (pairT (m * c') param) :=
        sum_split_of_eq _ (succ_mul_eq_mul_add m c')
      let rowG : PTm 2 :=
        rowSum A (var 0) (fstT (var 1)) (sndT (var 1)) * cellVal A (fstT (var 1)) (var 0) (sndT (var 1))
      let diagG : PTm 2 :=
        colSum A (fstT (var 1)) (var 0) (sndT (var 1)) * cellVal A (fstT (var 1)) (var 0) (sndT (var 1))
      let domG : PTm 2 :=
        totalByCols A (fstT (var 1)) (var 0) (sndT (var 1)) * cellVal A (fstT (var 1)) (var 0) (sndT (var 1))
      let sumDG : PTm 2 :=
        (colSum A (fstT (var 1)) (var 0) (sndT (var 1)) +
          totalByCols A (fstT (var 1)) (var 0) (sndT (var 1))) *
          cellVal A (fstT (var 1)) (var 0) (sndT (var 1))
      let mx := pairT m x'
      have htail1 : Δ ⊢[PRAAx]
          ap2 (sumF (offB (maskedUpperAreaStep (lexCellWidth A) lexDomMask))) c' (pairT (m * c') param) ≐
          ap2 (sumF rowG) c' mx + ap2 (sumF sumDG) c' mx := by
        refine sum_add_eq rowG sumDG (offB (maskedUpperAreaStep (lexCellWidth A) lexDomMask))
          mx mx (pairT (m * c') param) c' ?_
        ipra_enter [hj] with [hc] using [subst_lt, subst_inst2, subst_pairT, PTm.subst_mul]
        let j : PTm (n + 2) := var 0
        let m'' := Syn.shift m; let c'' := Syn.shift c'; let x'' := Syn.shift x'
        let px'' := pairT (pairT c'' x'') c''
        let Δj := lt j (Syn.shift c') :: Δ.map Fm.shift
        have hstep : Δj ⊢[PRAAx]
            inst2 (offB (maskedUpperAreaStep (lexCellWidth A) lexDomMask)) j (pairT (m'' * c'') px'') ≐
            maskedColRows (lexCellWidth A) lexDomMask (m'' * c'' + j) (pairT c'' x'') c'' *
              inst2 (lexCellWidth A) (m'' * c'' + j) (pairT c'' x'') :=
          (inst2_offB_pair (maskedUpperAreaStep (lexCellWidth A) lexDomMask) j (m'' * c'') px'').eqTrans
            (maskedUpperAreaStep_at (lexCellWidth A) lexDomMask (pairT c'' x'') c'' (m'' * c'' + j))
        have hrows := maskedColRows_lexDomMask A (i := m'') x'' hc hj
        have hcell := (lexCellWidth_at A (m'' * c'' + j) c'' x'').eqTrans
          (congrInst2 A (rem_mul_add_lt hc hj) (congrPairT (quo_mul_add_lt hc hj) (.eqRefl x'')))
        have hL := hstep.eqTrans ((congrMul hrows hcell).eqTrans (add_mul _ _ _))
        have hf1 : Δj ⊢[PRAAx] inst2 rowG j (pairT m'' x'') ≐
            rowSum A j m'' x'' * cellVal A m'' j x'' := by
          ipra_eval [rowG, subst_rowSum, subst_cellVal]
        have hf2 : Δj ⊢[PRAAx] inst2 sumDG j (pairT m'' x'') ≐
            (colSum A m'' j x'' + totalByCols A m'' j x'') * cellVal A m'' j x'' := by
          ipra_eval [sumDG, subst_colSum, subst_totalByCols_local, subst_cellVal]
        have hmx : Syn.subst (fun k => var k.succ) mx = pairT m'' x'' := by
          dsimp only [mx, m'', x'']
          exact subst_pairT _ m x'
        have hpx : Syn.subst (fun k => var k.succ) param = px'' := by
          dsimp only [param, px'', c'', x'', Syn.shift]
          simp only [subst_pairT]
        rw [hmx, hpx]
        exact hL.eqTrans (congrAdd hf1.eqSymm hf2.eqSymm)
      have htail2 : Δ ⊢[PRAAx] ap2 (sumF sumDG) c' mx ≐
          ap2 (sumF diagG) c' mx + ap2 (sumF domG) c' mx := by
        refine sum_add_eq diagG domG sumDG mx mx mx c' ?_
        ipra_enter [_hj] using [subst_lt, subst_inst2, subst_pairT]
        let j : PTm (n + 2) := var 0
        let m'' := Syn.shift m; let x'' := Syn.shift x'
        let Δj2 := lt j (Syn.subst (fun k => var k.succ) c') :: Δ.map Fm.shift
        have hS : Δj2 ⊢[PRAAx] inst2 sumDG j (pairT m'' x'') ≐
            (colSum A m'' j x'' + totalByCols A m'' j x'') * cellVal A m'' j x'' := by
          ipra_eval [sumDG, subst_colSum, subst_totalByCols_local, subst_cellVal]
        have hD1 : Δj2 ⊢[PRAAx] inst2 diagG j (pairT m'' x'') ≐
            colSum A m'' j x'' * cellVal A m'' j x'' := by
          ipra_eval [diagG, subst_colSum, subst_cellVal]
        have hD2 : Δj2 ⊢[PRAAx] inst2 domG j (pairT m'' x'') ≐
            totalByCols A m'' j x'' * cellVal A m'' j x'' := by
          ipra_eval [domG, subst_totalByCols_local, subst_cellVal]
        have hmx : Syn.subst (fun k => var k.succ) mx = pairT m'' x'' := by
          dsimp only [mx, m'', x'', Syn.shift]; exact subst_pairT _ m x'
        rw [hmx]
        exact hS.eqTrans ((add_mul _ _ _).eqTrans (congrAdd hD1.eqSymm hD2.eqSymm))
      have hR1 : Δ ⊢[PRAAx] ap2 (sumF rowG) c' mx ≐ inst2 (rowUpperBody A) m (pairT c' x') := by
        refine (sum_congr_bounded rowG (vecOffDiagBody A) mx mx c' ?_).eqTrans
          (rowUpperBody_at A m c' x').eqSymm
        ipra_enter [_hj] using [subst_lt, subst_inst2, subst_pairT]
        let j : PTm (n + 2) := var 0
        let m'' := Syn.shift m; let x'' := Syn.shift x'
        let Δj3 := lt j (Syn.subst (fun k => var k.succ) c') :: Δ.map Fm.shift
        have h1 : Δj3 ⊢[PRAAx] inst2 rowG j (pairT m'' x'') ≐
            rowSum A j m'' x'' * cellVal A m'' j x'' := by
          ipra_eval [rowG, subst_rowSum, subst_cellVal]
        have hmx : Syn.subst (fun k => var k.succ) mx = pairT m'' x'' := by
          dsimp only [mx, m'', x'', Syn.shift]; exact subst_pairT _ m x'
        rw [hmx]
        exact h1.eqTrans (vecOffDiagBody_at A j (pairT m'' x'')).eqSymm
      have hR2 : Δ ⊢[PRAAx] ap2 (sumF diagG) c' mx ≐ inst2 (oB (diagCellBody A)) m (pairT c' x') := by
        refine (sum_congr_bounded diagG (rowB (diagCellBody A)) mx mx c' ?_).eqTrans
          (oB_at (diagCellBody A) m c' x').eqSymm
        ipra_enter [_hj] using [subst_lt, subst_inst2, subst_pairT]
        let j : PTm (n + 2) := var 0
        let m'' := Syn.shift m; let x'' := Syn.shift x'
        let Δj4 := lt j (Syn.subst (fun k => var k.succ) c') :: Δ.map Fm.shift
        have h1 : Δj4 ⊢[PRAAx] inst2 diagG j (pairT m'' x'') ≐
            colSum A m'' j x'' * cellVal A m'' j x'' := by
          ipra_eval [diagG, subst_colSum, subst_cellVal]
        have hmx : Syn.subst (fun k => var k.succ) mx = pairT m'' x'' := by
          dsimp only [mx, m'', x'', Syn.shift]; exact subst_pairT _ m x'
        rw [hmx]
        exact h1.eqTrans ((diagCellBody_at A m'' j x'').eqSymm.eqTrans
          (Fubini.row_pt (diagCellBody A) m'' j x'').eqSymm)
      have hR3 : Δ ⊢[PRAAx] ap2 (sumF domG) c' mx ≐ inst2 (oB (domCellBody A)) m (pairT c' x') := by
        refine (sum_congr_bounded domG (rowB (domCellBody A)) mx mx c' ?_).eqTrans
          (oB_at (domCellBody A) m c' x').eqSymm
        ipra_enter [_hj] using [subst_lt, subst_inst2, subst_pairT]
        let j : PTm (n + 2) := var 0
        let m'' := Syn.shift m; let x'' := Syn.shift x'
        let Δj5 := lt j (Syn.subst (fun k => var k.succ) c') :: Δ.map Fm.shift
        have h1 : Δj5 ⊢[PRAAx] inst2 domG j (pairT m'' x'') ≐
            totalByCols A m'' j x'' * cellVal A m'' j x'' := by
          ipra_eval [domG, subst_totalByCols_local, subst_cellVal]
        have hmx : Syn.subst (fun k => var k.succ) mx = pairT m'' x'' := by
          dsimp only [mx, m'', x'', Syn.shift]; exact subst_pairT _ m x'
        rw [hmx]
        exact h1.eqTrans ((domCellBody_at A m'' j x'').eqSymm.eqTrans
          (Fubini.row_pt (domCellBody A) m'' j x'').eqSymm)
      have htail : Δ ⊢[PRAAx]
          ap2 (sumF (offB (maskedUpperAreaStep (lexCellWidth A) lexDomMask))) c' (pairT (m * c') param) ≐
          inst2 (rowUpperBody A) m (pairT c' x') + inst2 (oB (diagCellBody A)) m (pairT c' x') +
            inst2 (oB (domCellBody A)) m (pairT c' x') :=
        htail1.eqTrans ((congrAdd hR1 (htail2.eqTrans (congrAdd hR2 hR3))).eqTrans
          (add_assoc _ _ _).eqSymm)
      have hS1 := sum_succ (Γ := Δ) (rowUpperBody A) m (pairT c' x')
      have hS2 := sum_succ (Γ := Δ) (oB (diagCellBody A)) m (pairT c' x')
      have hS3 := sum_succ (Γ := Δ) (oB (domCellBody A)) m (pairT c' x')
      set a1 := ap2 (sumF (rowUpperBody A)) m (pairT c' x')
      set a2 := ap2 (sumF (oB (diagCellBody A))) m (pairT c' x')
      set a3 := ap2 (sumF (oB (domCellBody A))) m (pairT c' x')
      set b1 := inst2 (rowUpperBody A) m (pairT c' x')
      set b2 := inst2 (oB (diagCellBody A)) m (pairT c' x')
      set b3 := inst2 (oB (domCellBody A)) m (pairT c' x')
      have hrearr : Δ ⊢[PRAAx]
          (a1 + a2 + a3) + (b1 + b2 + b3) ≐ (a1 + b1) + (a2 + b2) + (a3 + b3) := by
        have h1 : Δ ⊢[PRAAx] (a1 + a2 + a3) + (b1 + b2 + b3) ≐
            ((a1 + a2) + (b1 + b2)) + (a3 + b3) :=
          (add_assoc (a1 + a2) a3 (b1 + b2 + b3)).eqTrans
            ((congrAdd (.eqRefl (a1 + a2))
              ((add_assoc a3 (b1 + b2) b3).eqSymm.eqTrans
                ((congrAdd (add_comm a3 (b1 + b2)) (.eqRefl b3)).eqTrans
                  (add_assoc (b1 + b2) a3 b3)))).eqTrans
              (add_assoc (a1 + a2) (b1 + b2) (a3 + b3)).eqSymm)
        have h2 : Δ ⊢[PRAAx] (a1 + a2) + (b1 + b2) ≐ (a1 + b1) + (a2 + b2) :=
          (add_assoc a1 a2 (b1 + b2)).eqTrans
            ((congrAdd (.eqRefl a1)
              ((add_assoc a2 b1 b2).eqSymm.eqTrans
                ((congrAdd (add_comm a2 b1) (.eqRefl b2)).eqTrans
                  (add_assoc b1 a2 b2)))).eqTrans
              (add_assoc a1 b1 (a2 + b2)).eqSymm)
        exact h1.eqTrans (congrAdd h2 (.eqRefl (a3 + b3)))
      exact hsplit.eqTrans ((congrAdd ih htail).eqTrans
        (hrearr.eqTrans (congrAdd (congrAdd hS1.eqSymm hS2.eqSymm) hS3.eqSymm)))
  exact hraw.eqTrans (congrAdd (congrAdd (.eqRefl _) (diag_sum_eq_colUpperArea_local A r c x)) (.eqRefl _))

/-- 10. Masked block-upper-triangular `GL` cardinality matches `Combinatorics.TwoFlagStabilizer.twoFlagStabOrder`. -/
theorem maskedBlockUpper_twoFlag_card (A : PTm 2) {p r c : PTm n} (x : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hc : Γ ⊢[PRAAx] le one c) :
    Γ ⊢[PRAAx]
      rank (maskedBlockUpperGLInd (lexCellWidth A) lexDomMask)
        (size p (totalByRows A r c x) (totalByRows A r c x))
        (mbuData p (r * c) (pairT c x) c) ≐
      twoFlagStabOrder A p r c x := by
  have hsum := compSum_lexCellWidth_row A r x hc
  have hsz := size_congr_sq (p := p) hsum
  have hcard := maskedBlockUpper_gl_card (lexCellWidth A) lexDomMask
    (p := p) (k := r * c) (x := pairT c x) (zM := c) hp (lexDomMask_isBool (r * c) c)
  have harea := maskedUpperArea_lexDomMask A r x hc
  have hprod := compProdGLOrder_lexCellWidth A (Q := p) r x hc
  exact (congrAp2 (sumF (sgB (maskedBlockUpperGLInd (lexCellWidth A) lexDomMask)))
    hsz.eqSymm (.eqRefl _)).eqTrans
    (hcard.eqTrans (congrMul (congrAp2 powF harea (.eqRefl p)) hprod))

/-! ## Section 3 — Conjugation transport on `GL_N(𝔽_p)` -/

/-- Packed parameter tuple `⟨⟨p, N⟩, ⟨P, L⟩⟩` for conjugation encoding/decoding. -/
def conjIndData (p N P L : PTm n) : PTm n :=
  pairT (pairT p N) (pairT P L)

ipra_subst conjIndData

/-- Encoder `A ↦ conjugate p N L P A` with parameter `⟨⟨p, N⟩, ⟨P, L⟩⟩`. -/
def conjEncBody : PTm 2 :=
  let a := var 1
  conjugate (fstT (fstT a)) (sndT (fstT a)) (sndT (sndT a)) (fstT (sndT a)) (var 0)

/-- Decoder `B ↦ conjugate p N P L B` with parameter `⟨⟨p, N⟩, ⟨P, L⟩⟩`. -/
def conjDecBody : PTm 2 :=
  let a := var 1
  conjugate (fstT (fstT a)) (sndT (fstT a)) (fstT (sndT a)) (sndT (sndT a)) (var 0)

/-- Pulled-back indicator `A ↦ K(conjugate p N L P A, z)` with parameter `⟨⟨⟨p, N⟩, ⟨P, L⟩⟩, z⟩`. -/
def conjInd (K : PTm 2) : PTm 2 :=
  inst2 K (inst2 conjEncBody (var 0) (fstT (var 1))) (sndT (var 1))

private theorem conjEncBody_at (p N P L A : PTm n) :
    Γ ⊢[PRAAx] inst2 conjEncBody A (conjIndData p N P L) ≐
      conjugate p N L P A := by
  ipra_eval [conjEncBody, conjIndData, subst_conjugate]

private theorem conjDecBody_at (p N P L B : PTm n) :
    Γ ⊢[PRAAx] inst2 conjDecBody B (conjIndData p N P L) ≐
      conjugate p N P L B := by
  ipra_eval [conjDecBody, conjIndData, subst_conjugate]

private theorem conjInd_at (K : PTm 2) (p N P L z A : PTm n) :
    Γ ⊢[PRAAx] inst2 (conjInd K) A (pairT (conjIndData p N P L) z) ≐
      inst2 K (conjugate p N L P A) z := by
  have hEq : inst2 (conjInd K) A (pairT (conjIndData p N P L) z) =
      inst2 K (inst2 conjEncBody A (fstT (pairT (conjIndData p N P L) z)))
        (sndT (pairT (conjIndData p N P L) z)) := by
    rw [inst2_unfold]
    simp only [conjInd, subst_inst2, subst_fstT, subst_sndT, Syn.subst_var,
      Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hEq]
  have h1 : Γ ⊢[PRAAx] inst2 conjEncBody A (fstT (pairT (conjIndData p N P L) z)) ≐
      conjugate p N L P A :=
    (congrInst2 conjEncBody (.eqRefl A) (fst_pair _ _)).eqTrans (conjEncBody_at p N P L A)
  exact congrInst2 K h1 (snd_pair _ _)

/-- 11. Conjugation by a basis change is multiplicative on `M_N(𝔽_p)`. -/
theorem conjugate_mul_compat {p N P L A B : PTm n}
    (hp : Γ ⊢[PRAAx] le two p) (hbc : Γ ⊢[PRAAx] basisChange p N P L)
    (_hA : Γ ⊢[PRAAx] lt A (size p N N)) (hB : Γ ⊢[PRAAx] lt B (size p N N)) :
    Γ ⊢[PRAAx] conjugate p N L P (mul p N N N A B) ≐
      mul p N N N (conjugate p N L P A) (conjugate p N L P B) := by
  have h1 := le_trans Common.one_le_two hp
  have hPL := basisChange_reverse hp hbc
  have h1s : Γ ⊢[PRAAx] mul p N N N (conjugate p N L P A) (mul p N N N L B) ≐
      mul p N N N (mul p N N N L A) B := by
    have ha := LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.mul_assoc
      N N N N (mul p N N N L A) P (mul p N N N L B) h1
    have hb := LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.mul_assoc
      N N N N P L B h1
    have hPLB : Γ ⊢[PRAAx] mul p N N N P (mul p N N N L B) ≐ B :=
      hb.eqSymm.eqTrans ((mul_eq _ _ _ _ hPL (.eqRefl B)).eqTrans (unit_mul hp hB))
    exact ha.eqTrans (mul_eq _ _ _ _ (.eqRefl _) hPLB)
  have hassoc1 := LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.mul_assoc
    N N N N (conjugate p N L P A) (mul p N N N L B) P h1
  have hassoc2 := LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.mul_assoc
    N N N N L A B h1
  exact (mul_eq _ _ _ _ hassoc2.eqSymm (.eqRefl P)).eqTrans
    ((mul_eq _ _ _ _ h1s.eqSymm (.eqRefl P)).eqTrans hassoc1)

/-- 12. Conjugation commutes with `frameInverse` on `GL_N(𝔽_p)`. -/
theorem conjugate_frameInverse {p N P L A : PTm n}
    (hp : Γ ⊢[PRAAx] le two p) (hbc : Γ ⊢[PRAAx] basisChange p N P L)
    (hA : Γ ⊢[PRAAx] isGL p N A) :
    Γ ⊢[PRAAx] conjugate p N L P (frameInverse p N N A) ≐
      frameInverse p N N (conjugate p N L P A) := by
  have h1 := le_trans Common.one_le_two hp
  have hAinv := frameInverse_spec hA.andE₂
  have hconjA := (isGL_conjugate_iff hp hbc hA.andE₁).mpr hA
  have hconjInv := frameInverse_spec hconjA.andE₂
  have hprod : Γ ⊢[PRAAx]
      mul p N N N (conjugate p N L P (frameInverse p N N A)) (conjugate p N L P A) ≐
        unit p N := by
    have hmul := conjugate_mul_compat hp hbc hAinv.andE₁ hA.andE₁
    have hcu : Γ ⊢[PRAAx] conjugate p N L P (unit p N) ≐ unit p N :=
      (mul_eq _ _ _ _ (mul_unit hp hbc.andE₂.andE₁) (.eqRefl P)).eqTrans hbc.andE₂.andE₂
    exact hmul.eqSymm.eqTrans
      ((mul_eq _ _ _ _ (mul_eq _ _ _ _ (.eqRefl L) hAinv.andE₂) (.eqRefl P)).eqTrans hcu)
  have hrev := reverse_inverse hp (conjugate_lt N L P A h1) hconjInv.andE₂
  have hassoc := LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.mul_assoc
    N N N N (conjugate p N L P (frameInverse p N N A))
    (conjugate p N L P A) (frameInverse p N N (conjugate p N L P A)) h1
  exact (mul_unit hp (conjugate_lt N L P _ h1)).eqSymm.eqTrans
    ((mul_eq _ _ _ _ (.eqRefl _) hrev.eqSymm).eqTrans
      (hassoc.eqSymm.eqTrans ((mul_eq _ _ _ _ hprod (.eqRefl _)).eqTrans
        (unit_mul hp hconjInv.andE₁))))

/-- 13. Similarity conjugation preserves the filtered cardinality `rank` of any indicator. -/
theorem rank_conjInd_eq (K : PTm 2) {p N P L z : PTm n}
    (hp : Γ ⊢[PRAAx] le two p) (hbc : Γ ⊢[PRAAx] basisChange p N P L) :
    Γ ⊢[PRAAx] rank (conjInd K) (size p N N) (pairT (conjIndData p N P L) z) ≐
      rank K (size p N N) z := by
  have h1 := le_trans Common.one_le_two hp
  have hLP := hbc.andE₂.andE₂
  have hPL := basisChange_reverse hp hbc
  have hf : Γ ⊢[PRAAx] retractsVia (conjInd K) K conjEncBody conjDecBody
      (size p N N) (size p N N)
      (pairT (conjIndData p N P L) z) z
      (conjIndData p N P L) (conjIndData p N P L) := by
    unfold retractsVia
    ipra_enter [hA, hK] with [h1, hp, hPL] using
      [subst_lt, subst_inst2, subst_pairT, subst_conjIndData, subst_size]
    let A : PTm (n + 1) := var 0
    let p' := Syn.subst (fun k => var k.succ) p; let N' := Syn.subst (fun k => var k.succ) N
    let P' := Syn.subst (fun k => var k.succ) P; let L' := Syn.subst (fun k => var k.succ) L
    let z' := Syn.subst (fun k => var k.succ) z
    let ΔA := neg (inst2 (conjInd K) A (pairT (conjIndData p' N' P' L') z') ≐ zero) :: lt A (size p' N' N') :: Γ.map Fm.shift
    have hE : ΔA ⊢[PRAAx] inst2 conjEncBody A (conjIndData p' N' P' L') ≐ conjugate p' N' L' P' A :=
      conjEncBody_at p' N' P' L' A
    have hB : ΔA ⊢[PRAAx] lt (inst2 conjEncBody A (conjIndData p' N' P' L')) (size p' N' N') :=
      lt_congr hE.eqSymm (.eqRefl _) (conjugate_lt (p := p') N' L' P' A h1)
    have hKB : ΔA ⊢[PRAAx] neg (inst2 K (inst2 conjEncBody A (conjIndData p' N' P' L')) z' ≐ zero) := by
      have heq : ΔA ⊢[PRAAx] inst2 K (inst2 conjEncBody A (conjIndData p' N' P' L')) z' ≐
          inst2 (conjInd K) A (pairT (conjIndData p' N' P' L') z') :=
        (congrInst2 K hE (.eqRefl z')).eqTrans (conjInd_at K p' N' P' L' z' A).eqSymm
      exact .impI (hK.wk.impE (heq.wk.eqSymm.eqTrans Prf.hyp0))
    have hD : ΔA ⊢[PRAAx] inst2 conjDecBody (inst2 conjEncBody A (conjIndData p' N' P' L'))
        (conjIndData p' N' P' L') ≐ A :=
      (congrInst2 conjDecBody hE (.eqRefl _)).eqTrans
        ((conjDecBody_at p' N' P' L' (conjugate p' N' L' P' A)).eqTrans
          (conjugate_inverse hp hPL hA))
    exact .andI hB (.andI hKB hD)
  have hg : Γ ⊢[PRAAx] retractsVia K (conjInd K) conjDecBody conjEncBody
      (size p N N) (size p N N)
      z (pairT (conjIndData p N P L) z)
      (conjIndData p N P L) (conjIndData p N P L) := by
    unfold retractsVia
    ipra_enter [hB, hK] with [h1, hp, hLP] using
      [subst_lt, subst_inst2, subst_pairT, subst_conjIndData, subst_size]
    let B : PTm (n + 1) := var 0
    let p' := Syn.subst (fun k => var k.succ) p; let N' := Syn.subst (fun k => var k.succ) N
    let P' := Syn.subst (fun k => var k.succ) P; let L' := Syn.subst (fun k => var k.succ) L
    let z' := Syn.subst (fun k => var k.succ) z
    let ΔB := neg (inst2 K B z' ≐ zero) :: lt B (size p' N' N') :: Γ.map Fm.shift
    have hD : ΔB ⊢[PRAAx] inst2 conjDecBody B (conjIndData p' N' P' L') ≐ conjugate p' N' P' L' B :=
      conjDecBody_at p' N' P' L' B
    have hA : ΔB ⊢[PRAAx] lt (inst2 conjDecBody B (conjIndData p' N' P' L')) (size p' N' N') :=
      lt_congr hD.eqSymm (.eqRefl _) (conjugate_lt (p := p') N' P' L' B h1)
    have hback := conjugate_inverse hp hLP hB
    have hKA : ΔB ⊢[PRAAx] neg (inst2 (conjInd K) (inst2 conjDecBody B (conjIndData p' N' P' L'))
        (pairT (conjIndData p' N' P' L') z') ≐ zero) := by
      have hcD : ΔB ⊢[PRAAx]
          conjugate p' N' L' P' (inst2 conjDecBody B (conjIndData p' N' P' L')) ≐
          conjugate p' N' L' P' (conjugate p' N' P' L' B) := by
        ipra_rw [hD] using [subst_conjugate]
      have heq2 : ΔB ⊢[PRAAx]
          inst2 (conjInd K) (inst2 conjDecBody B (conjIndData p' N' P' L'))
            (pairT (conjIndData p' N' P' L') z') ≐ inst2 K B z' :=
        (conjInd_at K p' N' P' L' z' _).eqTrans (congrInst2 K (hcD.eqTrans hback) (.eqRefl z'))
      exact .impI (hK.wk.impE (heq2.wk.eqSymm.eqTrans Prf.hyp0))
    have hE : ΔB ⊢[PRAAx] inst2 conjEncBody (inst2 conjDecBody B (conjIndData p' N' P' L'))
        (conjIndData p' N' P' L') ≐ B :=
      (congrInst2 conjEncBody hD (.eqRefl _)).eqTrans
        ((conjEncBody_at p' N' P' L' (conjugate p' N' P' L' B)).eqTrans hback)
    exact .andI hA (.andI hKA hE)
  exact rank_eq_via hf hg

/-! ## Section 4 — Concrete two-flag joint stabilizer reflection, cardinality & inversion -/

/-- Packed parameter tuple `⟨⟨⟨p, N⟩, ⟨r, s⟩⟩, ⟨zF, zG⟩⟩` for the concrete two-flag joint stabilizer. -/
def twoFlagJointStabData (p N r s zF zG : PTm n) : PTm n :=
  pairT (pairT (pairT p N) (pairT r s)) (pairT zF zG)

ipra_subst twoFlagJointStabData

/-- Indicator for matrices in `GL_N(𝔽_p)` whose `twoFlagBasis`-conjugate is masked block-upper-triangular
for the lex-flattened cell composition and `lexDomMask`. -/
def twoFlagJointStabInd (F G : PTm 2) : PTm 2 :=
  let a := var 1
  let p := fstT (fstT (fstT a))
  let N := sndT (fstT (fstT a))
  let r := fstT (sndT (fstT a))
  let s := sndT (sndT (fstT a))
  let zF := fstT (sndT a)
  let zG := sndT (sndT a)
  let P := twoFlagBasis F G p N r s zF zG
  let L := twoFlagBasisInv F G p N r s zF zG
  let w := lexCellWidth (cellDimBody (twoFlagDimTable F G))
  let x := pairT s (twoFlagData p N zF zG)
  let B := conjugate p N L P (var 0)
  frameTest p N N (var 0) * inst2 (maskedBlockUpperInd w lexDomMask) B (mbuData p (r * s) x s)

private theorem twoFlagJointStabInd_at (F G : PTm 2) (p N r s zF zG A : PTm n) :
    let P := twoFlagBasis F G p N r s zF zG
    let L := twoFlagBasisInv F G p N r s zF zG
    let w := lexCellWidth (cellDimBody (twoFlagDimTable F G))
    let x := pairT s (twoFlagData p N zF zG)
    Γ ⊢[PRAAx] inst2 (twoFlagJointStabInd F G) A (twoFlagJointStabData p N r s zF zG) ≐
      frameTest p N N A *
        inst2 (maskedBlockUpperInd w lexDomMask) (conjugate p N L P A) (mbuData p (r * s) x s) := by
  intro P L w x
  have hEq : inst2 (twoFlagJointStabInd F G) A (twoFlagJointStabData p N r s zF zG) =
      frameTest (fstT (fstT (fstT (twoFlagJointStabData p N r s zF zG))))
        (sndT (fstT (fstT (twoFlagJointStabData p N r s zF zG))))
        (sndT (fstT (fstT (twoFlagJointStabData p N r s zF zG)))) A *
      inst2 (maskedBlockUpperInd (lexCellWidth (cellDimBody (twoFlagDimTable F G))) lexDomMask)
        (conjugate (fstT (fstT (fstT (twoFlagJointStabData p N r s zF zG))))
          (sndT (fstT (fstT (twoFlagJointStabData p N r s zF zG))))
          (twoFlagBasisInv F G (fstT (fstT (fstT (twoFlagJointStabData p N r s zF zG))))
            (sndT (fstT (fstT (twoFlagJointStabData p N r s zF zG))))
            (fstT (sndT (fstT (twoFlagJointStabData p N r s zF zG))))
            (sndT (sndT (fstT (twoFlagJointStabData p N r s zF zG))))
            (fstT (sndT (twoFlagJointStabData p N r s zF zG)))
            (sndT (sndT (twoFlagJointStabData p N r s zF zG))))
          (twoFlagBasis F G (fstT (fstT (fstT (twoFlagJointStabData p N r s zF zG))))
            (sndT (fstT (fstT (twoFlagJointStabData p N r s zF zG))))
            (fstT (sndT (fstT (twoFlagJointStabData p N r s zF zG))))
            (sndT (sndT (fstT (twoFlagJointStabData p N r s zF zG))))
            (fstT (sndT (twoFlagJointStabData p N r s zF zG)))
            (sndT (sndT (twoFlagJointStabData p N r s zF zG)))) A)
        (mbuData (fstT (fstT (fstT (twoFlagJointStabData p N r s zF zG))))
          (fstT (sndT (fstT (twoFlagJointStabData p N r s zF zG))) *
            sndT (sndT (fstT (twoFlagJointStabData p N r s zF zG))))
          (pairT (sndT (sndT (fstT (twoFlagJointStabData p N r s zF zG))))
            (twoFlagData (fstT (fstT (fstT (twoFlagJointStabData p N r s zF zG))))
              (sndT (fstT (fstT (twoFlagJointStabData p N r s zF zG))))
              (fstT (sndT (twoFlagJointStabData p N r s zF zG)))
              (sndT (sndT (twoFlagJointStabData p N r s zF zG)))))
          (sndT (sndT (fstT (twoFlagJointStabData p N r s zF zG))))) := by
    rw [inst2_unfold]
    simp only [twoFlagJointStabInd, PTm.subst_mul, subst_frameTest, subst_inst2,
      subst_conjugate, subst_mbuData, subst_twoFlagBasis, subst_twoFlagBasisInv,
      subst_twoFlagData, subst_pairT, subst_fstT, subst_sndT, Syn.subst_var,
      Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hEq]
  have h_a : Γ ⊢[PRAAx] fstT (fstT (fstT (twoFlagJointStabData p N r s zF zG))) ≐ p := by
    ipra_eval [twoFlagJointStabData]
  have h_b : Γ ⊢[PRAAx] sndT (fstT (fstT (twoFlagJointStabData p N r s zF zG))) ≐ N := by
    ipra_eval [twoFlagJointStabData]
  have h_r : Γ ⊢[PRAAx] fstT (sndT (fstT (twoFlagJointStabData p N r s zF zG))) ≐ r := by
    ipra_eval [twoFlagJointStabData]
  have h_s : Γ ⊢[PRAAx] sndT (sndT (fstT (twoFlagJointStabData p N r s zF zG))) ≐ s := by
    ipra_eval [twoFlagJointStabData]
  have h_zF : Γ ⊢[PRAAx] fstT (sndT (twoFlagJointStabData p N r s zF zG)) ≐ zF := by
    ipra_eval [twoFlagJointStabData]
  have h_zG : Γ ⊢[PRAAx] sndT (sndT (twoFlagJointStabData p N r s zF zG)) ≐ zG := by
    ipra_eval [twoFlagJointStabData]
  have hft : Γ ⊢[PRAAx] frameTest (fstT (fstT (fstT (twoFlagJointStabData p N r s zF zG))))
      (sndT (fstT (fstT (twoFlagJointStabData p N r s zF zG))))
      (sndT (fstT (fstT (twoFlagJointStabData p N r s zF zG)))) A ≐ frameTest p N N A := by
    ipra_rw [h_a, h_b] using [subst_frameTest]
  have hB : Γ ⊢[PRAAx] conjugate (fstT (fstT (fstT (twoFlagJointStabData p N r s zF zG))))
      (sndT (fstT (fstT (twoFlagJointStabData p N r s zF zG))))
      (twoFlagBasisInv F G (fstT (fstT (fstT (twoFlagJointStabData p N r s zF zG))))
        (sndT (fstT (fstT (twoFlagJointStabData p N r s zF zG))))
        (fstT (sndT (fstT (twoFlagJointStabData p N r s zF zG))))
        (sndT (sndT (fstT (twoFlagJointStabData p N r s zF zG))))
        (fstT (sndT (twoFlagJointStabData p N r s zF zG)))
        (sndT (sndT (twoFlagJointStabData p N r s zF zG))))
      (twoFlagBasis F G (fstT (fstT (fstT (twoFlagJointStabData p N r s zF zG))))
        (sndT (fstT (fstT (twoFlagJointStabData p N r s zF zG))))
        (fstT (sndT (fstT (twoFlagJointStabData p N r s zF zG))))
        (sndT (sndT (fstT (twoFlagJointStabData p N r s zF zG))))
        (fstT (sndT (twoFlagJointStabData p N r s zF zG)))
        (sndT (sndT (twoFlagJointStabData p N r s zF zG)))) A ≐ conjugate p N L P A := by
    ipra_rw [h_a, h_b, h_r, h_s, h_zF, h_zG] using
      [subst_conjugate, subst_twoFlagBasis, subst_twoFlagBasisInv]
  have hD : Γ ⊢[PRAAx] mbuData (fstT (fstT (fstT (twoFlagJointStabData p N r s zF zG))))
      (fstT (sndT (fstT (twoFlagJointStabData p N r s zF zG))) *
        sndT (sndT (fstT (twoFlagJointStabData p N r s zF zG))))
      (pairT (sndT (sndT (fstT (twoFlagJointStabData p N r s zF zG))))
        (twoFlagData (fstT (fstT (fstT (twoFlagJointStabData p N r s zF zG))))
          (sndT (fstT (fstT (twoFlagJointStabData p N r s zF zG))))
          (fstT (sndT (twoFlagJointStabData p N r s zF zG)))
          (sndT (sndT (twoFlagJointStabData p N r s zF zG)))))
      (sndT (sndT (fstT (twoFlagJointStabData p N r s zF zG)))) ≐ mbuData p (r * s) x s := by
    ipra_rw [h_a, h_b, h_r, h_s, h_zF, h_zG] using
      [subst_mbuData, subst_twoFlagData, subst_pairT, PTm.subst_mul]
  exact congrMul hft (congrInst2 (maskedBlockUpperInd w lexDomMask) hB hD)

/-- 14. For `t ≤ r * s` and `1 ≤ s`, the prefix sum of lex cell widths equals the
dimension cursor `fstT (twoFlagBasisIter ... t)`. -/
theorem compSum_twoFlag_eq_iter {F G : PTm 2} {p N r s zF zG t : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] isFlag F p N r zF)
    (hG : Γ ⊢[PRAAx] isFlag G p N s zG) (hs : Γ ⊢[PRAAx] le one s)
    (ht : Γ ⊢[PRAAx] le t (r * s)) :
    Γ ⊢[PRAAx]
      compSum (lexCellWidth (cellDimBody (twoFlagDimTable F G))) t
        (pairT s (twoFlagData p N zF zG)) ≐
      fstT (twoFlagBasisIter F G p N s zF zG t) := by
  let w := lexCellWidth (cellDimBody (twoFlagDimTable F G))
  let x := pairT s (twoFlagData p N zF zG)
  have hgen : Γ ⊢[PRAAx] le t (r * s) ⟶
      compSum w t x ≐ fstT (twoFlagBasisIter F G p N s zF zG t) := by
    ipra_induct t using [subst_compSum_local, subst_twoFlagBasisIter, subst_fstT, subst_le]
    · ipra_enter [_h0] using [subst_compSum_local, subst_twoFlagBasisIter, subst_fstT]
      unfold compSum
      exact (sum_zero w _).eqTrans ((fst_congr (twoFlagBasisIter_zero F G _ _ _ _ _)).eqTrans (fst_pair zero zero)).eqSymm
    · ipra_step [ih] with [hp, hF, hG, hs] using [subst_compSum_local, subst_twoFlagBasisIter, subst_fstT, subst_le]
      ipra_scope m sh Δ shifting [p, N, r, s, zF, zG]
      refine .impI ?_
      let x' := pairT s' (twoFlagData p' N' zF' zG')
      let d := fstT (twoFlagBasisIter F G p' N' s' zF' zG' m)
      let Δm := le (succ m) (r' * s') :: Δ
      have hlt_m : Δm ⊢[PRAAx] lt m (r' * s') := Prf.hyp0
      have hprev : Δm ⊢[PRAAx] compSum w m x' ≐ d := by
        have hxs : Syn.subst (fun k => var k.succ) x = x' := by
          dsimp only [x, x', p', N', s', zF', zG', Syn.shift]
          simp only [subst_pairT, subst_twoFlagData]
        have hih' : Δm ⊢[PRAAx] le m (r' * s') ⟶
            compSum w m (Syn.subst (fun k => var k.succ) x) ≐ d := ih.wk
        rw [hxs] at hih'
        exact hih'.impE (le_of_lt hlt_m)
      have hpos : Δm ⊢[PRAAx] s' ≐ succ (pred s') := pos_of_le_one hs.wk
      have hq_lt : Δm ⊢[PRAAx] lt (quo m s') r' := by
        have h1 : Δm ⊢[PRAAx] le (quo m s' * s') m :=
          le_congr (.eqRefl (quo m s' * s')) (pair_eta hpos m).eqSymm (le_add_right _ _)
        have h2 : Δm ⊢[PRAAx] lt (quo m s' * s') (r' * s') := lt_of_le_of_lt h1 hlt_m
        refine .orE (lt_or_le (quo m s') r') Prf.hyp0 ?_
        let Δq := le r' (quo m s') :: Δm
        have hrq : Δq ⊢[PRAAx] le r' (quo m s') := Prf.hyp0
        have hge : Δq ⊢[PRAAx] le (r' * s') (quo m s' * s') := mul_le_mul_right s' hrq
        exact .botE _ (lt_irrefl _ _ (lt_of_lt_of_le h2.wk hge))
      have hr_lt : Δm ⊢[PRAAx] lt (rem m s') s' := rem_lt_of_one_le hs.wk
      have hcell : Δm ⊢[PRAAx] inst2 w m x' ≐ cellWidth F G p' N' zF' zG' (quo m s') (rem m s') :=
        (lexCellWidth_at (cellDimBody (twoFlagDimTable F G)) m s' (twoFlagData p' N' zF' zG')).eqTrans
          (cellWidth_eq_cellDim hp.wk hF.wk hG.wk hq_lt hr_lt).eqSymm
      have hsucc_iter : Δm ⊢[PRAAx]
          fstT (twoFlagBasisIter F G p' N' s' zF' zG' (succ m)) ≐
            d + cellWidth F G p' N' zF' zG' (quo m s') (rem m s') :=
        (fst_congr (twoFlagBasisIter_succ F G p' N' s' zF' zG' m)).eqTrans (fst_pair _ _)
      unfold compSum
      have hres := (sum_succ w m x').eqTrans ((congrAdd hprev hcell).eqTrans hsucc_iter.eqSymm)
      have hxs : Syn.subst (fun k => var k.succ) x = x' := by
        dsimp only [x, x', p', N', s', zF', zG', Syn.shift]
        simp only [subst_pairT, subst_twoFlagData]
      have hres' : Δm ⊢[PRAAx] compSum w (succ m) x' ≐
          fstT (twoFlagBasisIter F G p' N' s' zF' zG' (succ m)) := hres
      rw [← hxs] at hres'
      exact hres'
  exact hgen.impE ht

/-- 15. For `c < N` and `1 ≤ s`, `blockOf` for the lex-flattened cell widths equals `colCellIdx`. -/
theorem blockOf_twoFlag_eq_colCellIdx {F G : PTm 2} {p N r s zF zG c : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] isFlag F p N r zF)
    (hG : Γ ⊢[PRAAx] isFlag G p N s zG) (hs : Γ ⊢[PRAAx] le one s)
    (hc : Γ ⊢[PRAAx] lt c N) :
    Γ ⊢[PRAAx]
      blockOf (lexCellWidth (cellDimBody (twoFlagDimTable F G))) (r * s)
        (pairT s (twoFlagData p N zF zG)) c ≐
      colCellIdx F G p N r s zF zG c := by
  have hspec := colCellIdx_spec hp hF hG hc
  let t := colCellIdx F G p N r s zF zG c
  have ht_lt : Γ ⊢[PRAAx] lt t (r * s) := hspec.andE₁
  have hdt := compSum_twoFlag_eq_iter hp hF hG hs (le_of_lt ht_lt)
  have hdt1 := compSum_twoFlag_eq_iter hp hF hG hs ht_lt
  have hlo := le_congr hdt.eqSymm (.eqRefl c) hspec.andE₂.andE₁
  have hhi := lt_congr (.eqRefl c) hdt1.eqSymm hspec.andE₂.andE₂.andE₁
  exact blockOf_eq_of_interval _ ht_lt hlo hhi

private theorem mbuForb_congr {k : ℕ} {Δ : List (Fm PTm k)} {a₁ a₂ b₁ b₂ c : PTm k}
    (ha : Δ ⊢[PRAAx] a₁ ≐ a₂) (hb : Δ ⊢[PRAAx] b₁ ≐ b₂)
    (h : Δ ⊢[PRAAx] lt b₁ a₁ ⋎ (lt a₁ b₁ ⋏ inst2 lexDomMask (pairT a₁ b₁) c ≐ zero)) :
    Δ ⊢[PRAAx] lt b₂ a₂ ⋎ (lt a₂ b₂ ⋏ inst2 lexDomMask (pairT a₂ b₂) c ≐ zero) :=
  .orE h
    (.orI₁ (lt_congr hb.wk ha.wk Prf.hyp0))
    (.orI₂ (.andI (lt_congr ha.wk hb.wk (Prf.andE₁ Prf.hyp0))
      ((congrInst2 lexDomMask (congrPairT ha.wk.eqSymm hb.wk.eqSymm) (.eqRefl c)).eqTrans
        (Prf.andE₂ Prf.hyp0))))

/-- Private helper shared by `twoFlagJointStabInd_eq_one_iff` and `twoFlag_joint_stabilizer_inv`:
for `1 ≤ s` and `M < size p N N`, `isMaskedBlockUpper` on `conjugate p N L P M` is equivalent
to `M` preserving both flags `F` and `G`. -/
private theorem twoFlag_mbu_iff_preserves {F G : PTm 2} {p N r s zF zG M : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] isFlag F p N r zF)
    (hG : Γ ⊢[PRAAx] isFlag G p N s zG) (hs1 : Γ ⊢[PRAAx] le one s)
    (hM : Γ ⊢[PRAAx] lt M (size p N N)) :
    let w := lexCellWidth (cellDimBody (twoFlagDimTable F G))
    let x := pairT s (twoFlagData p N zF zG)
    let P := twoFlagBasis F G p N r s zF zG
    let L := twoFlagBasisInv F G p N r s zF zG
    (Γ ⊢[PRAAx] isMaskedBlockUpper w lexDomMask p (r * s) x s (conjugate p N L P M)) ↔
    (Γ ⊢[PRAAx] preservesFlag F p N r M zF ⋏ preservesFlag G p N s M zG) := by
  intro w x P L
  have hsumN : Γ ⊢[PRAAx] compSum w (r * s) x ≐ N :=
    (compSum_twoFlag_eq_iter hp hF hG hs1 (le_refl (r * s))).eqTrans
      (twoFlagBasis_spec hp hF hG).andE₁
  have hconj_iff := twoFlag_concrete_joint_stabilizer_iff hp hF hG hM
  constructor
  · intro hm
    refine hconj_iff.mpr ?_
    ipra_enter [hrow, hcol, hforb] with [hm, hsumN, hp, hF, hG, hs1] using
      [subst_lt, subst_entry, subst_conjugate, subst_quo_local, subst_rem_local,
       subst_colCellIdx, subst_twoFlagBasis, subst_twoFlagBasisInv]
    let p'' := Syn.shift (Syn.shift p); let N'' := Syn.shift (Syn.shift N)
    let r'' := Syn.shift (Syn.shift r); let s'' := Syn.shift (Syn.shift s)
    let zF'' := Syn.shift (Syn.shift zF); let zG'' := Syn.shift (Syn.shift zG)
    let x'' := pairT s'' (twoFlagData p'' N'' zF'' zG'')
    let row : PTm (n + 2) := var 1
    let col : PTm (n + 2) := var 0
    have hbr := blockOf_twoFlag_eq_colCellIdx hp hF hG hs1 hrow
    have hbc := blockOf_twoFlag_eq_colCellIdx hp hF hG hs1 hcol
    have hforb' := (lexDomMask_forbidden_iff hs1).mp hforb
    have hmul_eq : Syn.subst (fun k => var k.succ) (Syn.subst (fun k => var k.succ) (r * s)) =
        r'' * s'' := by
      dsimp only [r'', s'', Syn.shift]; simp only [PTm.subst_mul]
    have hxs : Syn.subst (fun k => var k.succ) (Syn.subst (fun k => var k.succ) x) =
        pairT s'' (twoFlagData p'' N'' zF'' zG'') := by
      dsimp only [x, p'', N'', s'', zF'', zG'', Syn.shift]
      simp only [subst_pairT, subst_twoFlagData]
    have hbr_s := hbr; have hbc_s := hbc
    dsimp only [p'', N'', r'', s'', zF'', zG'', Syn.shift] at hbr_s hbc_s hmul_eq hxs
    rw [← hxs] at hbr_s hbc_s
    have hforb_ok := mbuForb_congr hbr_s.eqSymm hbc_s.eqSymm hforb'
    have hsumN_rw := hsumN
    have hcs_eq : Syn.subst (fun k => var k.succ) (Syn.subst (fun k => var k.succ) (compSum w (r * s) x)) =
        compSum w (r'' * s'') (Syn.subst (fun k => var k.succ) (Syn.subst (fun k => var k.succ) x)) := by
      dsimp only [r'', s'', Syn.shift]; simp only [subst_compSum_local, PTm.subst_mul]
    rw [hcs_eq] at hsumN_rw
    have hent := isMaskedBlockUpper_at hm
      (lt_congr (.eqRefl row) hsumN_rw.eqSymm hrow)
      (lt_congr (.eqRefl col) hsumN_rw.eqSymm hcol) hforb_ok
    have hLs : Syn.subst (fun k => var k.succ) (Syn.subst (fun k => var k.succ) L) =
        twoFlagBasisInv F G p'' N'' r'' s'' zF'' zG'' := by
      dsimp only [L, p'', N'', r'', s'', zF'', zG'', Syn.shift]; simp only [subst_twoFlagBasisInv]
    have hPs : Syn.subst (fun k => var k.succ) (Syn.subst (fun k => var k.succ) P) =
        twoFlagBasis F G p'' N'' r'' s'' zF'' zG'' := by
      dsimp only [P, p'', N'', r'', s'', zF'', zG'', Syn.shift]; simp only [subst_twoFlagBasis]
    have hres1 := entry_zero_of_size_eq hsumN_rw.eqSymm hent
    dsimp only [p'', N'', r'', s'', zF'', zG'', Syn.shift] at hLs hPs
    rw [hLs, hPs] at hres1
    exact hres1
  · intro hpres
    have hall := hconj_iff.mp hpres
    refine isMaskedBlockUpper_of_all ?_
    ipra_enter [hrow, hcol, hforb] with [hall, hsumN, hp, hF, hG, hs1] using
      [subst_lt, subst_entry, subst_conjugate, subst_blockOf, subst_compSum_local,
       subst_inst2, subst_pairT]
    let p'' := Syn.shift (Syn.shift p); let N'' := Syn.shift (Syn.shift N)
    let r'' := Syn.shift (Syn.shift r); let s'' := Syn.shift (Syn.shift s)
    let zF'' := Syn.shift (Syn.shift zF); let zG'' := Syn.shift (Syn.shift zG)
    let row : PTm (n + 2) := var 1
    let col : PTm (n + 2) := var 0
    have hrowN : _ ⊢[PRAAx] lt row N'' := lt_congr (.eqRefl row) hsumN hrow
    have hcolN : _ ⊢[PRAAx] lt col N'' := lt_congr (.eqRefl col) hsumN hcol
    have hbr := blockOf_twoFlag_eq_colCellIdx hp hF hG hs1 hrowN
    have hbc := blockOf_twoFlag_eq_colCellIdx hp hF hG hs1 hcolN
    have hxs : Syn.subst (fun k => var k.succ) (Syn.subst (fun k => var k.succ) x) =
        pairT s'' (twoFlagData p'' N'' zF'' zG'') := by
      dsimp only [x, p'', N'', s'', zF'', zG'', Syn.shift]
      simp only [subst_pairT, subst_twoFlagData]
    have hbr_s := hbr; have hbc_s := hbc
    dsimp only [p'', N'', r'', s'', zF'', zG'', Syn.shift] at hbr_s hbc_s hxs
    rw [← hxs] at hbr_s hbc_s
    have hforb' := mbuForb_congr hbr_s hbc_s hforb
    have hforb'' := (lexDomMask_forbidden_iff hs1).mpr hforb'
    have h1e := Prf.allE row hall
    simp only [Fm.subst_imp, Fm.subst_all, Fm.subst_or, Fm.subst_eq, subst_lt,
      subst_quo_local, subst_rem_local, subst_colCellIdx, subst_entry, subst_conjugate,
      subst_twoFlagBasis, subst_twoFlagBasisInv, subst_up_shift_raw, subst_inst_shift_raw,
      ConciseIPRA.PTm.subst_zero, Syn.subst_var, Syn.up, Syn.inst, Fin.cases_zero, Syn.shift] at h1e
    have h2e := Prf.allE col (h1e.impE hrowN)
    simp only [Fm.subst_imp, Fm.subst_or, Fm.subst_eq, subst_lt,
      subst_quo_local, subst_rem_local, subst_colCellIdx, subst_entry, subst_conjugate,
      subst_twoFlagBasis, subst_twoFlagBasisInv, subst_inst_shift_raw,
      ConciseIPRA.PTm.subst_zero, Syn.subst_var, Syn.inst, Fin.cases_zero] at h2e
    have hidx_eq : Syn.subst (Syn.inst col)
        (Fin.cases (var 0) (fun i_1 => Syn.subst (fun i => var i.succ) (Fin.cases row var i_1)) 1) = row := by
      change Syn.subst (Syn.inst col) (Syn.subst (fun i => var i.succ) row) = row
      exact subst_inst_shift_raw col row
    rw [hidx_eq] at h2e
    have hres2 := (h2e.impE hcolN).impE hforb''
    have hLs : Syn.subst (fun k => var k.succ) (Syn.subst (fun k => var k.succ) L) =
        twoFlagBasisInv F G p'' N'' r'' s'' zF'' zG'' := by
      dsimp only [L, p'', N'', r'', s'', zF'', zG'', Syn.shift]; simp only [subst_twoFlagBasisInv]
    have hPs : Syn.subst (fun k => var k.succ) (Syn.subst (fun k => var k.succ) P) =
        twoFlagBasis F G p'' N'' r'' s'' zF'' zG'' := by
      dsimp only [P, p'', N'', r'', s'', zF'', zG'', Syn.shift]; simp only [subst_twoFlagBasis]
    dsimp only [p'', N'', r'', s'', zF'', zG'', Syn.shift] at hLs hPs
    rw [← hLs, ← hPs] at hres2
    exact entry_zero_of_size_eq hsumN hres2

/-- 16. Exact indicator reflection for the concrete two-flag joint stabilizer in `GL_N(𝔽_p)`. -/
theorem twoFlagJointStabInd_eq_one_iff {F G : PTm 2} {p N r s zF zG A : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] isFlag F p N r zF)
    (hG : Γ ⊢[PRAAx] isFlag G p N s zG) (hA : Γ ⊢[PRAAx] lt A (size p N N)) :
    (Γ ⊢[PRAAx] inst2 (twoFlagJointStabInd F G) A (twoFlagJointStabData p N r s zF zG) ≐ one) ↔
    (Γ ⊢[PRAAx] isGL p N A ⋏ preservesFlag F p N r A zF ⋏ preservesFlag G p N s A zG) := by
  have h1 := le_trans Common.one_le_two hp.andE₁
  let w := lexCellWidth (cellDimBody (twoFlagDimTable F G))
  let x := pairT s (twoFlagData p N zF zG)
  let P := twoFlagBasis F G p N r s zF zG
  let L := twoFlagBasisInv F G p N r s zF zG
  let B := conjugate p N L P A
  have hat := twoFlagJointStabInd_at (Γ := Γ) F G p N r s zF zG A
  have hmul_one : ∀ {Δ : List (Fm PTm n)},
      (Δ ⊢[PRAAx] frameTest p N N A * inst2 (maskedBlockUpperInd w lexDomMask) B (mbuData p (r * s) x s) ≐ one) ↔
      (Δ ⊢[PRAAx] frameTest p N N A ≐ one ⋏ inst2 (maskedBlockUpperInd w lexDomMask) B (mbuData p (r * s) x s) ≐ one) := by
    intro Δ
    constructor
    · intro hm
      have hft1 : Δ ⊢[PRAAx] frameTest p N N A ≐ one :=
        .orE (frameTest_cases p N N A)
          (.botE _ (one_ne_zero _ (hm.wk.eqSymm.eqTrans (mul_eq_zero_of_left Prf.hyp0))))
          Prf.hyp0
      have hmb1 : Δ ⊢[PRAAx] inst2 (maskedBlockUpperInd w lexDomMask) B (mbuData p (r * s) x s) ≐ one :=
        (one_mul _).eqSymm.eqTrans ((congrMul hft1.eqSymm (.eqRefl _)).eqTrans hm)
      exact .andI hft1 hmb1
    · intro h
      exact (congrMul h.andE₁ h.andE₂).eqTrans (one_mul one)
  have h0_imp : ∀ (Δ : List (Fm PTm n)), (Δ ⊢[PRAAx] s ≐ zero) → (Δ ⊢[PRAAx] prime p) →
      (Δ ⊢[PRAAx] isFlag F p N r zF) → (Δ ⊢[PRAAx] isFlag G p N s zG) →
      (Δ ⊢[PRAAx] lt A (size p N N)) →
      (Δ ⊢[PRAAx] inst2 (twoFlagJointStabInd F G) A (twoFlagJointStabData p N r s zF zG) ≐ one) ∧
      (Δ ⊢[PRAAx] isGL p N A ⋏ preservesFlag F p N r A zF ⋏ preservesFlag G p N s A zG) := by
    intro Δ hs0 hp' hF' hG' hA'
    have hG0 : Δ ⊢[PRAAx] isFlag G p N zero zG := by ipra_rw [hs0] at hG' using [subst_isFlag]; exact hG'
    have hN0 := isFlag_imp_N_zero hp' hG0
    have hrs0 : Δ ⊢[PRAAx] r * s ≐ zero := (congrMul (.eqRefl r) hs0).eqTrans (mul_zero r)
    have hsum0 : Δ ⊢[PRAAx] compSum w (r * s) x ≐ zero := by
      unfold compSum
      exact (congrAp2 (sumF w) hrs0 (.eqRefl x)).eqTrans (sum_zero w x)
    have hmbu_triv : Δ ⊢[PRAAx] inst2 (maskedBlockUpperInd w lexDomMask) B (mbuData p (r * s) x s) ≐ one := by
      refine (maskedBlockUpperInd_eq_one_iff w lexDomMask p (r * s) x s B).mpr ?_
      refine isMaskedBlockUpper_of_all ?_
      ipra_enter [hr] with [hsum0] using [subst_lt, subst_compSum_local]
      have hlt0 : _ ⊢[PRAAx] lt (var 0) zero :=
        lt_congr (.eqRefl (var 0)) hsum0 hr
      exact .botE _ (lt_irrefl (var 0) _ (lt_of_lt_of_le hlt0 (zero_monus (var 0))))
    have hgl := isGL_of_N_zero (le_trans Common.one_le_two hp'.andE₁) hN0 hA'
    have hpf := isFlag_preserves_of_N_zero hp'.andE₁ hF' hN0 hA'
    have hpg := isFlag_preserves_of_N_zero hp'.andE₁ hG' hN0 hA'
    exact ⟨(twoFlagJointStabInd_at F G p N r s zF zG A).eqTrans
        ((congrMul hgl.andE₂ hmbu_triv).eqTrans (one_mul one)),
      .andI hgl (.andI hpf hpg)⟩
  constructor <;> intro h <;> refine .orE (zero_or_succ s) ?_ ?_
  · exact (h0_imp _ Prf.hyp0 hp.wk hF.wk hG.wk hA.wk).2
  · let Δ := (s ≐ succ (pred s)) :: Γ
    have hs1 : Δ ⊢[PRAAx] le one s := le_congr (.eqRefl one) Prf.hyp0.eqSymm (one_le_succ (pred s))
    have hmb_iff := twoFlag_mbu_iff_preserves hp.wk hF.wk hG.wk hs1 hA.wk
    have hw : Δ ⊢[PRAAx] inst2 (twoFlagJointStabInd F G) A (twoFlagJointStabData p N r s zF zG) ≐ one := h.wk
    have hpair := hmul_one.mp (hat.wk.eqSymm.eqTrans hw)
    have hm := (maskedBlockUpperInd_eq_one_iff w lexDomMask p (r * s) x s B).mp hpair.andE₂
    exact .andI (.andI hA.wk hpair.andE₁) (hmb_iff.mp hm)
  · exact (h0_imp _ Prf.hyp0 hp.wk hF.wk hG.wk hA.wk).1
  · let Δ := (s ≐ succ (pred s)) :: Γ
    have hs1 : Δ ⊢[PRAAx] le one s := le_congr (.eqRefl one) Prf.hyp0.eqSymm (one_le_succ (pred s))
    have hmb_iff := twoFlag_mbu_iff_preserves hp.wk hF.wk hG.wk hs1 hA.wk
    have hw : Δ ⊢[PRAAx] isGL p N A ⋏ preservesFlag F p N r A zF ⋏ preservesFlag G p N s A zG := h.wk
    have hm := (maskedBlockUpperInd_eq_one_iff w lexDomMask p (r * s) x s B).mpr (hmb_iff.mpr hw.andE₂)
    exact hat.wk.eqTrans (hmul_one.mpr (.andI hw.andE₁.andE₂ hm))

/-- 17. Exact cardinality of the concrete two-flag joint stabilizer in `GL_N(𝔽_p)` equals
`Combinatorics.TwoFlagStabilizer.twoFlagStabOrder`. -/
theorem twoFlag_joint_stabilizer_card {F G : PTm 2} {p N r s zF zG : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] isFlag F p N r zF)
    (hG : Γ ⊢[PRAAx] isFlag G p N s zG) :
    Γ ⊢[PRAAx]
      rank (twoFlagJointStabInd F G) (size p N N) (twoFlagJointStabData p N r s zF zG) ≐
      twoFlagStabOrder (cellDimBody (twoFlagDimTable F G)) p r s (twoFlagData p N zF zG) := by
  have h1 := le_trans Common.one_le_two hp.andE₁
  let A_tbl := cellDimBody (twoFlagDimTable F G)
  let w := lexCellWidth A_tbl
  let x := pairT s (twoFlagData p N zF zG)
  let P := twoFlagBasis F G p N r s zF zG
  let L := twoFlagBasisInv F G p N r s zF zG
  have hbc : Γ ⊢[PRAAx] basisChange p N P L := (twoFlagBasis_spec hp hF hG).andE₂.andE₁
  refine .orE (zero_or_succ s) ?_ ?_
  · let Δ := (s ≐ zero) :: Γ
    have hs0 : Δ ⊢[PRAAx] s ≐ zero := Prf.hyp0
    have hG0 : Δ ⊢[PRAAx] isFlag G p N zero zG := by
      have hGw : Δ ⊢[PRAAx] isFlag G p N s zG := hG.wk
      ipra_rw [hs0] at hGw using [subst_isFlag]; exact hGw
    have hN0 := isFlag_imp_N_zero hp.wk hG0
    have hsz : Δ ⊢[PRAAx] size p N N ≐ one := by
      unfold size
      exact (congrAp2 powF hN0 (.eqRefl _)).eqTrans (pw_zero _)
    have hL : Δ ⊢[PRAAx] rank (twoFlagJointStabInd F G) (size p N N)
        (twoFlagJointStabData p N r s zF zG) ≐ one := by
      refine (congrAp2 (sumF (sgB (twoFlagJointStabInd F G))) hsz (.eqRefl _)).eqTrans ?_
      have hsum1 := sum_succ' (Γ := Δ) (sgB (twoFlagJointStabInd F G)) zero (twoFlagJointStabData p N r s zF zG)
      have hz := sum_zero (Γ := Δ) (sgB (twoFlagJointStabInd F G)) (twoFlagJointStabData p N r s zF zG)
      have h0lt : Δ ⊢[PRAAx] lt zero (size p N N) :=
        lt_congr (.eqRefl zero) hsz.eqSymm (one_le_succ zero)
      have hgl0 := isGL_of_N_zero h1.wk hN0 h0lt
      have hpf0 := isFlag_preserves_of_N_zero hp.wk.andE₁ hF.wk hN0 h0lt
      have hpg0 := isFlag_preserves_of_N_zero hp.wk.andE₁ hG.wk hN0 h0lt
      have hind0 := (twoFlagJointStabInd_eq_one_iff hp.wk hF.wk hG.wk h0lt).mpr
        (.andI hgl0 (.andI hpf0 hpg0))
      rw [inst2_sgB] at hsum1
      exact hsum1.eqTrans ((congrAdd hz (Common.congrSg hind0)).eqTrans ((zero_add (sg one)).eqTrans (sg_succ zero)))
    have hR : Δ ⊢[PRAAx] twoFlagStabOrder A_tbl p r s (twoFlagData p N zF zG) ≐ one := by
      have hr_u : Δ ⊢[PRAAx] rowUpperArea A_tbl r s (twoFlagData p N zF zG) ≐ zero := by
        unfold rowUpperArea
        refine sum_zero_of_bounded _ _ r ?_
        ipra_enter [_hi] with [hs0] using [subst_pairT]
        exact (rowUpperBody_at A_tbl _ _ _).eqTrans
          ((congrAp2 (sumF (vecOffDiagBody A_tbl)) hs0 (.eqRefl _)).eqTrans (sum_zero _ _))
      have hc_u : Δ ⊢[PRAAx] colUpperArea A_tbl r s (twoFlagData p N zF zG) ≐ zero := by
        unfold colUpperArea
        exact (congrAp2 (sumF (colUpperBody A_tbl)) hs0 (.eqRefl _)).eqTrans (sum_zero _ _)
      have hd_u : Δ ⊢[PRAAx] domUpperArea A_tbl r s (twoFlagData p N zF zG) ≐ zero := by
        unfold domUpperArea
        refine sum_zero_of_bounded _ _ r ?_
        ipra_enter [_hi] with [hs0] using [subst_pairT]
        exact (oB_at (domCellBody A_tbl) _ _ _).eqTrans
          ((congrAp2 (sumF (rowB (domCellBody A_tbl))) hs0 (.eqRefl _)).eqTrans (sum_zero _ _))
      have hcp : Δ ⊢[PRAAx] cellProdGLOrder A_tbl p r s (twoFlagData p N zF zG) ≐ one := by
        unfold cellProdGLOrder
        refine prod_one_of_bounded _ _ r ?_
        ipra_enter [_hi] with [hs0] using [subst_pairT]
        exact (rowProdGLBody_at A_tbl _ _ _ _).eqTrans
          ((congrAp2 (prodF (compGLBody A_tbl)) hs0 (.eqRefl _)).eqTrans (prod_zero _ _))
      unfold twoFlagStabOrder
      have harea0 : Δ ⊢[PRAAx] rowUpperArea A_tbl r s (twoFlagData p N zF zG) +
          colUpperArea A_tbl r s (twoFlagData p N zF zG) +
          domUpperArea A_tbl r s (twoFlagData p N zF zG) ≐ zero :=
        (congrAdd (congrAdd hr_u hc_u) hd_u).eqTrans
          ((congrAdd (add_zero zero) (.eqRefl zero)).eqTrans (add_zero zero))
      exact (congrMul ((congrAp2 powF harea0 (.eqRefl p)).eqTrans (pw_zero p)) hcp).eqTrans (one_mul one)
    exact hL.eqTrans hR.eqSymm
  · let Δ := (s ≐ succ (pred s)) :: Γ
    have hs1 : Δ ⊢[PRAAx] le one s :=
      le_congr (.eqRefl one) Prf.hyp0.eqSymm (one_le_succ (pred s))
    have hsumN : Δ ⊢[PRAAx] compSum w (r * s) x ≐ N :=
      (compSum_twoFlag_eq_iter hp.wk hF.wk hG.wk hs1 (le_refl (r * s))).eqTrans
        (twoFlagBasis_spec hp.wk hF.wk hG.wk).andE₁
    have hrank_eq : Δ ⊢[PRAAx]
        rank (twoFlagJointStabInd F G) (size p N N) (twoFlagJointStabData p N r s zF zG) ≐
        rank (conjInd (maskedBlockUpperGLInd w lexDomMask)) (size p N N)
          (pairT (conjIndData p N P L) (mbuData p (r * s) x s)) := by
      refine sum_congr_bounded (sgB (twoFlagJointStabInd F G))
        (sgB (conjInd (maskedBlockUpperGLInd w lexDomMask))) _ _ (size p N N) ?_
      have hpΔ : Δ ⊢[PRAAx] prime p := hp.wk
      have hbcΔ : Δ ⊢[PRAAx] basisChange p N P L := hbc.wk
      ipra_enter [hA] with [hpΔ, hbcΔ, hsumN] using [subst_lt, subst_inst2, subst_pairT, subst_size, subst_compSum_local]
      rw [inst2_sgB, inst2_sgB]
      refine Common.congrSg ?_
      let A : PTm (n + 1) := var 0
      let B := conjugate (Syn.shift p) (Syn.shift N) (Syn.shift L) (Syn.shift P) A
      let ΔA := lt A (size (Syn.subst (fun k => var k.succ) p) (Syn.subst (fun k => var k.succ) N) (Syn.subst (fun k => var k.succ) N)) :: Δ.map Fm.shift
      have hL1 := twoFlagJointStabInd_at (Γ := ΔA) F G (Syn.shift p) (Syn.shift N) (Syn.shift r)
        (Syn.shift s) (Syn.shift zF) (Syn.shift zG) A
      have hR1 := conjInd_at (Γ := ΔA) (maskedBlockUpperGLInd w lexDomMask)
        (Syn.shift p) (Syn.shift N) (Syn.shift P) (Syn.shift L)
        (mbuData (Syn.shift p) (Syn.shift (r * s)) (Syn.shift x) (Syn.shift s)) A
      have hR2 : ΔA ⊢[PRAAx]
          inst2 (maskedBlockUpperGLInd w lexDomMask) B
            (mbuData (Syn.shift p) (Syn.shift (r * s)) (Syn.shift x) (Syn.shift s)) ≐
          frameTest (Syn.shift p) (compSum w (Syn.shift (r * s)) (Syn.shift x))
            (compSum w (Syn.shift (r * s)) (Syn.shift x)) B *
          inst2 (maskedBlockUpperInd w lexDomMask) B
            (mbuData (Syn.shift p) (Syn.shift (r * s)) (Syn.shift x) (Syn.shift s)) := by
        let dA := mbuData (Syn.shift p) (Syn.shift (r * s)) (Syn.shift x) (Syn.shift s)
        have hEq : inst2 (maskedBlockUpperGLInd w lexDomMask) B dA =
            frameTest (fstT (fstT dA)) (compSum w (sndT (fstT dA)) (fstT (sndT dA)))
              (compSum w (sndT (fstT dA)) (fstT (sndT dA))) B *
            inst2 (maskedBlockUpperInd w lexDomMask) B dA := by
          rw [inst2_unfold]
          simp only [maskedBlockUpperGLInd, PTm.subst_mul, subst_frameTest, subst_compSum_local,
            subst_inst2, subst_fstT, subst_sndT, Syn.subst_var,
            Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [hEq]
        have h_p : ΔA ⊢[PRAAx] fstT (fstT dA) ≐ Syn.shift p := by ipra_eval [dA, mbuData]
        have h_k : ΔA ⊢[PRAAx] sndT (fstT dA) ≐ Syn.shift (r * s) := by ipra_eval [dA, mbuData]
        have h_x : ΔA ⊢[PRAAx] fstT (sndT dA) ≐ Syn.shift x := by ipra_eval [dA, mbuData]
        have hft : ΔA ⊢[PRAAx] frameTest (fstT (fstT dA))
            (compSum w (sndT (fstT dA)) (fstT (sndT dA)))
            (compSum w (sndT (fstT dA)) (fstT (sndT dA))) B ≐
            frameTest (Syn.shift p) (compSum w (Syn.shift (r * s)) (Syn.shift x))
              (compSum w (Syn.shift (r * s)) (Syn.shift x)) B := by
          ipra_rw [h_p, h_k, h_x] using [subst_frameTest, subst_compSum_local]
        exact congrMul hft (.eqRefl _)
      have hsumN' : ΔA ⊢[PRAAx] compSum w (Syn.shift (r * s)) (Syn.shift x) ≐ Syn.shift N := by
        have hmul_rs : Syn.shift (r * s) = Syn.subst (fun k => var k.succ) r * Syn.subst (fun k => var k.succ) s := by
          dsimp only [Syn.shift]; simp only [PTm.subst_mul]
        rw [hmul_rs]; exact hsumN
      have hft_eq : ΔA ⊢[PRAAx]
          frameTest (Syn.shift p) (Syn.shift N) (Syn.shift N) A ≐
          frameTest (Syn.shift p) (compSum w (Syn.shift (r * s)) (Syn.shift x))
            (compSum w (Syn.shift (r * s)) (Syn.shift x)) B := by
        refine (?_ : ΔA ⊢[PRAAx] frameTest (Syn.shift p) (Syn.shift N) (Syn.shift N) A ≐
            frameTest (Syn.shift p) (Syn.shift N) (Syn.shift N) B).eqTrans
          (frameTest_congr_size hsumN'.eqSymm)
        have hgl_iff := isGL_conjugate_iff (Γ := ΔA) hpΔ.andE₁ hbcΔ hA
        refine .orE (frameTest_cases (Syn.shift p) (Syn.shift N) (Syn.shift N) A) ?_ ?_
        · let Δ0 := (frameTest (Syn.shift p) (Syn.shift N) (Syn.shift N) A ≐ zero) :: ΔA
          have hB0 : Δ0 ⊢[PRAAx] frameTest (Syn.shift p) (Syn.shift N) (Syn.shift N) B ≐ zero := by
            refine .orE (frameTest_cases (Syn.shift p) (Syn.shift N) (Syn.shift N) B) Prf.hyp0 ?_
            let Δ01 := (frameTest (Syn.shift p) (Syn.shift N) (Syn.shift N) B ≐ one) :: Δ0
            have hB1 : Δ01 ⊢[PRAAx] frameTest (Syn.shift p) (Syn.shift N) (Syn.shift N) B ≐ one := Prf.hyp0
            have hA0 : Δ01 ⊢[PRAAx] frameTest (Syn.shift p) (Syn.shift N) (Syn.shift N) A ≐ zero := Prf.hyp1
            have hgl_iff01 := isGL_conjugate_iff (Γ := Δ01) hpΔ.andE₁.wk.wk hbcΔ.wk.wk hA.wk.wk
            have hgA := hgl_iff01.mp (.andI (conjugate_lt _ _ _ _ (le_trans Common.one_le_two hpΔ.andE₁.wk.wk)) hB1)
            exact .botE _ (one_ne_zero _ (hgA.andE₂.eqSymm.eqTrans hA0))
          exact Prf.hyp0.eqTrans hB0.eqSymm
        · let Δ1 := (frameTest (Syn.shift p) (Syn.shift N) (Syn.shift N) A ≐ one) :: ΔA
          have hA1 : Δ1 ⊢[PRAAx] frameTest (Syn.shift p) (Syn.shift N) (Syn.shift N) A ≐ one := Prf.hyp0
          have hgl_iff1 := isGL_conjugate_iff (Γ := Δ1) hpΔ.andE₁.wk hbcΔ.wk hA.wk
          have hgB := hgl_iff1.mpr (.andI hA.wk hA1)
          exact hA1.eqTrans hgB.andE₂.eqSymm
      have hmul_rs : Syn.shift (r * s) = Syn.subst (fun k => var k.succ) r * Syn.subst (fun k => var k.succ) s := by
        dsimp only [Syn.shift]; simp only [PTm.subst_mul]
      have hL1' := hL1
      have hmul_rs2 : Syn.shift (r * s) = Syn.shift r * Syn.shift s := by
        dsimp only [Syn.shift]; simp only [PTm.subst_mul]
      have hLs : Syn.shift L = twoFlagBasisInv F G (Syn.shift p) (Syn.shift N)
          (Syn.shift r) (Syn.shift s) (Syn.shift zF) (Syn.shift zG) := by
        dsimp only [L, Syn.shift]; simp only [subst_twoFlagBasisInv]
      have hPs : Syn.shift P = twoFlagBasis F G (Syn.shift p) (Syn.shift N)
          (Syn.shift r) (Syn.shift s) (Syn.shift zF) (Syn.shift zG) := by
        dsimp only [P, Syn.shift]; simp only [subst_twoFlagBasis]
      have hxs : Syn.shift x = pairT (Syn.shift s)
          (twoFlagData (Syn.shift p) (Syn.shift N) (Syn.shift zF) (Syn.shift zG)) := by
        dsimp only [x, Syn.shift]; simp only [subst_pairT, subst_twoFlagData]
      rw [← hmul_rs2, ← hLs, ← hPs, ← hxs] at hL1'
      have hres1 : ΔA ⊢[PRAAx]
          inst2 (twoFlagJointStabInd F G) A (twoFlagJointStabData (Syn.shift p) (Syn.shift N) (Syn.shift r)
            (Syn.shift s) (Syn.shift zF) (Syn.shift zG)) ≐
          inst2 (conjInd (maskedBlockUpperGLInd w lexDomMask)) A
            (pairT (conjIndData (Syn.shift p) (Syn.shift N) (Syn.shift P) (Syn.shift L))
              (mbuData (Syn.shift p) (Syn.shift (r * s)) (Syn.shift x) (Syn.shift s))) :=
        hL1'.eqTrans ((congrMul hft_eq (.eqRefl _)).eqTrans (hR2.eqSymm.eqTrans hR1.eqSymm))
      rw [hmul_rs] at hres1
      exact hres1
    have hconj := rank_conjInd_eq (Γ := Δ) (maskedBlockUpperGLInd w lexDomMask) hp.wk.andE₁ hbc.wk
      (z := mbuData p (r * s) x s)
    have hrows := compSum_lexCellWidth_row A_tbl r (twoFlagData p N zF zG) hs1
    have htotalN : Δ ⊢[PRAAx] totalByRows A_tbl r s (twoFlagData p N zF zG) ≐ N :=
      hrows.eqSymm.eqTrans hsumN
    have hcard := maskedBlockUpper_twoFlag_card A_tbl (r := r) (twoFlagData p N zF zG) hp.wk hs1
    exact hrank_eq.eqTrans (hconj.eqTrans
      ((congrAp2 (sumF (sgB (maskedBlockUpperGLInd w lexDomMask))) (size_congr_sq htotalN.eqSymm)
        (.eqRefl _)).eqTrans hcard))

/-- 18. The concrete two-flag joint stabilizer in `GL_N(𝔽_p)` is closed under matrix inversion. -/
theorem twoFlag_joint_stabilizer_inv {F G : PTm 2} {p N r s zF zG A : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] isFlag F p N r zF)
    (hG : Γ ⊢[PRAAx] isFlag G p N s zG) (hA : Γ ⊢[PRAAx] isGL p N A)
    (hstab : Γ ⊢[PRAAx] preservesFlag F p N r A zF ⋏ preservesFlag G p N s A zG) :
    Γ ⊢[PRAAx] preservesFlag F p N r (frameInverse p N N A) zF ⋏
      preservesFlag G p N s (frameInverse p N N A) zG := by
  have h1 := le_trans Common.one_le_two hp.andE₁
  have hAinv := frameInverse_spec hA.andE₂
  refine .orE (zero_or_succ s) ?_ ?_
  · let Δ := (s ≐ zero) :: Γ
    have hs0 : Δ ⊢[PRAAx] s ≐ zero := Prf.hyp0
    have hG0 : Δ ⊢[PRAAx] isFlag G p N zero zG := by
      have hGw : Δ ⊢[PRAAx] isFlag G p N s zG := hG.wk
      ipra_rw [hs0] at hGw using [subst_isFlag]; exact hGw
    have hN0 := isFlag_imp_N_zero hp.wk hG0
    exact .andI (isFlag_preserves_of_N_zero hp.wk.andE₁ hF.wk hN0 hAinv.wk.andE₁)
      (isFlag_preserves_of_N_zero hp.wk.andE₁ hG.wk hN0 hAinv.wk.andE₁)
  · let Δ := (s ≐ succ (pred s)) :: Γ
    have hs1 : Δ ⊢[PRAAx] le one s :=
      le_congr (.eqRefl one) Prf.hyp0.eqSymm (one_le_succ (pred s))
    let w := lexCellWidth (cellDimBody (twoFlagDimTable F G))
    let x := pairT s (twoFlagData p N zF zG)
    let P := twoFlagBasis F G p N r s zF zG
    let L := twoFlagBasisInv F G p N r s zF zG
    let B := conjugate p N L P A
    have hbc : Δ ⊢[PRAAx] basisChange p N P L := (twoFlagBasis_spec hp.wk hF.wk hG.wk).andE₂.andE₁
    have hsumN : Δ ⊢[PRAAx] compSum w (r * s) x ≐ N :=
      (compSum_twoFlag_eq_iter hp.wk hF.wk hG.wk hs1 (le_refl (r * s))).eqTrans
        (twoFlagBasis_spec hp.wk hF.wk hG.wk).andE₁
    have hmbuB := (twoFlag_mbu_iff_preserves hp.wk hF.wk hG.wk hs1 hA.wk.andE₁).mpr hstab.wk
    have hglB := (isGL_congr_size hsumN.eqSymm).mp
      ((isGL_conjugate_iff hp.wk.andE₁ hbc hA.wk.andE₁).mpr hA.wk)
    have hmbuBinv := maskedBlockUpper_inv w lexDomMask hp.wk
      (lexDomMask_isTransitive (r * s) s) hglB hmbuB
    have hfinv_eq : Δ ⊢[PRAAx] frameInverse p (compSum w (r * s) x) (compSum w (r * s) x) B ≐
        frameInverse p N N B := by
      ipra_rw [hsumN] using [subst_frameInverse]
    have hcfinv := conjugate_frameInverse hp.wk.andE₁ hbc hA.wk
    have hmbu_inv := (isMaskedBlockUpper_congr_mat (hfinv_eq.eqTrans hcfinv.eqSymm)).mp hmbuBinv
    exact (twoFlag_mbu_iff_preserves hp.wk hF.wk hG.wk hs1 hAinv.wk.andE₁).mp hmbu_inv

/-! ## Axiom checks (18 public theorems) -/

#print axioms lexCellWidth_at
#print axioms lexDomMask_at
#print axioms lexDomMask_isBool
#print axioms lexDomMask_isTransitive
#print axioms lexDomMask_forbidden_iff
#print axioms compSum_lexCellWidth_row
#print axioms compProdGLOrder_lexCellWidth
#print axioms maskedColRows_lexDomMask
#print axioms maskedUpperArea_lexDomMask
#print axioms maskedBlockUpper_twoFlag_card
#print axioms conjugate_mul_compat
#print axioms conjugate_frameInverse
#print axioms rank_conjInd_eq
#print axioms compSum_twoFlag_eq_iter
#print axioms blockOf_twoFlag_eq_colCellIdx
#print axioms twoFlagJointStabInd_eq_one_iff
#print axioms twoFlag_joint_stabilizer_card
#print axioms twoFlag_joint_stabilizer_inv

end LeanProofs.IPRA.Algebra.FiniteFields.TwoFlagStabilizer
