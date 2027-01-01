import IPRADerivations.Algebra.FiniteFields.FiniteFieldStandardFlag
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.PacketGramReadout

/-! # Rational allowed-packet Gram matrix and grouped packet budgets on `GL_N(𝔽_p)`

General finite-field / cyclic-algebra bridge (`0` direct or transitive `GRH/` file imports;
`0` `sorryAx`; standard Lean axioms `[propext, Classical.choice, Quot.sound]`; default
`maxHeartbeats`) connecting `FiniteFieldStandardFlag` (Wave 93) to `PacketGramReadout` and
`Analysis.RationalArithmetic`:

1. **Section 1 — Signed-integer to normalized-rational bridge & `swapZero` bijection**:
   - `ztToRat`, `ztToRat_wellFormed`, `ztToRat_ofNat`, `ztToRat_zero`, `ztToRat_congr`,
     `ztToRat_add`, `ztToRat_mul`, `ztToRat_sum`, `ztToRat_of_cleared_eq`
   - `swapZeroBody`, `swapZero_zero`, `swapZero_target`, `swapZero_other`, `swapZero_lt`,
     `swapZero_invol`, `swapZero_permutes`, `rationalSum_swapZero`
2. **Section 2 — Normalized `GL_N(𝔽_p)` rational Gram dichotomy & identity evaluation**:
   - `parabolicStabOrder_pos`, `parabolicStabOrder_congr_width`
   - `mulRightBody`, `mulRightBody_at`, `rationalSum_mul_right`
   - `normInducedFlagPrimary`, `normGramBody_at`, `normInducedFlagPrimary_at_unit`
   - `normInducedFlagPrimary_at_unit_zero_of_non_linear`
   - `stdFlag_norm_gram_dichotomy`
3. **Section 3 — Scalar-scaled cyclic vectors & `E_L`-projected Gram dichotomy on `GL_N(𝔽_p)`**:
   - `scaledCyclicBody`, `scaledCyclicBody_at`, `scaledCyclicBody_unitInvariantAll`
   - `ratProdBody`, `ratProdBody_at`, `cyclicPairingSum_scaledCyclic_mul_projector`
   - `normInducedFlagPrimaryBody`, `normInducedFlagPrimaryBody_at`, `stdFlag_cyclic_gram_dichotomy`
4. **Section 4 — Identity-at-zero reindexing & `GL_N(𝔽_p)` grouped packet budgets**:
   - `reindexUnitRow`, `reindexUnitRow_at`, `reindexUnitRow_at_zero`, `reindexUnitRow_unitInvariantAll`
   - `readoutGramSum_reindexUnitRow`, `cyclicPairingSum_reindexUnitRow_mul_projector`
   - `gl_grouped_packet_budget`, `gl_degree_weighted_packet_budget`
-/

set_option autoImplicit false

open private clearFactor_prod_one_le
  from IPRADerivations.Algebra.FiniteFields.FiniteFieldFlagOrderIndependence
open private noMatchBody_at noMatch_of_zero matchMap_spec_of_noMatch_zero matchMap_into_and_inj
  valid_and_pos_of_spec labelWidthBody_at labelWidth_injective spec_stdFlag_to_flag
  isPermPair_of_range_inj
  from IPRADerivations.Algebra.FiniteFields.FiniteFieldStandardFlag
open private zt_eq_refl zt_eq_symm zt_eq_trans zt_mul_congr zt_eq_mul_zero_right inducedPairZB_val
  from IPRADerivations.Algebra.FiniteFields.FiniteFieldInducedFlagFunctions
open private subst_rationalUnitInvariant rationalScale_zero_vec subst_unitInvariantAll
  rationalUnitInvariant_congr readoutGramBody_at rowAt_at
  rowUnitInvAll subst_rowUnitInvAll rowUnitInvAll_at rowOrthAll subst_rowOrthAll rowOrthAll_at
  from IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.PacketGramReadout

namespace LeanProofs.IPRA.Algebra.FiniteFields.AllowedPacketBudget

open_ipra
open LeanProofs.IPRA.Common (one_le_two one_le_mul pos_of_one_le one_le_of_pos)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField (valid subst_valid)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
  (size subst_size unit subst_unit unit_lt)
open LeanProofs.IPRA.Algebra.FiniteFields.StandardFlag
  (stdFlag stdFlagData stdFlag_isFlag stdFlag_stepWidth_eq
   inducedFlagPrimary_stdFlag_at_unit_parabolic
   flagPrimaryProd_stdFlag_at_unit_zero_of_non_linear
   inducedFlagPrimary_orthogonal_of_missing_pair
   stdFlag_inducedFlagPrimary_gram_dichotomy
   eqMatchBit noMatchBody matchMapBody labelWidthBody)
open LeanProofs.IPRA.Algebra.FiniteFields.InducedFlagFunctions
  (inducedFlagPrimary subst_inducedFlagPrimary inducedFlagData subst_inducedFlagData
   inducedPairZB)
open LeanProofs.IPRA.Algebra.FiniteFields.ParabolicOrbit
  (flagStepWidth flagData subst_flagData)
open LeanProofs.IPRA.Algebra.FiniteFields.TwoFlagPrimaryPairing
  (flagStepWidthVal subst_flagStepWidthVal flagPrimaryProd subst_flagPrimaryProd)
open LeanProofs.IPRA.Algebra.FiniteFields.TwoFlagPairingEvaluation (canonPair)
open LeanProofs.IPRA.Algebra.FiniteFields.BlockDiagFactorization (clearFactor)
open LeanProofs.IPRA.Algebra.FiniteFields.FlagOrderIndependence
  (isPermPair matchWidths parabolicStabOrder_perm_eq)
open LeanProofs.IPRA.Combinatorics.ParabolicFlags
  (compSum compProdGLOrder compGLBody_at upperArea
   qMultinomial parabolicStabOrder glOrder subst_glOrder)
open LeanProofs.IPRA.Combinatorics.TwoFlagStabilizer (glOrder_pos)
open LeanProofs.IPRA.Foundations.BoundedInverse (boundedInjective)
open LeanProofs.IPRA.Foundations.BoundedReflection (exB wit ex_cases ex_elim eqb_cases eq_of_eqb one_ne_zero)
open LeanProofs.IPRA.Algebra.FiniteAlgebra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.RationalSupMetric
  (numeratorOf denominatorOf)
open LeanProofs.IPRA.Analysis.RationalArithmetic
  (add subst_add multiply subst_multiply negative recode)
open LeanProofs.IPRA.Analysis.RationalAlgebra
  (add_congr multiply_congr add_commutative add_associative
   multiply_commutative multiply_associative multiply_add)
open LeanProofs.IPRA.Analysis.RationalGaussianEmbedding (scalarZero scalarOne)
open LeanProofs.IPRA.Analysis.RationalPrimeValuation (nonzero)
open LeanProofs.IPRA.Analysis.RationalDivision
  (divide subst_divide divide_congr subtract
   reciprocal positive positive_nonzero
   multiply_zero_left multiply_zero_right multiply_one_left multiply_one_right
   multiply_reciprocal_left multiply_reciprocal_right reciprocal_of_mul_eq_one)
open LeanProofs.IPRA.Analysis.RationalNormalForm
  (wellFormed normalize_fixed_point normalize_well_formed)
open LeanProofs.IPRA.Analysis.RationalIntegerNormalization
  (integerCode integerCode_congr)
open LeanProofs.IPRA.Analysis.RationalSignedInteger
  (natCode subst_natCode natCode_represents natCode_congr natCode_add natCode_multiply
   normalize_one normalize_one_add normalize_one_mul)
open LeanProofs.IPRA.Analysis.RationalFiniteSum (term)
open LeanProofs.IPRA.Analysis.RationalPermutationSum (permutes reindexes)
open LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan
  (rationalProjector subst_rationalProjector rationalUnitInvariant
   projectorReadout subst_projectorReadout cyclicPairingSum subst_cyclicPairingSum
   readoutGramSum subst_readoutGramSum unitInvariantAll
   rowAt groupedRow grouped_packet_budget_of_projected_gram
   projectorReadout_of_proj_eq projectorReadout_scale projectorReadout_zero
   rationalScale_unitInvariant cyclicPairingSum_mul_projector)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Private substitution and arithmetic helpers -/

private theorem subst_one_local {k r : ℕ} (σ : Fin k → PTm r) :
    Syn.subst σ (one : PTm k) = one := by
  simp [one]

private theorem subst_eqb_local {k r : ℕ} (σ : Fin k → PTm r) (a b : PTm k) :
    Syn.subst σ (eqb a b) = eqb (Syn.subst σ a) (Syn.subst σ b) := by
  simp [eqb]

private theorem subst_pw_local {k r : ℕ} (σ : Fin k → PTm r) (a b : PTm k) :
    Syn.subst σ (pw a b) = pw (Syn.subst σ a) (Syn.subst σ b) := by
  simp [pw]

private theorem subst_stdFlagData_local {k r : ℕ} (σ : Fin k → PTm r) (p N x : PTm k) :
    Syn.subst σ (stdFlagData p N x) = stdFlagData (Syn.subst σ p) (Syn.subst σ N) (Syn.subst σ x) := by
  simp [stdFlagData, subst_pairT]

private theorem subst_compSum_local {k r : ℕ} (σ : Fin k → PTm r) (w : PTm 2) (m x : PTm k) :
    Syn.subst σ (compSum w m x) = compSum w (Syn.subst σ m) (Syn.subst σ x) := by
  simp [compSum]

private theorem subst_upperArea_local {k r : ℕ} (σ : Fin k → PTm r) (w : PTm 2) (m x : PTm k) :
    Syn.subst σ (upperArea w m x) = upperArea w (Syn.subst σ m) (Syn.subst σ x) := by
  simp [upperArea]

private theorem subst_compProdGLOrder_local {k r : ℕ} (σ : Fin k → PTm r) (w : PTm 2) (Q m x : PTm k) :
    Syn.subst σ (compProdGLOrder w Q m x) =
      compProdGLOrder w (Syn.subst σ Q) (Syn.subst σ m) (Syn.subst σ x) := by
  simp [compProdGLOrder, subst_pairT]

private theorem subst_parabolicStabOrder_local {k r : ℕ} (σ : Fin k → PTm r) (w : PTm 2) (Q m x : PTm k) :
    Syn.subst σ (parabolicStabOrder w Q m x) =
      parabolicStabOrder w (Syn.subst σ Q) (Syn.subst σ m) (Syn.subst σ x) := by
  simp [parabolicStabOrder, PTm.subst_mul, subst_upperArea_local,
    subst_compProdGLOrder_local]

private theorem subst_qMultinomial_local {k r : ℕ} (σ : Fin k → PTm r) (w : PTm 2) (Q m x : PTm k) :
    Syn.subst σ (qMultinomial w Q m x) =
      qMultinomial w (Syn.subst σ Q) (Syn.subst σ m) (Syn.subst σ x) := by
  simp [qMultinomial, subst_pairT]

private theorem subst_exB_local {k r : ℕ} (σ : Fin k → PTm r) (f : PTm 2) (b z : PTm k) :
    Syn.subst σ (exB f b z) = exB f (Syn.subst σ b) (Syn.subst σ z) := by
  simp [exB]

private theorem subst_integerCode_local {k r : ℕ} (σ : Fin k → PTm r) (z : ZT k) :
    Syn.subst σ (integerCode z) = integerCode (ZT.subst σ z) := by
  simp [integerCode]

private theorem subst_inst_shift_local {k : ℕ} (a : PTm k) (u : PTm k) :
    Syn.subst (Syn.inst a) (Syn.shift u) = u := by
  rw [Syn.shift, Syn.subst_subst]
  have h : (fun i : Fin k => Syn.subst (Syn.inst a) (var i.succ)) = Syn.var := by
    funext i; rfl
  rw [h, Syn.subst_id]

private theorem subst_up_shift_raw {k : ℕ} (u : PTm k) :
    Syn.subst (Syn.up (fun i : Fin k => (var i.succ : PTm (k + 1))))
      (Syn.subst (fun i : Fin k => (var i.succ : PTm (k + 1))) u) =
    Syn.shift (Syn.subst (fun i : Fin k => (var i.succ : PTm (k + 1))) u) :=
  Syn.subst_up_shift (fun i : Fin k => (var i.succ : PTm (k + 1))) u

private theorem subst_up_shift_local {k : ℕ} (u : PTm k) :
    Syn.subst (Syn.up (fun i : Fin k => (var i.succ : PTm (k + 1)))) (Syn.shift u) =
      Syn.shift (Syn.shift u) :=
  Syn.subst_up_shift (fun i : Fin k => (var i.succ : PTm (k + 1))) u

private theorem eqb_self_one (a : PTm n) : Γ ⊢[PRAAx] eqb a a ≐ one :=
  eqb_of_eq (.eqRefl a)

private theorem eqb_zero_of_ne {a b : PTm n} (h : Γ ⊢[PRAAx] neg (a ≐ b)) :
    Γ ⊢[PRAAx] eqb a b ≐ zero := by
  refine .orE (eqb_cases a b) Prf.hyp0 ?_
  exact .botE _ (h.wk.impE (eq_of_eqb Prf.hyp0))

private theorem natCode_zero_eq_scalarZero :
    Γ ⊢[PRAAx] (natCode zero : PTm n) ≐ scalarZero :=
  .eqRefl _

private theorem natCode_pos_of_one_le {a : PTm n} (ha : Γ ⊢[PRAAx] le one a) :
    Γ ⊢[PRAAx] positive (natCode a) := by
  unfold positive
  have hr := ZT.toZ_eq (natCode_represents (Γ := Γ) a)
  have hden1 : Γ ⊢[PRAAx] denominatorOf (natCode a) ≐ one :=
    (congrSucc (congrSnd (normalize_one (ZT.ofNat a)))).eqTrans (congrSucc (snd_pair _ zero))
  have hsub : Γ ⊢[PRAAx] a ≐ one + monus a one := eq_add_of_le ha
  have hnum : Γ ⊢[PRAAx] (numeratorOf (natCode a)).neg + (one + monus a one) ≐
      (numeratorOf (natCode a)).pos := by
    refine Q.exact (Groth.ι_injective ?_)
    have hsubq := natEq hsub
    simp only [ZT.toZ_mul, ZT.toZ_ofNat, natEq hden1] at hr
    simp only [ZT.toZ, one, Q.mk_add, Q.mk_succ, Q.mk_zero, map_add, map_one, map_zero] at hr hsubq ⊢
    linear_combination hr - hsubq
  have h1 : Γ ⊢[PRAAx] succ (numeratorOf (natCode a)).neg ≐ (numeratorOf (natCode a)).neg + one :=
    ((add_succ _ zero).eqTrans (congrSucc (add_zero _))).eqSymm
  have h2 : Γ ⊢[PRAAx] le ((numeratorOf (natCode a)).neg + one)
      ((numeratorOf (natCode a)).neg + (one + monus a one)) :=
    add_le_add_left _ (le_add_right one (monus a one))
  exact le_congr h1.eqSymm hnum h2

private theorem natCode_nonzero_of_one_le {a : PTm n} (ha : Γ ⊢[PRAAx] le one a) :
    Γ ⊢[PRAAx] nonzero (natCode a) :=
  positive_nonzero (natCode_pos_of_one_le ha)

private theorem prod_one_le_of_all {f : PTm 2} {r z : PTm n}
    (hall : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift r) ⟶ le one (inst2 f (var 0) (Syn.shift z)))) :
    Γ ⊢[PRAAx] le one (ap2 (prodF f) r z) := by
  have hgen : ∀ k : PTm n, Γ ⊢[PRAAx] le k r ⟶ le one (ap2 (prodF f) k z) := by
    intro k
    ipra_induct k using [Fm.subst_imp, subst_le, subst_one_local, subst_ap2]
    · refine .impI ?_
      exact le_congr (.eqRefl one) (prod_zero f z).eqSymm (le_refl one)
    · ipra_step [ih] with [hall] using [Fm.subst_imp, subst_le, subst_one_local, subst_ap2, subst_inst2]
      ipra_scope j sh Δ0 shifting [z]
      refine .impI ?_
      let r' := sh r
      let Δ := le (succ j) r' :: Δ0
      have hlt_j : Δ ⊢[PRAAx] lt j r' := Prf.hyp0
      have hle_j : Δ ⊢[PRAAx] le j r' := le_trans (le_succ_self j) hlt_j
      have hih' : Δ ⊢[PRAAx] le one (ap2 (prodF f) j z') :=
        (Prf.wk (ψ := le (succ j) r') ih).impE hle_j
      have hq := Prf.allE j (Prf.wk (ψ := le (succ j) r') hall)
      simp only [Fm.subst_imp, subst_lt, subst_le, subst_one_local, subst_inst2,
        Syn.subst_var, Syn.inst_zero, subst_up_shift_raw, subst_inst_shift_local] at hq
      exact le_congr (.eqRefl one) (prod_succ f j z').eqSymm (Common.one_le_mul _ _ hih' (hq.impE hlt_j))
  exact (hgen r).impE (le_refl r)

private theorem compProdGLOrder_pos (w : PTm 2) {p r x : PTm n} (h2 : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] le one (compProdGLOrder w p r x) := by
  unfold compProdGLOrder
  refine prod_one_le_of_all ?_
  ipra_enter [_hi] with [h2] using [subst_lt, subst_le, subst_one_local, subst_inst2, subst_pairT]
  exact le_congr (.eqRefl one) (compGLBody_at w (Syn.shift p) (Syn.shift x) (var 0)).eqSymm
    (glOrder_pos h2 _)

/-! ## Section 1 — `ZT` to normalized rational bridge & `swapZero` bijection -/

/-- Canonical embedding of an embedded signed integer `z : ZT n` into normalized rationals. -/
def ztToRat (z : ZT n) : PTm n := integerCode z

theorem subst_ztToRat {k r : ℕ} (σ : Fin k → PTm r) (z : ZT k) :
    Syn.subst σ (ztToRat z) = ztToRat (ZT.subst σ z) :=
  subst_integerCode_local σ z

theorem ztToRat_wellFormed (z : ZT n) : Γ ⊢[PRAAx] wellFormed (ztToRat z) := by
  unfold ztToRat integerCode
  have hwf := normalize_well_formed (Γ := Γ) z one (le_refl one)
  ipra_rw [normalize_one z] at hwf using [RationalNormalForm.subst_wellFormed]
  exact hwf

/-- `ztToRat` agrees with `natCode` on nonnegative integers `ZT.ofNat a`. -/
theorem ztToRat_ofNat (a : PTm n) : Γ ⊢[PRAAx] ztToRat (ZT.ofNat a) ≐ natCode a :=
  (normalize_one (ZT.ofNat a)).eqSymm

/-- `ztToRat` maps `0` to `natCode 0`. -/
theorem ztToRat_zero : Γ ⊢[PRAAx] ztToRat (ZT.ofNat zero : ZT n) ≐ natCode zero :=
  ztToRat_ofNat zero

/-- `ztToRat` respects `ZT.eq`. -/
theorem ztToRat_congr {z₁ z₂ : ZT n} (h : Γ ⊢[PRAAx] ZT.eq z₁ z₂) :
    Γ ⊢[PRAAx] ztToRat z₁ ≐ ztToRat z₂ :=
  integerCode_congr h

/-- `ztToRat` preserves addition. -/
theorem ztToRat_add (z₁ z₂ : ZT n) :
    Γ ⊢[PRAAx] add (ztToRat z₁) (ztToRat z₂) ≐ ztToRat (z₁ + z₂) :=
  (add_congr (normalize_one z₁).eqSymm (normalize_one z₂).eqSymm).eqTrans
    ((normalize_one_add z₁ z₂).eqTrans (normalize_one (z₁ + z₂)))

/-- `ztToRat` preserves multiplication. -/
theorem ztToRat_mul (z₁ z₂ : ZT n) :
    Γ ⊢[PRAAx] multiply (ztToRat z₁) (ztToRat z₂) ≐ ztToRat (z₁ * z₂) :=
  (multiply_congr (normalize_one z₁).eqSymm (normalize_one z₂).eqSymm).eqTrans
    ((normalize_one_mul z₁ z₂).eqTrans (normalize_one (z₁ * z₂)))

/-- Summand body translating a `ZB` signed-integer term to its normalized rational code. -/
def ztToRatBody (f : ZB) : PTm 2 :=
  ztToRat (ZT.mk (inst2 f.pos (var 0) (var 1)) (inst2 f.neg (var 0) (var 1)))

theorem ztToRatBody_at (f : ZB) (i x : PTm n) :
    Γ ⊢[PRAAx] inst2 (ztToRatBody f) i x ≐ ztToRat (f.val i x) := by
  change Γ ⊢[PRAAx] Syn.subst ![i, x] (ztToRatBody f) ≐ _
  simp only [ztToRatBody, subst_ztToRat, ZT.subst, subst_inst2,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, ZB.val]
  exact .eqRefl _

private theorem sum_zero_natCode (A : PTm 2) (x : PTm n) :
    Γ ⊢[PRAAx] RationalFiniteSum.sum A zero x ≐ natCode zero :=
  (RationalFiniteSum.sum_zero A x).eqTrans
    ((integerCode_congr (ZT.derive (by
      simp [ZT.natLit, ZT.ofNat, ZT.toZ, num, Q.mk_zero, map_zero]))).eqTrans
      (normalize_one (ZT.ofNat zero)).eqSymm)

/-- Bounded rational sums of `ztToRatBody f` agree with `ztToRat (f.sum N x)`. -/
theorem ztToRat_sum (f : ZB) (N x : PTm n) :
    Γ ⊢[PRAAx] RationalFiniteSum.sum (ztToRatBody f) N x ≐ ztToRat (f.sum N x) := by
  ipra_induct N using [RationalFiniteSum.subst_sum, subst_ztToRat, ZB.subst_sum]
  · refine (sum_zero_natCode (ztToRatBody f) x).eqTrans ((ztToRat_ofNat zero).eqSymm.eqTrans (ztToRat_congr (ZT.derive ?_)))
    have hp0 := natEq (sum_zero (Γ := Γ) f.pos x)
    have hn0 := natEq (sum_zero (Γ := Γ) f.neg x)
    simp only [ZB.sum, ZT.ofNat, ZT.toZ, hp0, hn0, Q.mk_zero, map_zero, sub_self]
  · ipra_step [ih] using [RationalFiniteSum.subst_sum, subst_ztToRat, ZB.subst_sum]
    ipra_scope k sh Δ0 shifting [x]
    have hstep := RationalFiniteSum.sum_succ (Γ := Δ0) (ztToRatBody f) k x'
    have hterm : Δ0 ⊢[PRAAx] term (ztToRatBody f) k x' ≐ ztToRat (f.val k x') := by
      unfold term; exact ztToRatBody_at f k x'
    have hadd := ztToRat_add (Γ := Δ0) (f.sum k x') (f.val k x')
    have hzb : Δ0 ⊢[PRAAx] ZT.eq (f.sum k x' + f.val k x') (f.sum (succ k) x') := by
      exact ZT.derive (by
        have hpos := natEq (sum_succ (Γ := Δ0) f.pos k x')
        have hneg := natEq (sum_succ (Γ := Δ0) f.neg k x')
        simp only [ZT.toZ_add]
        simp only [ZB.sum, ZB.val, ZT.toZ, hpos, hneg, Q.mk_add, map_add, inst2]
        ring)
    exact hstep.eqTrans ((add_congr ih hterm).eqTrans (hadd.eqTrans (ztToRat_congr hzb)))

/-- Clearing-denominator division lemma: if `C · z = M` in `ZT` and `1 ≤ C`, then
`ztToRat z ≐ divide (natCode M) (natCode C)`. -/
theorem ztToRat_of_cleared_eq {C M : PTm n} {z : ZT n}
    (hC : Γ ⊢[PRAAx] le one C)
    (heq : Γ ⊢[PRAAx] ZT.eq (ZT.ofNat C * z) (ZT.ofNat M)) :
    Γ ⊢[PRAAx] ztToRat z ≐ divide (natCode M) (natCode C) := by
  have hnz : Γ ⊢[PRAAx] nonzero (natCode C) := natCode_nonzero_of_one_le hC
  have hmul : Γ ⊢[PRAAx] multiply (natCode C) (ztToRat z) ≐ natCode M :=
    (multiply_congr (ztToRat_ofNat C).eqSymm (.eqRefl _)).eqTrans
      ((ztToRat_mul (ZT.ofNat C) z).eqTrans
        ((ztToRat_congr heq).eqTrans (ztToRat_ofNat M)))
  have hdiv : Γ ⊢[PRAAx] divide (natCode M) (natCode C) ≐
      multiply (reciprocal (natCode C)) (multiply (natCode C) (ztToRat z)) := by
    unfold divide
    exact (multiply_congr hmul.eqSymm (.eqRefl _)).eqTrans (multiply_commutative _ _)
  have hassoc : Γ ⊢[PRAAx]
      multiply (reciprocal (natCode C)) (multiply (natCode C) (ztToRat z)) ≐
      multiply (multiply (reciprocal (natCode C)) (natCode C)) (ztToRat z) :=
    (multiply_associative _ _ _).eqSymm
  have hinv := multiply_reciprocal_left (natCode C) hnz
  have hrec : Γ ⊢[PRAAx] recode (ztToRat z) ≐ ztToRat z :=
    normalize_fixed_point (ztToRat z) (ztToRat_wellFormed z)
  have hstep := (multiply_congr hinv (.eqRefl _)).eqTrans
    ((multiply_one_left (ztToRat z)).eqTrans hrec)
  exact (hdiv.eqTrans (hassoc.eqTrans hstep)).eqSymm

/-- Involution term swapping `0 ↔ u` and fixing every other natural number. -/
def swapZero (u a : PTm n) : PTm n :=
  eqb a zero * u + monus one (eqb a zero) * (monus one (eqb a u) * a)

/-- Two-variable body for `swapZero`: `var 0` is the index, `var 1` is the target `u`. -/
def swapZeroBody : PTm 2 := swapZero (var 1) (var 0)

theorem subst_swapZero {k r : ℕ} (σ : Fin k → PTm r) (u a : PTm k) :
    Syn.subst σ (swapZero u a) = swapZero (Syn.subst σ u) (Syn.subst σ a) := by
  simp [swapZero, PTm.subst_add, PTm.subst_mul, PTm.subst_monus, PTm.subst_zero]

theorem swapZeroBody_at (u a : PTm n) :
    inst2 swapZeroBody a u = swapZero u a := by
  change Syn.subst ![a, u] (swapZero (var 1) (var 0)) = _
  simp [subst_swapZero]

theorem swapZero_zero (u : PTm n) : Γ ⊢[PRAAx] swapZero u zero ≐ u := by
  unfold swapZero
  have h0 : Γ ⊢[PRAAx] eqb (zero : PTm n) zero ≐ one := eqb_self_one zero
  exact (congrAdd (congrMul h0 (.eqRefl u))
    (congrMul ((congrMonus (.eqRefl one) h0).eqTrans (monus_self one)) (.eqRefl _))).eqTrans
    ((congrAdd (one_mul u) (zero_mul _)).eqTrans (add_zero u))

theorem swapZero_target (u : PTm n) : Γ ⊢[PRAAx] swapZero u u ≐ zero := by
  refine .orE (eq_or_ne u zero) ?_ ?_
  · let Δ0 := (u ≐ zero) :: Γ
    have hu0 : Δ0 ⊢[PRAAx] u ≐ zero := Prf.hyp0
    have hsw : Δ0 ⊢[PRAAx] swapZero u u ≐ swapZero u zero := by
      ipra_rw [hu0] using [subst_swapZero]
    exact hsw.eqTrans ((swapZero_zero u).eqTrans hu0)
  · let Δ1 := neg (u ≐ zero) :: Γ
    unfold swapZero
    have hne0 : Δ1 ⊢[PRAAx] eqb u zero ≐ zero := eqb_zero_of_ne Prf.hyp0
    have hself : Δ1 ⊢[PRAAx] eqb u u ≐ one := eqb_self_one u
    have h2 : Δ1 ⊢[PRAAx] monus one (eqb u zero) * (monus one (eqb u u) * u) ≐ zero :=
      mul_eq_zero_of_right (mul_eq_zero_of_left
        ((congrMonus (.eqRefl one) hself).eqTrans (monus_self one)))
    exact (congrAdd (mul_eq_zero_of_left hne0) h2).eqTrans (zero_add zero)

theorem swapZero_other {u a : PTm n} (h0 : Γ ⊢[PRAAx] neg (a ≐ zero))
    (hu : Γ ⊢[PRAAx] neg (a ≐ u)) :
    Γ ⊢[PRAAx] swapZero u a ≐ a := by
  unfold swapZero
  have e0 : Γ ⊢[PRAAx] eqb a zero ≐ zero := eqb_zero_of_ne h0
  have eu : Γ ⊢[PRAAx] eqb a u ≐ zero := eqb_zero_of_ne hu
  exact (congrAdd (mul_eq_zero_of_left e0)
    (congrMul ((congrMonus (.eqRefl one) e0).eqTrans (monus_zero one))
      ((congrMul ((congrMonus (.eqRefl one) eu).eqTrans (monus_zero one)) (.eqRefl a)).eqTrans
        (one_mul a)))).eqTrans ((zero_add _).eqTrans (one_mul a))

theorem swapZero_lt {N u a : PTm n} (hu : Γ ⊢[PRAAx] lt u N) (ha : Γ ⊢[PRAAx] lt a N) :
    Γ ⊢[PRAAx] lt (swapZero u a) N := by
  refine .orE (eq_or_ne a zero) ?_ ?_
  · let Δ0 := (a ≐ zero) :: Γ
    have hsw : Δ0 ⊢[PRAAx] swapZero u a ≐ u := by
      have ha0 : Δ0 ⊢[PRAAx] a ≐ zero := Prf.hyp0
      have h1 : Δ0 ⊢[PRAAx] swapZero u a ≐ swapZero u zero := by
        ipra_rw [ha0] using [subst_swapZero]
      exact h1.eqTrans (swapZero_zero u)
    exact lt_congr hsw.eqSymm (.eqRefl N) hu.wk
  · refine .orE (eq_or_ne a u) ?_ ?_
    · let Δ1 := (a ≐ u) :: neg (a ≐ zero) :: Γ
      have hsw : Δ1 ⊢[PRAAx] swapZero u a ≐ zero := by
        have hau : Δ1 ⊢[PRAAx] a ≐ u := Prf.hyp0
        have h1 : Δ1 ⊢[PRAAx] swapZero u a ≐ swapZero u u := by
          ipra_rw [hau] using [subst_swapZero]
        exact h1.eqTrans (swapZero_target u)
      have h0N : Δ1 ⊢[PRAAx] lt zero N := lt_of_le_of_lt (zero_le u) hu.wk.wk
      exact lt_congr hsw.eqSymm (.eqRefl N) h0N
    · let Δ2 := neg (a ≐ u) :: neg (a ≐ zero) :: Γ
      have hsw := swapZero_other (Γ := Δ2) (Prf.hyp (List.Mem.tail _ (List.Mem.head _))) Prf.hyp0
      exact lt_congr hsw.eqSymm (.eqRefl N) ha.wk.wk

theorem swapZero_invol (u a : PTm n) : Γ ⊢[PRAAx] swapZero u (swapZero u a) ≐ a := by
  refine .orE (eq_or_ne a zero) ?_ ?_
  · let Δ0 := (a ≐ zero) :: Γ
    have ha0 : Δ0 ⊢[PRAAx] a ≐ zero := Prf.hyp0
    have hsw : Δ0 ⊢[PRAAx] swapZero u a ≐ u := by
      have h1 : Δ0 ⊢[PRAAx] swapZero u a ≐ swapZero u zero := by
        ipra_rw [ha0] using [subst_swapZero]
      exact h1.eqTrans (swapZero_zero u)
    have hsw2 : Δ0 ⊢[PRAAx] swapZero u (swapZero u a) ≐ swapZero u u := by
      ipra_rw [hsw] using [subst_swapZero]
    exact hsw2.eqTrans ((swapZero_target u).eqTrans ha0.eqSymm)
  · refine .orE (eq_or_ne a u) ?_ ?_
    · let Δ1 := (a ≐ u) :: neg (a ≐ zero) :: Γ
      have hau : Δ1 ⊢[PRAAx] a ≐ u := Prf.hyp0
      have hsw : Δ1 ⊢[PRAAx] swapZero u a ≐ zero := by
        have h1 : Δ1 ⊢[PRAAx] swapZero u a ≐ swapZero u u := by
          ipra_rw [hau] using [subst_swapZero]
        exact h1.eqTrans (swapZero_target u)
      have hsw2 : Δ1 ⊢[PRAAx] swapZero u (swapZero u a) ≐ swapZero u zero := by
        ipra_rw [hsw] using [subst_swapZero]
      exact hsw2.eqTrans ((swapZero_zero u).eqTrans hau.eqSymm)
    · let Δ2 := neg (a ≐ u) :: neg (a ≐ zero) :: Γ
      have hsw := swapZero_other (Γ := Δ2) (Prf.hyp (List.Mem.tail _ (List.Mem.head _))) Prf.hyp0
      have hsw2 : Δ2 ⊢[PRAAx] swapZero u (swapZero u a) ≐ swapZero u a := by
        ipra_congr (swapZero (var 0) (var 1) : PTm 2) with [.eqRefl u, hsw] using [subst_swapZero]
      exact hsw2.eqTrans hsw

/-- `swapZeroBody` is a bounded involution (hence permutation) on `[0, N)` whenever `u < N`. -/
theorem swapZero_permutes {N u : PTm n} (hu : Γ ⊢[PRAAx] lt u N) :
    Γ ⊢[PRAAx] permutes swapZeroBody swapZeroBody N u := by
  have hrange : Γ ⊢[PRAAx] GaussianRationalPermutationSum.boundedRange swapZeroBody N u := by
    unfold GaussianRationalPermutationSum.boundedRange
    ipra_enter [hi] with [hu] using [subst_lt, subst_inst2]
    rw [swapZeroBody_at]
    exact swapZero_lt hu hi
  have hinv : Γ ⊢[PRAAx] GaussianRationalPermutationSum.inverseLaw swapZeroBody swapZeroBody N u := by
    unfold GaussianRationalPermutationSum.inverseLaw
    ipra_enter [_hi] using [subst_lt, subst_inst2]
    rw [swapZeroBody_at, swapZeroBody_at]
    exact swapZero_invol (Syn.shift u) (var 0)
  exact .andI hrange (.andI hrange (.andI hinv hinv))

/-- Reindexing any bounded rational sum by `swapZero u` (for `u < N`) preserves the sum. -/
theorem rationalSum_swapZero (f : PTm 2) {N u x : PTm n} (hu : Γ ⊢[PRAAx] lt u N) :
    Γ ⊢[PRAAx] RationalFiniteSum.sum f N x ≐
      RationalFiniteSum.sum (inst2 f (swapZero (fstT (var 1)) (var 0)) (sndT (var 1)))
        N (pairT u x) := by
  refine RationalPermutationSum.sum_eq (p := swapZeroBody) (q := swapZeroBody) (z := u)
    (swapZero_permutes hu) ?_
  unfold reindexes
  ipra_enter [_hi] using [subst_lt, subst_inst2, subst_pairT, subst_fstT, subst_sndT]
  rw [swapZeroBody_at]
  change _ ⊢[PRAAx] inst2 f (swapZero (Syn.shift u) (var 0)) (Syn.shift x) ≐
    Syn.subst ![var 0, pairT (Syn.shift u) (Syn.shift x)]
      (inst2 f (swapZero (fstT (var 1)) (var 0)) (sndT (var 1)))
  simp only [subst_inst2, subst_swapZero, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_congr (inst2 f (swapZero (var 0) (var 1)) (var 2) : PTm 3)
    with [(fst_pair _ _).eqSymm, .eqRefl (var 0), (snd_pair _ _).eqSymm]
    using [subst_inst2, subst_swapZero]

/-! ## Section 2 — Normalized `GL_N(𝔽_p)` rational Gram dichotomy & identity evaluation -/

/-- Parabolic stabilizer order of any composition flag is at least `1` when `p ≥ 2`. -/
theorem parabolicStabOrder_pos (w : PTm 2) {p r x : PTm n} (h2 : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] le one (parabolicStabOrder w p r x) := by
  unfold parabolicStabOrder
  exact one_le_mul _ _ (pw_one_le (le_trans one_le_two h2) _) (compProdGLOrder_pos w h2)

/-- Congruence of `parabolicStabOrder` under pointwise equal step widths on `[0, r)`. -/
theorem parabolicStabOrder_congr_width {w₁ w₂ : PTm 2} {Q r x₁ x₂ : PTm n}
    (hQ : Γ ⊢[PRAAx] le one Q)
    (hw : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift r) ⟶
      inst2 w₁ (var 0) (Syn.shift x₁) ≐ inst2 w₂ (var 0) (Syn.shift x₂))) :
    Γ ⊢[PRAAx] parabolicStabOrder w₁ Q r x₁ ≐ parabolicStabOrder w₂ Q r x₂ := by
  have hperm : Γ ⊢[PRAAx] isPermPair (var 0) (var 0) r zero zero := by
    unfold isPermPair
    ipra_enter [hi] using [subst_lt, subst_inst2]
    exact .andI hi (.andI hi (.andI (.eqRefl _) (.eqRefl _)))
  have hmw : Γ ⊢[PRAAx] matchWidths w₁ w₂ (var 0) r x₁ x₂ zero := by
    unfold matchWidths
    ipra_enter [hi] with [hw] using [subst_lt, subst_inst2]
    have hq := Prf.allE (var 0) hw
    simp only [Fm.subst_imp, Fm.subst_eq, subst_lt, subst_inst2, Syn.subst_var, Syn.inst_zero,
      subst_up_shift_raw, subst_inst_shift_local] at hq
    exact hq.impE hi
  exact parabolicStabOrder_perm_eq hQ hperm hmw

/-- Normalized induced flag primary class function on `GL_N(𝔽_p)`:
`Φ_F(A) / |Stab(stdFlag w)|`, valued in normalized rationals. -/
def normInducedFlagPrimary (w dH : PTm 2) (p N r x zD A : PTm n) : PTm n :=
  divide
    (ztToRat (inducedFlagPrimary (stdFlag w) dH p N r (stdFlagData p N x) zD A))
    (natCode (parabolicStabOrder (flagStepWidth (stdFlag w)) p r (flagData p N (stdFlagData p N x))))

theorem subst_normInducedFlagPrimary {k m : ℕ} (σ : Fin k → PTm m)
    (w dH : PTm 2) (p N r x zD A : PTm k) :
    Syn.subst σ (normInducedFlagPrimary w dH p N r x zD A) =
      normInducedFlagPrimary w dH (Syn.subst σ p) (Syn.subst σ N) (Syn.subst σ r)
        (Syn.subst σ x) (Syn.subst σ zD) (Syn.subst σ A) := by
  simp [normInducedFlagPrimary, subst_divide, subst_ztToRat, subst_inducedFlagPrimary,
    subst_natCode, subst_parabolicStabOrder_local, subst_flagData]

/-- Summand body for the rational `GL_N(𝔽_p)` inner product of two normalized induced flag
primary class functions. -/
def normGramBody (wF wG dHF dHG : PTm 2) : PTm 2 :=
  let pN := fstT (var 1)
  let p := fstT pN
  let N := sndT pN
  let FG := sndT (var 1)
  let Fp := fstT FG
  let Gp := sndT FG
  let r := fstT Fp
  let xF := fstT (sndT Fp)
  let zDF := sndT (sndT Fp)
  let s := fstT Gp
  let xG := fstT (sndT Gp)
  let zDG := sndT (sndT Gp)
  multiply (normInducedFlagPrimary wF dHF p N r xF zDF (var 0))
    (normInducedFlagPrimary wG dHG p N s xG zDG (var 0))

/-- Packed parameter tuple for `normGramBody`. -/
def normGramData (p N r xF zDF s xG zDG : PTm n) : PTm n :=
  pairT (pairT p N) (pairT (pairT r (pairT xF zDF)) (pairT s (pairT xG zDG)))

theorem normGramBody_at (wF wG dHF dHG : PTm 2) (p N r xF zDF s xG zDG A : PTm n) :
    Γ ⊢[PRAAx] inst2 (normGramBody wF wG dHF dHG) A (normGramData p N r xF zDF s xG zDG) ≐
      multiply (normInducedFlagPrimary wF dHF p N r xF zDF A)
        (normInducedFlagPrimary wG dHG p N s xG zDG A) := by
  let z := normGramData p N r xF zDF s xG zDG
  have hp : Γ ⊢[PRAAx] fstT (fstT z) ≐ p := (congrFst (fst_pair _ _)).eqTrans (fst_pair _ _)
  have hN : Γ ⊢[PRAAx] sndT (fstT z) ≐ N := (congrSnd (fst_pair _ _)).eqTrans (snd_pair _ _)
  have hF : Γ ⊢[PRAAx] fstT (sndT z) ≐ pairT r (pairT xF zDF) :=
    (congrFst (snd_pair _ _)).eqTrans (fst_pair _ _)
  have hG : Γ ⊢[PRAAx] sndT (sndT z) ≐ pairT s (pairT xG zDG) :=
    (congrSnd (snd_pair _ _)).eqTrans (snd_pair _ _)
  have hr : Γ ⊢[PRAAx] fstT (fstT (sndT z)) ≐ r := (congrFst hF).eqTrans (fst_pair _ _)
  have hxF : Γ ⊢[PRAAx] fstT (sndT (fstT (sndT z))) ≐ xF :=
    (congrFst (congrSnd hF)).eqTrans ((congrFst (snd_pair _ _)).eqTrans (fst_pair _ _))
  have hzDF : Γ ⊢[PRAAx] sndT (sndT (fstT (sndT z))) ≐ zDF :=
    (congrSnd (congrSnd hF)).eqTrans ((congrSnd (snd_pair _ _)).eqTrans (snd_pair _ _))
  have hs : Γ ⊢[PRAAx] fstT (sndT (sndT z)) ≐ s := (congrFst hG).eqTrans (fst_pair _ _)
  have hxG : Γ ⊢[PRAAx] fstT (sndT (sndT (sndT z))) ≐ xG :=
    (congrFst (congrSnd hG)).eqTrans ((congrFst (snd_pair _ _)).eqTrans (fst_pair _ _))
  have hzDG : Γ ⊢[PRAAx] sndT (sndT (sndT (sndT z))) ≐ zDG :=
    (congrSnd (congrSnd hG)).eqTrans ((congrSnd (snd_pair _ _)).eqTrans (snd_pair _ _))
  change Γ ⊢[PRAAx] Syn.subst ![A, z] (normGramBody wF wG dHF dHG) ≐ _
  simp only [normGramBody, subst_multiply, subst_normInducedFlagPrimary,
    subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_congr (multiply
      (normInducedFlagPrimary wF dHF (var 0) (var 1) (var 2) (var 3) (var 4) (var 8))
      (normInducedFlagPrimary wG dHG (var 0) (var 1) (var 5) (var 6) (var 7) (var 8)) : PTm 9)
    with [hp, hN, hr, hxF, hzDF, hs, hxG, hzDG, .eqRefl A]
    using [subst_multiply, subst_normInducedFlagPrimary]

/-- Exact identity evaluation of `normInducedFlagPrimary`:
`normΦ_F(I_N) ≐ [N]_w · flagPrimaryProd (stdFlag w) dH I_N`. -/
theorem normInducedFlagPrimary_at_unit {w dH : PTm 2} {p N r x zD : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hsum : Γ ⊢[PRAAx] compSum w r x ≐ N) :
    Γ ⊢[PRAAx] normInducedFlagPrimary w dH p N r x zD (unit p N) ≐
      multiply (natCode (qMultinomial w p r x))
        (ztToRat (flagPrimaryProd (stdFlag w) dH p N r (stdFlagData p N x) (unit p N) zD)) := by
  let stab := parabolicStabOrder (flagStepWidth (stdFlag w)) p r (flagData p N (stdFlagData p N x))
  let qm := qMultinomial w p r x
  let fp := flagPrimaryProd (stdFlag w) dH p N r (stdFlagData p N x) (unit p N) zD
  have h1 : Γ ⊢[PRAAx] le one p := le_trans one_le_two hp.andE₁
  have hstab_eq : Γ ⊢[PRAAx] stab ≐ parabolicStabOrder w p r x := by
    refine parabolicStabOrder_congr_width h1 ?_
    ipra_enter [hi] with [hp, hsum]
      using [subst_lt, subst_flagStepWidthVal, subst_flagData, subst_stdFlagData_local, subst_compSum_local]
    exact stdFlag_stepWidth_eq hp hsum hi
  have hstab_pos : Γ ⊢[PRAAx] le one stab := parabolicStabOrder_pos _ hp.andE₁
  have hnz : Γ ⊢[PRAAx] nonzero (natCode stab) := natCode_nonzero_of_one_le hstab_pos
  have hu := inducedFlagPrimary_stdFlag_at_unit_parabolic (dH := dH) (zD := zD) hp hsum
  have hnum_eq : Γ ⊢[PRAAx]
      ztToRat (inducedFlagPrimary (stdFlag w) dH p N r (stdFlagData p N x) zD (unit p N)) ≐
      multiply (natCode stab) (multiply (natCode qm) (ztToRat fp)) := by
    refine (ztToRat_congr hu).eqTrans ?_
    refine (ztToRat_mul _ _).eqSymm.eqTrans ?_
    refine (multiply_congr ((ztToRat_ofNat _).eqTrans (natCode_congr
      (congrMul hstab_eq.eqSymm (.eqRefl qm)))) (.eqRefl _)).eqTrans ?_
    exact (multiply_congr (natCode_multiply stab qm).eqSymm (.eqRefl _)).eqTrans
      (multiply_associative _ _ _)
  unfold normInducedFlagPrimary
  refine (divide_congr hnum_eq (.eqRefl (natCode stab))).eqTrans ?_
  unfold divide
  have hreord : Γ ⊢[PRAAx]
      multiply (multiply (natCode stab) (multiply (natCode qm) (ztToRat fp))) (reciprocal (natCode stab)) ≐
      multiply (multiply (natCode qm) (ztToRat fp)) (multiply (natCode stab) (reciprocal (natCode stab))) :=
    (multiply_congr (multiply_commutative (natCode stab) (multiply (natCode qm) (ztToRat fp)))
      (.eqRefl (reciprocal (natCode stab)))).eqTrans
      (multiply_associative (multiply (natCode qm) (ztToRat fp)) (natCode stab) (reciprocal (natCode stab)))
  have hcancel : Γ ⊢[PRAAx]
      multiply (multiply (natCode qm) (ztToRat fp)) (multiply (natCode stab) (reciprocal (natCode stab))) ≐
      multiply (natCode qm) (ztToRat fp) :=
    (multiply_congr (.eqRefl _) (multiply_reciprocal_right (natCode stab) hnz)).eqTrans
      ((multiply_one_right _).eqTrans
        (normalize_fixed_point _ (RationalArithmetic.multiply_guard _ _)))
  exact hreord.eqTrans hcancel

/-- Vanishing of `normInducedFlagPrimary` at `I_N` whenever any active step carries a
non-linear primary label `(d, H) ≠ (1, p − 1)`. -/
theorem normInducedFlagPrimary_at_unit_zero_of_non_linear {w dH : PTm 2}
    {p N r x zD i : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hsum : Γ ⊢[PRAAx] compSum w r x ≐ N)
    (hv_all : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift r) ⟶
      valid (Syn.shift p) (fstT (inst2 dH (var 0) (Syn.shift zD))) (sndT (inst2 dH (var 0) (Syn.shift zD)))))
    (hi : Γ ⊢[PRAAx] lt i r) (hwi : Γ ⊢[PRAAx] le one (inst2 w i x))
    (hne : Γ ⊢[PRAAx] neg ((fstT (inst2 dH i zD) ≐ one) ⋏ (sndT (inst2 dH i zD) ≐ monus p one))) :
    Γ ⊢[PRAAx] normInducedFlagPrimary w dH p N r x zD (unit p N) ≐ natCode zero := by
  have hu := normInducedFlagPrimary_at_unit (dH := dH) (zD := zD) hp hsum
  have hz := flagPrimaryProd_stdFlag_at_unit_zero_of_non_linear hp hsum hv_all hi hwi hne
  exact hu.eqTrans ((multiply_congr (.eqRefl _) ((ztToRat_congr hz).eqTrans ztToRat_zero)).eqTrans
    ((multiply_congr (.eqRefl _) natCode_zero_eq_scalarZero).eqTrans
      ((multiply_zero_right _).eqTrans natCode_zero_eq_scalarZero.eqSymm)))

private theorem mul_divide_mul_eq (a b s₁ s₂ : PTm n)
    (h1 : Γ ⊢[PRAAx] nonzero s₁) (h2 : Γ ⊢[PRAAx] nonzero s₂) :
    Γ ⊢[PRAAx] multiply (divide a s₁) (divide b s₂) ≐
      multiply (multiply a b) (reciprocal (multiply s₁ s₂)) := by
  unfold divide
  have hprod_inv : Γ ⊢[PRAAx]
      multiply (multiply s₁ s₂) (multiply (reciprocal s₁) (reciprocal s₂)) ≐ scalarOne := by
    have hA : Γ ⊢[PRAAx]
        multiply (multiply s₁ s₂) (multiply (reciprocal s₁) (reciprocal s₂)) ≐
        multiply s₁ (multiply s₂ (multiply (reciprocal s₁) (reciprocal s₂))) :=
      multiply_associative s₁ s₂ (multiply (reciprocal s₁) (reciprocal s₂))
    have hB : Γ ⊢[PRAAx]
        multiply s₂ (multiply (reciprocal s₁) (reciprocal s₂)) ≐
        multiply (reciprocal s₁) (multiply s₂ (reciprocal s₂)) :=
      (multiply_associative s₂ (reciprocal s₁) (reciprocal s₂)).eqSymm.eqTrans
        ((multiply_congr (multiply_commutative s₂ (reciprocal s₁)) (.eqRefl (reciprocal s₂))).eqTrans
          (multiply_associative (reciprocal s₁) s₂ (reciprocal s₂)))
    have hC : Γ ⊢[PRAAx]
        multiply (reciprocal s₁) (multiply s₂ (reciprocal s₂)) ≐
        multiply (reciprocal s₁) scalarOne :=
      multiply_congr (.eqRefl (reciprocal s₁)) (multiply_reciprocal_right s₂ h2)
    have hD : Γ ⊢[PRAAx] multiply (reciprocal s₁) scalarOne ≐ recode (reciprocal s₁) :=
      multiply_one_right (reciprocal s₁)
    have hE : Γ ⊢[PRAAx]
        multiply s₁ (recode (reciprocal s₁)) ≐ multiply s₁ (reciprocal s₁) :=
      RationalDivision.multiply_recode_right s₁ (reciprocal s₁)
    exact hA.eqTrans ((multiply_congr (.eqRefl s₁) (hB.eqTrans (hC.eqTrans hD))).eqTrans
      (hE.eqTrans (multiply_reciprocal_right s₁ h1)))
  have hrec_mul : Γ ⊢[PRAAx]
      multiply (reciprocal s₁) (reciprocal s₂) ≐ reciprocal (multiply s₁ s₂) :=
    (normalize_fixed_point _ (RationalArithmetic.multiply_guard _ _)).eqSymm.eqTrans
      (reciprocal_of_mul_eq_one ((multiply_commutative _ _).eqTrans hprod_inv)).eqSymm
  have h1' : Γ ⊢[PRAAx]
      multiply (multiply a (reciprocal s₁)) (multiply b (reciprocal s₂)) ≐
      multiply a (multiply (reciprocal s₁) (multiply b (reciprocal s₂))) :=
    multiply_associative a (reciprocal s₁) (multiply b (reciprocal s₂))
  have h2' : Γ ⊢[PRAAx]
      multiply (reciprocal s₁) (multiply b (reciprocal s₂)) ≐
      multiply b (multiply (reciprocal s₁) (reciprocal s₂)) :=
    (multiply_associative (reciprocal s₁) b (reciprocal s₂)).eqSymm.eqTrans
      ((multiply_congr (multiply_commutative (reciprocal s₁) b) (.eqRefl (reciprocal s₂))).eqTrans
        (multiply_associative b (reciprocal s₁) (reciprocal s₂)))
  have h3' : Γ ⊢[PRAAx]
      multiply a (multiply b (multiply (reciprocal s₁) (reciprocal s₂))) ≐
      multiply (multiply a b) (multiply (reciprocal s₁) (reciprocal s₂)) :=
    (multiply_associative a b (multiply (reciprocal s₁) (reciprocal s₂))).eqSymm
  exact h1'.eqTrans ((multiply_congr (.eqRefl a) h2').eqTrans
    (h3'.eqTrans (multiply_congr (.eqRefl (multiply a b)) hrec_mul)))

/-- Summand body multiplying each term of a rational sequence `A` on the right by a constant `c`. -/
def mulRightBody (A : PTm 2) : PTm 2 :=
  multiply (inst2 A (var 0) (fstT (var 1))) (sndT (var 1))

theorem mulRightBody_at (A : PTm 2) (x c i : PTm n) :
    Γ ⊢[PRAAx] inst2 (mulRightBody A) i (pairT x c) ≐ multiply (inst2 A i x) c := by
  change Γ ⊢[PRAAx] Syn.subst ![i, pairT x c] (mulRightBody A) ≐ _
  simp only [mulRightBody, subst_multiply, subst_inst2, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact multiply_congr (congrInst2 A (.eqRefl i) (fst_pair x c)) (snd_pair x c)

/-- Factor a constant rational scalar `c` out of a bounded rational sum on the right. -/
theorem rationalSum_mul_right (A : PTm 2) (k x c : PTm n) :
    Γ ⊢[PRAAx] RationalFiniteSum.sum (mulRightBody A) k (pairT x c) ≐
      multiply (RationalFiniteSum.sum A k x) c := by
  ipra_induct k using [RationalFiniteSum.subst_sum, subst_multiply, subst_pairT]
  · exact (sum_zero_natCode _ _).eqTrans
      (natCode_zero_eq_scalarZero.eqTrans
        ((multiply_zero_left c).eqSymm.eqTrans
          (multiply_congr (sum_zero_natCode A x).eqSymm (.eqRefl c))))
  · ipra_step [ih] using [RationalFiniteSum.subst_sum, subst_multiply, subst_pairT]
    ipra_scope i sh Δ0 shifting [x, c]
    have hstep := RationalFiniteSum.sum_succ (Γ := Δ0) (mulRightBody A) i (pairT x' c')
    have ht : Δ0 ⊢[PRAAx] term (mulRightBody A) i (pairT x' c') ≐ multiply (term A i x') c' := by
      unfold term; exact mulRightBody_at A x' c' i
    have h1 := add_congr ih ht
    have hdist : Δ0 ⊢[PRAAx]
        add (multiply (RationalFiniteSum.sum A i x') c') (multiply (term A i x') c') ≐
        multiply (add (RationalFiniteSum.sum A i x') (term A i x')) c' :=
      (add_congr (multiply_commutative _ c') (multiply_commutative _ c')).eqTrans
        ((multiply_add c' _ _).eqSymm.eqTrans (multiply_commutative c' _))
    have h2 := multiply_congr (RationalFiniteSum.sum_succ (Γ := Δ0) A i x').eqSymm (.eqRefl c')
    exact hstep.eqTrans (h1.eqTrans (hdist.eqTrans h2))

private theorem normGramSum_factor (wF wG dHF dHG : PTm 2) {p N r xF zDF s xG zDG : PTm n}
    (hstabF_pos : Γ ⊢[PRAAx] le one (parabolicStabOrder (flagStepWidth (stdFlag wF)) p r (flagData p N (stdFlagData p N xF))))
    (hstabG_pos : Γ ⊢[PRAAx] le one (parabolicStabOrder (flagStepWidth (stdFlag wG)) p s (flagData p N (stdFlagData p N xG))))
    (k : PTm n) :
    let stabF := parabolicStabOrder (flagStepWidth (stdFlag wF)) p r (flagData p N (stdFlagData p N xF))
    let stabG := parabolicStabOrder (flagStepWidth (stdFlag wG)) p s (flagData p N (stdFlagData p N xG))
    Γ ⊢[PRAAx]
      RationalFiniteSum.sum (normGramBody wF wG dHF dHG) k (normGramData p N r xF zDF s xG zDG) ≐
      multiply (ztToRat ((inducedPairZB (stdFlag wF) (stdFlag wG) dHF dHG).sum k
        (pairT (inducedFlagData p N r (stdFlagData p N xF) zDF)
               (inducedFlagData p N s (stdFlagData p N xG) zDG))))
        (reciprocal (multiply (natCode stabF) (natCode stabG))) := by
  intro stabF stabG
  let zFG := pairT (inducedFlagData p N r (stdFlagData p N xF) zDF)
                   (inducedFlagData p N s (stdFlagData p N xG) zDG)
  let inv := reciprocal (multiply (natCode stabF) (natCode stabG))
  let fZB := inducedPairZB (stdFlag wF) (stdFlag wG) dHF dHG
  have hcongr : Γ ⊢[PRAAx]
      RationalFiniteSum.sum (normGramBody wF wG dHF dHG) k (normGramData p N r xF zDF s xG zDG) ≐
      RationalFiniteSum.sum (mulRightBody (ztToRatBody fZB)) k (pairT zFG inv) := by
    refine rational_sum_congr_bounded _ _ k _ _ ?_
    refine .allI (.impI ?_)
    let ΔA := lt (var 0) (Syn.shift k) :: Γ.map Fm.shift
    have hF_pos : ΔA ⊢[PRAAx] le one (Syn.shift stabF) := by
      simpa only [Fm.shift, subst_le, subst_one_local, Syn.shift] using hstabF_pos.shift.wk
    have hG_pos : ΔA ⊢[PRAAx] le one (Syn.shift stabG) := by
      simpa only [Fm.shift, subst_le, subst_one_local, Syn.shift] using hstabG_pos.shift.wk
    have htL := normGramBody_at (Γ := ΔA) wF wG dHF dHG
      (Syn.shift p) (Syn.shift N) (Syn.shift r) (Syn.shift xF) (Syn.shift zDF)
      (Syn.shift s) (Syn.shift xG) (Syn.shift zDG) (var 0)
    have hdiv := mul_divide_mul_eq (Γ := ΔA)
      (ztToRat (inducedFlagPrimary (stdFlag wF) dHF (Syn.shift p) (Syn.shift N) (Syn.shift r)
        (stdFlagData (Syn.shift p) (Syn.shift N) (Syn.shift xF)) (Syn.shift zDF) (var 0)))
      (ztToRat (inducedFlagPrimary (stdFlag wG) dHG (Syn.shift p) (Syn.shift N) (Syn.shift s)
        (stdFlagData (Syn.shift p) (Syn.shift N) (Syn.shift xG)) (Syn.shift zDG) (var 0)))
      (natCode (Syn.shift stabF)) (natCode (Syn.shift stabG))
      (natCode_nonzero_of_one_le hF_pos) (natCode_nonzero_of_one_le hG_pos)
    have hpair_val := (ztToRat_mul _ _).eqTrans (ztToRat_congr (zt_eq_symm
      (inducedPairZB_val (Γ := ΔA) (stdFlag wF) (stdFlag wG) dHF dHG
        (Syn.shift p) (Syn.shift N) (Syn.shift r) (stdFlagData (Syn.shift p) (Syn.shift N) (Syn.shift xF))
        (Syn.shift s) (stdFlagData (Syn.shift p) (Syn.shift N) (Syn.shift xG))
        (Syn.shift zDF) (Syn.shift zDG) (var 0))))
    have htR := (mulRightBody_at (Γ := ΔA) (ztToRatBody fZB) (Syn.shift zFG) (Syn.shift inv) (var 0)).eqTrans
      (multiply_congr (ztToRatBody_at fZB (var 0) (Syn.shift zFG)) (.eqRefl (Syn.shift inv)))
    have hmid : ΔA ⊢[PRAAx]
        multiply
          (normInducedFlagPrimary wF dHF (Syn.shift p) (Syn.shift N) (Syn.shift r) (Syn.shift xF) (Syn.shift zDF) (var 0))
          (normInducedFlagPrimary wG dHG (Syn.shift p) (Syn.shift N) (Syn.shift s) (Syn.shift xG) (Syn.shift zDG) (var 0)) ≐
        multiply (ztToRat (fZB.val (var 0) (Syn.shift zFG))) (Syn.shift inv) := by
      have hdiv' : ΔA ⊢[PRAAx]
          multiply
            (normInducedFlagPrimary wF dHF (Syn.shift p) (Syn.shift N) (Syn.shift r) (Syn.shift xF) (Syn.shift zDF) (var 0))
            (normInducedFlagPrimary wG dHG (Syn.shift p) (Syn.shift N) (Syn.shift s) (Syn.shift xG) (Syn.shift zDG) (var 0)) ≐
          multiply
            (multiply
              (ztToRat (inducedFlagPrimary (stdFlag wF) dHF (Syn.shift p) (Syn.shift N) (Syn.shift r)
                (stdFlagData (Syn.shift p) (Syn.shift N) (Syn.shift xF)) (Syn.shift zDF) (var 0)))
              (ztToRat (inducedFlagPrimary (stdFlag wG) dHG (Syn.shift p) (Syn.shift N) (Syn.shift s)
                (stdFlagData (Syn.shift p) (Syn.shift N) (Syn.shift xG)) (Syn.shift zDG) (var 0))))
            (Syn.shift inv) := by
        simpa only [normInducedFlagPrimary, stabF, stabG, inv, Syn.shift,
          subst_parabolicStabOrder_local, subst_flagData, subst_stdFlagData_local,
          RationalDivision.subst_reciprocal, subst_multiply, subst_natCode] using hdiv
      have hp' : ΔA ⊢[PRAAx]
          multiply
            (ztToRat (inducedFlagPrimary (stdFlag wF) dHF (Syn.shift p) (Syn.shift N) (Syn.shift r)
              (stdFlagData (Syn.shift p) (Syn.shift N) (Syn.shift xF)) (Syn.shift zDF) (var 0)))
            (ztToRat (inducedFlagPrimary (stdFlag wG) dHG (Syn.shift p) (Syn.shift N) (Syn.shift s)
              (stdFlagData (Syn.shift p) (Syn.shift N) (Syn.shift xG)) (Syn.shift zDG) (var 0))) ≐
          ztToRat (fZB.val (var 0) (Syn.shift zFG)) := by
        simpa only [fZB, zFG, Syn.shift, subst_pairT, subst_inducedFlagData, subst_stdFlagData_local] using hpair_val
      exact hdiv'.eqTrans (multiply_congr hp' (.eqRefl (Syn.shift inv)))
    simpa only [ΔA, normGramData, Syn.shift, subst_pairT] using htL.eqTrans (hmid.eqTrans htR.eqSymm)
  exact hcongr.eqTrans ((rationalSum_mul_right (ztToRatBody fZB) k zFG inv).eqTrans
    (multiply_congr (ztToRat_sum fZB k zFG) (.eqRefl inv)))

/-- In any matched branch (`r = s`, `C · pairZ = M · |GL_N| · stabF²`), the two parabolic
stabilizer orders agree: `stabF ≐ stabG`. -/
private theorem stdFlag_matched_stab_eq {wF wG dHF dHG multF multG : PTm 2}
    {p N r s xF xG zDF zDG zMF zMG : PTm n}
    (hp : Γ ⊢[PRAAx] prime p)
    (hsumF : Γ ⊢[PRAAx] compSum wF r xF ≐ N)
    (hsumG : Γ ⊢[PRAAx] compSum wG s xG ≐ N)
    (hsqfF : Γ ⊢[PRAAx] boundedInjective (canonPair dHF) r zDF)
    (hspecF : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift r) ⟶
      valid (Syn.shift p) (fstT (inst2 dHF (var 0) (Syn.shift zDF))) (sndT (inst2 dHF (var 0) (Syn.shift zDF))) ⋏
      neg (fstT (inst2 dHF (var 0) (Syn.shift zDF)) ≐ one ⋏ sndT (inst2 dHF (var 0) (Syn.shift zDF)) ≐ zero) ⋏
      le one (inst2 multF (var 0) (Syn.shift zMF)) ⋏
      inst2 wF (var 0) (Syn.shift xF) ≐ fstT (inst2 dHF (var 0) (Syn.shift zDF)) * inst2 multF (var 0) (Syn.shift zMF)))
    (hspecG : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift s) ⟶
      valid (Syn.shift p) (fstT (inst2 dHG (var 0) (Syn.shift zDG))) (sndT (inst2 dHG (var 0) (Syn.shift zDG))) ⋏
      neg (fstT (inst2 dHG (var 0) (Syn.shift zDG)) ≐ one ⋏ sndT (inst2 dHG (var 0) (Syn.shift zDG)) ≐ zero) ⋏
      le one (inst2 multG (var 0) (Syn.shift zMG)) ⋏
      inst2 wG (var 0) (Syn.shift xG) ≐ fstT (inst2 dHG (var 0) (Syn.shift zDG)) * inst2 multG (var 0) (Syn.shift zMG)))
    (hrs : Γ ⊢[PRAAx] r ≐ s)
    (hclr : Γ ⊢[PRAAx]
      ZT.eq
        (ZT.ofNat (ap2 (prodF (clearFactor (flagStepWidth (stdFlag wF)))) r (pairT p (flagData p N (stdFlagData p N xF)))) *
          (inducedPairZB (stdFlag wF) (stdFlag wG) dHF dHG).sum (size p N N)
            (pairT (inducedFlagData p N r (stdFlagData p N xF) zDF)
                   (inducedFlagData p N s (stdFlagData p N xG) zDG)))
        (ZT.ofNat (ap2 (prodF multF) r zMF * glOrder p N *
          (parabolicStabOrder (flagStepWidth (stdFlag wF)) p r (flagData p N (stdFlagData p N xF)) *
           parabolicStabOrder (flagStepWidth (stdFlag wF)) p r (flagData p N (stdFlagData p N xF)))))) :
    Γ ⊢[PRAAx]
      parabolicStabOrder (flagStepWidth (stdFlag wF)) p r (flagData p N (stdFlagData p N xF)) ≐
      parabolicStabOrder (flagStepWidth (stdFlag wG)) p s (flagData p N (stdFlagData p N xG)) := by
  let lwF := labelWidthBody wF dHF
  let lwG := labelWidthBody wG dHG
  let σ := matchMapBody lwF lwG
  let zP := pairT r (pairT (pairT xF zDF) (pairT xG zDG))
  have h1 : Γ ⊢[PRAAx] le one p := le_trans one_le_two hp.andE₁
  have hsumG_r : Γ ⊢[PRAAx] compSum wG r xG ≐ N := by
    ipra_rw [hrs] using [subst_compSum_local]; exact hsumG
  have hFF := stdFlag_isFlag (w := wF) hp hsumF
  have hFG := stdFlag_isFlag (w := wG) hp hsumG
  refine .orE (ex_cases (noMatchBody lwF lwG) r zP) ?_ ?_
  · let ψ0 := exB (noMatchBody lwF lwG) r zP ≐ zero
    let Δ0 := ψ0 :: Γ
    have hmi := matchMap_into_and_inj (f := lwF) (g := lwG) (r := r) (s := r) (x := pairT xF zDF) (y := pairT xG zDG) (labelWidth_injective hsqfF.wk) Prf.hyp0
    have hperm := isPermPair_of_range_inj hmi.andE₁ hmi.andE₂
    have hmw : Δ0 ⊢[PRAAx] matchWidths (flagStepWidth (stdFlag wF)) (flagStepWidth (stdFlag wG)) σ r
        (flagData p N (stdFlagData p N xF)) (flagData p N (stdFlagData p N xG)) zP := by
      unfold matchWidths
      have hp0 : Δ0 ⊢[PRAAx] prime p := hp.wk
      have hsumF0 : Δ0 ⊢[PRAAx] compSum wF r xF ≐ N := hsumF.wk
      have hsumG0 : Δ0 ⊢[PRAAx] compSum wG r xG ≐ N := hsumG_r.wk
      have h0 : Δ0 ⊢[PRAAx] exB (noMatchBody lwF lwG) r zP ≐ zero := Prf.hyp0
      ipra_enter [hi] with [hp0, hsumF0, hsumG0, h0]
        using [subst_lt, subst_flagStepWidthVal, subst_flagData, subst_stdFlagData_local,
               subst_compSum_local, subst_exB_local, subst_pairT]
      have h0_s : (lt (var 0) (Syn.shift r) :: Δ0.map Fm.shift) ⊢[PRAAx]
          exB (noMatchBody lwF lwG) (Syn.shift r)
            (pairT (Syn.shift r) (pairT (pairT (Syn.shift xF) (Syn.shift zDF)) (pairT (Syn.shift xG) (Syn.shift zDG)))) ≐ zero := by
        simpa only [zP, subst_exB_local, subst_pairT, Syn.shift] using h0
      have hsp := matchMap_spec_of_noMatch_zero (f := lwF) (g := lwG) h0_s hi
      have heq_p := (labelWidthBody_at wF dHF (var 0) _ _).eqSymm.eqTrans
        (hsp.andE₂.eqTrans (labelWidthBody_at wG dHG _ _ _))
      dsimp only [σ, zP, lwF, lwG] at hsp heq_p ⊢
      simp only [subst_pairT] at heq_p ⊢
      exact (stdFlag_stepWidth_eq hp0 hsumF0 hi).eqTrans
        (((snd_pair _ _).eqSymm.eqTrans ((congrSnd heq_p).eqTrans (snd_pair _ _))).eqTrans (stdFlag_stepWidth_eq hp0 hsumG0 hsp.andE₁).eqSymm)
    have hpeq := parabolicStabOrder_perm_eq h1.wk hperm hmw
    ipra_rw [hrs.wk.eqSymm] using [subst_parabolicStabOrder_local]
    exact hpeq
  · let ψ1 := exB (noMatchBody lwF lwG) r zP ≐ one
    let Δ1 := ψ1 :: Γ
    have hspF := spec_stdFlag_to_flag hp hsumF hspecF
    have hspG := spec_stdFlag_to_flag hp hsumG hspecG
    have hFG_r1 : Δ1 ⊢[PRAAx] TwoFlagBruhat.isFlag (stdFlag wG) p N r (stdFlagData p N xG) := by
      have h := hFG.wk (ψ := ψ1)
      ipra_rw [hrs.wk.eqSymm] at h using [TwoFlagBruhat.subst_isFlag]
      exact h
    have hspG_r : Δ1 ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift r) ⟶
        valid (Syn.shift p) (fstT (inst2 dHG (var 0) (Syn.shift zDG))) (sndT (inst2 dHG (var 0) (Syn.shift zDG))) ⋏
        neg (fstT (inst2 dHG (var 0) (Syn.shift zDG)) ≐ one ⋏ sndT (inst2 dHG (var 0) (Syn.shift zDG)) ≐ zero) ⋏
        le one (inst2 multG (var 0) (Syn.shift zMG)) ⋏
        flagStepWidthVal (stdFlag wG) (Syn.shift p) (Syn.shift N) (Syn.shift (stdFlagData p N xG)) (var 0) ≐
          fstT (inst2 dHG (var 0) (Syn.shift zDG)) * inst2 multG (var 0) (Syn.shift zMG)) := by
      have hspG' : Δ1 ⊢[PRAAx] _ := hspG.wk
      have hrs' : Δ1 ⊢[PRAAx] r ≐ s := hrs.wk
      ipra_enter [hi] with [hrs', hspG']
        using [subst_lt, subst_le, subst_valid, subst_fstT, subst_sndT, subst_inst2,
               subst_flagStepWidthVal, subst_stdFlagData_local, PTm.subst_mul, PTm.subst_zero, subst_one_local]
      have hq := Prf.allE (var 0) hspG'
      simp only [Fm.subst_imp, Fm.subst_and, neg, Fm.subst_bot, Fm.subst_eq, subst_lt, subst_le,
        subst_valid, subst_fstT, subst_sndT, subst_inst2, subst_flagStepWidthVal,
        subst_stdFlagData_local, PTm.subst_mul, PTm.subst_zero, subst_one_local,
        Syn.subst_var, Syn.inst_zero, subst_up_shift_raw, subst_inst_shift_local] at hq
      exact hq.impE (lt_congr (.eqRefl (var 0)) hrs' hi)
    have hw := ex_elim (noMatchBody lwF lwG) (Prf.hyp0 : Δ1 ⊢[PRAAx] _)
    let i₀ := wit (noMatchBody lwF lwG) r zP
    have hnm0 : Δ1 ⊢[PRAAx] exB (eqMatchBit lwF lwG) r (pairT i₀ (pairT (pairT xF zDF) (pairT xG zDG))) ≐ zero := by
      have hne0 : Δ1 ⊢[PRAAx] neg (monus one (exB (eqMatchBit lwF lwG) r (pairT i₀ (pairT (pairT xF zDF) (pairT xG zDG)))) ≐ zero) := by
        refine .impI ?_
        exact hw.andE₂.wk.impE ((noMatchBody_at lwF lwG i₀ r (pairT xF zDF) (pairT xG zDG)).eqTrans Prf.hyp0)
      exact .orE (ex_cases (eqMatchBit lwF lwG) r (pairT i₀ (pairT (pairT xF zDF) (pairT xG zDG)))) Prf.hyp0
        (.botE _ (hne0.wk.impE ((congrMonus (.eqRefl one) Prf.hyp0).eqTrans (le_refl one))))
    have hmiss_lw := noMatch_of_zero hnm0
    have hvpG := valid_and_pos_of_spec hspG_r
    have hmiss_pair : Δ1 ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift r) ⟶
        neg ((inst2 (canonPair dHF) (Syn.shift i₀) (Syn.shift zDF) ≐ inst2 (canonPair dHG) (var 0) (Syn.shift zDG)) ⋏
             (flagStepWidthVal (stdFlag wF) (Syn.shift p) (Syn.shift N) (Syn.shift (stdFlagData p N xF)) (Syn.shift i₀) ≐
              flagStepWidthVal (stdFlag wG) (Syn.shift p) (Syn.shift N) (Syn.shift (stdFlagData p N xG)) (var 0)))) := by
      ipra_enter [hj] with [hp.wk, hsumF.wk, hsumG_r.wk, hmiss_lw, hw]
        using [subst_lt, subst_flagStepWidthVal, subst_stdFlagData_local, subst_compSum_local]
      have hq := Prf.allE (var 0) hmiss_lw
      simp only [Fm.subst_imp, neg, Fm.subst_bot, Fm.subst_eq, subst_lt, subst_inst2,
        subst_pairT, Syn.subst_var, Syn.inst_zero, subst_up_shift_raw, subst_inst_shift_local] at hq
      have hwf0 := stdFlag_stepWidth_eq hp.wk hsumF.wk hw.andE₁
      have hwg0 := stdFlag_stepWidth_eq hp.wk hsumG_r.wk hj
      let φ := (inst2 (canonPair dHF) (Syn.shift i₀) (Syn.shift zDF) ≐
          inst2 (canonPair dHG) (var 0) (Syn.shift zDG)) ⋏
        (flagStepWidthVal (stdFlag wF) (Syn.shift p) (Syn.shift N)
            (stdFlagData (Syn.shift p) (Syn.shift N) (Syn.shift xF)) (Syn.shift i₀) ≐
          flagStepWidthVal (stdFlag wG) (Syn.shift p) (Syn.shift N)
            (stdFlagData (Syn.shift p) (Syn.shift N) (Syn.shift xG)) (var 0))
      refine .impI ?_
      have hhyp : (φ :: lt (var 0) (Syn.shift r) :: List.map Fm.shift Δ1) ⊢[PRAAx] φ := Prf.hyp0
      have hi0_eq : (φ :: lt (var 0) (Syn.shift r) :: List.map Fm.shift Δ1) ⊢[PRAAx]
          ap2 (Search.muF (Foundations.BoundedReflection.nB (noMatchBody lwF lwG)))
            (subst (fun i => var i.succ) r) (subst (fun i => var i.succ) zP) ≐ Syn.shift i₀ := by
        simp only [i₀, wit, Search.mu, Syn.shift, subst_ap2]; exact .eqRefl _
      have hwf1 := hwf0.wk (ψ := φ)
      ipra_rw [hi0_eq] at hwf1 using [subst_flagStepWidthVal, subst_inst2]
      have hw_eq := hwf1.eqSymm.eqTrans (hhyp.andE₂.eqTrans (hwg0.wk (ψ := φ)))
      have hpair_eq : (φ :: lt (var 0) (Syn.shift r) :: List.map Fm.shift Δ1) ⊢[PRAAx]
          pairT (inst2 (canonPair dHF) (Syn.shift i₀) (Syn.shift zDF)) (inst2 wF (Syn.shift i₀) (Syn.shift xF)) ≐
          pairT (inst2 (canonPair dHG) (var 0) (Syn.shift zDG)) (inst2 wG (var 0) (Syn.shift xG)) :=
        congrAdd (congrMul (congrAdd hhyp.andE₁ hw_eq) (congrAdd hhyp.andE₁ hw_eq)) hhyp.andE₁
      have hlw_eq := (labelWidthBody_at wF dHF (Syn.shift i₀) (Syn.shift xF) (Syn.shift zDF)).eqTrans
        (hpair_eq.eqTrans (labelWidthBody_at wG dHG (var 0) (Syn.shift xG) (Syn.shift zDG)).eqSymm)
      exact ((hq.impE hj).wk (ψ := φ)).impE hlw_eq
    have hz := inducedFlagPrimary_orthogonal_of_missing_pair hp.wk hFF.wk hFG_r1 hspF.wk hvpG.andE₂ hvpG.andE₁ hw.andE₁ hmiss_pair
    have hz_s : Δ1 ⊢[PRAAx] ZT.eq
        ((inducedPairZB (stdFlag wF) (stdFlag wG) dHF dHG).sum (size p N N)
          (pairT (inducedFlagData p N r (stdFlagData p N xF) zDF)
                 (inducedFlagData p N s (stdFlagData p N xG) zDG)))
        (ZT.ofNat zero) := by
      have harg : Δ1 ⊢[PRAAx]
          pairT (inducedFlagData p N r (stdFlagData p N xF) zDF)
                (inducedFlagData p N r (stdFlagData p N xG) zDG) ≐
          pairT (inducedFlagData p N r (stdFlagData p N xF) zDF)
                (inducedFlagData p N s (stdFlagData p N xG) zDG) := by
        ipra_congr (pairT (inducedFlagData (var 0) (var 1) (var 2) (stdFlagData (var 0) (var 1) (var 3)) (var 4))
                          (inducedFlagData (var 0) (var 1) (var 5) (stdFlagData (var 0) (var 1) (var 6)) (var 7)) : PTm 8)
          with [.eqRefl p, .eqRefl N, .eqRefl r, .eqRefl xF, .eqRefl zDF, hrs.wk, .eqRefl xG, .eqRefl zDG]
          using [subst_pairT, subst_inducedFlagData, subst_stdFlagData_local]
      have hz' := hz
      ipra_rw [harg] at hz' using [ZT.subst_eq, ZB.subst_sum]
      exact hz'
    have hM_pos : Δ1 ⊢[PRAAx] le one (ap2 (prodF multF) r zMF) :=
      prod_one_le_of_all (by
        ipra_enter [hi] with [hspecF.wk] using [subst_lt, subst_le, subst_one_local, subst_inst2]
        have hq := Prf.allE (var 0) hspecF.wk
        simp only [Fm.subst_imp, Fm.subst_and, neg, Fm.subst_bot, Fm.subst_eq, subst_lt, subst_le,
          subst_valid, subst_fstT, subst_sndT, subst_inst2, PTm.subst_mul, PTm.subst_zero,
          subst_one_local, Syn.subst_var, Syn.inst_zero, subst_up_shift_raw, subst_inst_shift_local] at hq
        exact (hq.impE hi).andE₂.andE₂.andE₁)
    have hstab_pos : Δ1 ⊢[PRAAx] le one (parabolicStabOrder (flagStepWidth (stdFlag wF)) p r (flagData p N (stdFlagData p N xF))) :=
      parabolicStabOrder_pos (flagStepWidth (stdFlag wF)) hp.wk.andE₁
    have hprod_pos : Δ1 ⊢[PRAAx] le one (ap2 (prodF multF) r zMF * glOrder p N *
        (parabolicStabOrder (flagStepWidth (stdFlag wF)) p r (flagData p N (stdFlagData p N xF)) *
         parabolicStabOrder (flagStepWidth (stdFlag wF)) p r (flagData p N (stdFlagData p N xF)))) :=
      one_le_mul _ _ (one_le_mul _ _ hM_pos (glOrder_pos hp.wk.andE₁ N))
        (one_le_mul _ _ hstab_pos hstab_pos)
    have hzero_rhs : Δ1 ⊢[PRAAx] ZT.eq (ZT.ofNat (ap2 (prodF multF) r zMF * glOrder p N *
        (parabolicStabOrder (flagStepWidth (stdFlag wF)) p r (flagData p N (stdFlagData p N xF)) *
         parabolicStabOrder (flagStepWidth (stdFlag wF)) p r (flagData p N (stdFlagData p N xF))))) (ZT.ofNat zero) :=
      zt_eq_trans (zt_eq_symm hclr.wk) (zt_eq_trans (zt_mul_congr zt_eq_refl hz_s)
        (zt_eq_mul_zero_right _))
    have hnat0 : Δ1 ⊢[PRAAx]
        ap2 (prodF multF) r zMF * glOrder p N *
          (parabolicStabOrder (flagStepWidth (stdFlag wF)) p r (flagData p N (stdFlagData p N xF)) *
           parabolicStabOrder (flagStepWidth (stdFlag wF)) p r (flagData p N (stdFlagData p N xF))) ≐ zero := by
      have hq := ZT.toZ_eq hzero_rhs
      simp only [ZT.toZ_ofNat] at hq
      exact Q.exact (Groth.ι_injective (by simpa [Q.mk_zero, map_zero] using hq))
    exact .botE _ (one_ne_zero _ (le_antisymm (le_congr (.eqRefl one) hnat0 hprod_pos) (zero_le one)))

/-- Exact rational Gram dichotomy for normalized standard-flag induced primary class functions
on `GL_N(𝔽_p)`: either the raw `GL_N(𝔽_p)` inner product vanishes (`natCode 0`), or `r = s`,
it equals `(∏ multF · |GL_N(𝔽_p)|) / (∏ clearFactor(wF))`, and the two normalized class functions
agree pointwise on all `A < size p N N`. -/
theorem stdFlag_norm_gram_dichotomy {wF wG dHF dHG multF multG : PTm 2}
    {p N r s xF xG zDF zDG zMF zMG : PTm n}
    (hp : Γ ⊢[PRAAx] prime p)
    (hsumF : Γ ⊢[PRAAx] compSum wF r xF ≐ N)
    (hsumG : Γ ⊢[PRAAx] compSum wG s xG ≐ N)
    (hsqfF : Γ ⊢[PRAAx] boundedInjective (canonPair dHF) r zDF)
    (hsqfG : Γ ⊢[PRAAx] boundedInjective (canonPair dHG) s zDG)
    (hspecF : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift r) ⟶
      valid (Syn.shift p) (fstT (inst2 dHF (var 0) (Syn.shift zDF))) (sndT (inst2 dHF (var 0) (Syn.shift zDF))) ⋏
      neg (fstT (inst2 dHF (var 0) (Syn.shift zDF)) ≐ one ⋏ sndT (inst2 dHF (var 0) (Syn.shift zDF)) ≐ zero) ⋏
      le one (inst2 multF (var 0) (Syn.shift zMF)) ⋏
      inst2 wF (var 0) (Syn.shift xF) ≐ fstT (inst2 dHF (var 0) (Syn.shift zDF)) * inst2 multF (var 0) (Syn.shift zMF)))
    (hspecG : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift s) ⟶
      valid (Syn.shift p) (fstT (inst2 dHG (var 0) (Syn.shift zDG))) (sndT (inst2 dHG (var 0) (Syn.shift zDG))) ⋏
      neg (fstT (inst2 dHG (var 0) (Syn.shift zDG)) ≐ one ⋏ sndT (inst2 dHG (var 0) (Syn.shift zDG)) ≐ zero) ⋏
      le one (inst2 multG (var 0) (Syn.shift zMG)) ⋏
      inst2 wG (var 0) (Syn.shift xG) ≐ fstT (inst2 dHG (var 0) (Syn.shift zDG)) * inst2 multG (var 0) (Syn.shift zMG))) :
    let C := ap2 (prodF (clearFactor (flagStepWidth (stdFlag wF)))) r (pairT p (flagData p N (stdFlagData p N xF)))
    let M := ap2 (prodF multF) r zMF
    Γ ⊢[PRAAx]
      (RationalFiniteSum.sum (normGramBody wF wG dHF dHG) (size p N N)
        (normGramData p N r xF zDF s xG zDG) ≐ natCode zero) ⋎
      ((r ≐ s) ⋏
        (RationalFiniteSum.sum (normGramBody wF wG dHF dHG) (size p N N)
          (normGramData p N r xF zDF s xG zDG) ≐ divide (natCode (M * glOrder p N)) (natCode C)) ⋏
        Fm.all (lt (var 0) (Syn.shift (size p N N)) ⟶
          normInducedFlagPrimary wF dHF (Syn.shift p) (Syn.shift N) (Syn.shift r)
            (Syn.shift xF) (Syn.shift zDF) (var 0) ≐
          normInducedFlagPrimary wG dHG (Syn.shift p) (Syn.shift N) (Syn.shift s)
            (Syn.shift xG) (Syn.shift zDG) (var 0))) := by
  intro C M
  let stabF := parabolicStabOrder (flagStepWidth (stdFlag wF)) p r (flagData p N (stdFlagData p N xF))
  let stabG := parabolicStabOrder (flagStepWidth (stdFlag wG)) p s (flagData p N (stdFlagData p N xG))
  let pairZ := (inducedPairZB (stdFlag wF) (stdFlag wG) dHF dHG).sum (size p N N)
    (pairT (inducedFlagData p N r (stdFlagData p N xF) zDF)
           (inducedFlagData p N s (stdFlagData p N xG) zDG))
  have hstabF_pos : Γ ⊢[PRAAx] le one stabF := parabolicStabOrder_pos _ hp.andE₁
  have hstabG_pos : Γ ⊢[PRAAx] le one stabG := parabolicStabOrder_pos _ hp.andE₁
  have hsum_factor := normGramSum_factor wF wG dHF dHG (p := p) (N := N) (r := r) (xF := xF) (zDF := zDF) (s := s) (xG := xG) (zDG := zDG) hstabF_pos hstabG_pos (size p N N)
  have hdich := stdFlag_inducedFlagPrimary_gram_dichotomy hp hsumF hsumG hsqfF hsqfG hspecF hspecG
  refine .orE hdich ?_ ?_
  · refine .orI₁ ?_
    let inv := reciprocal (multiply (natCode stabF) (natCode stabG))
    let ΔZ := ZT.eq pairZ (ZT.ofNat zero) :: Γ
    have hsf : ΔZ ⊢[PRAAx]
        RationalFiniteSum.sum (normGramBody wF wG dHF dHG) (size p N N)
          (normGramData p N r xF zDF s xG zDG) ≐ multiply (ztToRat pairZ) inv :=
      hsum_factor.wk
    have hz : ΔZ ⊢[PRAAx] ztToRat pairZ ≐ scalarZero :=
      (ztToRat_congr Prf.hyp0).eqTrans (ztToRat_zero.eqTrans natCode_zero_eq_scalarZero)
    exact hsf.eqTrans ((multiply_congr hz (.eqRefl inv)).eqTrans
      ((multiply_zero_left inv).eqTrans natCode_zero_eq_scalarZero.eqSymm))
  · let ψM := (r ≐ s) ⋏
        ZT.eq (ZT.ofNat C * pairZ) (ZT.ofNat (M * glOrder p N * (stabF * stabF))) ⋏
        Fm.all (lt (var 0) (Syn.shift (size p N N)) ⟶
          ZT.eq (inducedFlagPrimary (stdFlag wF) dHF (Syn.shift p) (Syn.shift N) (Syn.shift r)
            (Syn.shift (stdFlagData p N xF)) (Syn.shift zDF) (var 0))
            (inducedFlagPrimary (stdFlag wG) dHG (Syn.shift p) (Syn.shift N) (Syn.shift s)
              (Syn.shift (stdFlagData p N xG)) (Syn.shift zDG) (var 0)))
    let ΔM := ψM :: Γ
    have hmatch : ΔM ⊢[PRAAx] ψM := Prf.hyp0
    have hrs : ΔM ⊢[PRAAx] r ≐ s := hmatch.andE₁
    have hclr : ΔM ⊢[PRAAx] ZT.eq (ZT.ofNat C * pairZ) (ZT.ofNat (M * glOrder p N * (stabF * stabF))) :=
      hmatch.andE₂.andE₁
    have hord : ΔM ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (size p N N)) ⟶
        ZT.eq (inducedFlagPrimary (stdFlag wF) dHF (Syn.shift p) (Syn.shift N) (Syn.shift r)
          (Syn.shift (stdFlagData p N xF)) (Syn.shift zDF) (var 0))
          (inducedFlagPrimary (stdFlag wG) dHG (Syn.shift p) (Syn.shift N) (Syn.shift s)
            (Syn.shift (stdFlagData p N xG)) (Syn.shift zDG) (var 0))) :=
      hmatch.andE₂.andE₂
    have hstab_eq : ΔM ⊢[PRAAx] stabF ≐ stabG :=
      stdFlag_matched_stab_eq hp.wk hsumF.wk hsumG.wk hsqfF.wk hspecF.wk hspecG.wk hrs hclr
    have hC_pos : ΔM ⊢[PRAAx] le one C := clearFactor_prod_one_le _ hp.wk.andE₁
    have hrat_pair : ΔM ⊢[PRAAx] ztToRat pairZ ≐
        divide (natCode (M * glOrder p N * (stabF * stabF))) (natCode C) :=
      ztToRat_of_cleared_eq hC_pos hclr
    refine .orI₂ (.andI hrs (.andI ?_ ?_))
    · have hstabs_eq : ΔM ⊢[PRAAx] stabF * stabG ≐ stabF * stabF :=
        congrMul (.eqRefl stabF) hstab_eq.eqSymm
      have hnzSS : ΔM ⊢[PRAAx] nonzero (natCode (stabF * stabF)) :=
        natCode_nonzero_of_one_le (one_le_mul _ _ hstabF_pos.wk hstabF_pos.wk)
      exact (hsum_factor.wk (ψ := ψM)).eqTrans
        ((divide_congr hrat_pair ((natCode_multiply stabF stabG).eqTrans (natCode_congr hstabs_eq))).eqTrans
          (by
            unfold divide
            exact (multiply_associative _ _ _).eqTrans
              ((multiply_congr (.eqRefl _) (multiply_commutative _ _)).eqTrans
                ((multiply_associative _ _ _).eqSymm.eqTrans
                  (multiply_congr
                    ((multiply_congr (natCode_multiply (M * glOrder p N) (stabF * stabF)).eqSymm (.eqRefl _)).eqTrans
                      ((multiply_associative _ _ _).eqTrans
                        ((multiply_congr (.eqRefl _) (multiply_reciprocal_right _ hnzSS)).eqTrans
                          ((multiply_one_right (natCode (M * glOrder p N))).eqTrans
                            (normalize_fixed_point _ (normalize_well_formed (ZT.ofNat (M * glOrder p N)) one (le_refl one)))))))
                    (.eqRefl _))))))
    · refine .allI (.impI ?_)
      have hA : (lt (var 0) (Syn.shift (size p N N)) :: ΔM.map Fm.shift) ⊢[PRAAx]
          lt (var 0) (Syn.shift (size p N N)) := Prf.hyp0
      have hord' := Prf.wk (ψ := lt (var 0) (Syn.shift (size p N N))) (Prf.shift hord)
      simp only [Fm.shift, Fm.subst_all, Fm.subst_imp, ZT.subst_eq, subst_lt, subst_inducedFlagPrimary,
        Syn.subst_up_shift, Syn.subst_var, Syn.up_zero] at hord'
      have hq := Prf.allE (var 0) hord'
      simp only [Fm.subst_imp, ZT.subst_eq, subst_lt, subst_inducedFlagPrimary,
        Syn.subst_var, Syn.inst_zero, subst_inst_shift_local] at hq
      have hstab' : (lt (var 0) (Syn.shift (size p N N)) :: ΔM.map Fm.shift) ⊢[PRAAx]
          Syn.shift stabF ≐ Syn.shift stabG := hstab_eq.shift.wk
      have hnum_eq := ztToRat_congr (hq.impE (by simpa only [Syn.shift] using hA))
      have hden_eq := natCode_congr hstab'
      have hres := divide_congr hnum_eq hden_eq
      simpa only [ΔM, ψM, pairZ, C, M, normInducedFlagPrimary, stabF, stabG, Syn.shift,
        subst_parabolicStabOrder_local, subst_flagData, subst_stdFlagData_local] using hres

/-! ## Section 3 — Scalar-scaled cyclic vectors & `E_L`-projected Gram dichotomy on `GL_N(𝔽_p)` -/

/-- Rational cyclic vector family scaling a fixed cyclic vector `V` by a scalar sequence `S(A, xS)`. -/
def scaledCyclicBody (S : PTm 2) : PTm 2 :=
  let L := fstT (var 1)
  let xS := fstT (sndT (var 1))
  let V := sndT (sndT (var 1))
  rationalScale L (inst2 S (var 0) xS) V

theorem scaledCyclicBody_at (S : PTm 2) (L xS V A : PTm n) :
    Γ ⊢[PRAAx] inst2 (scaledCyclicBody S) A (pairT L (pairT xS V)) ≐
      rationalScale L (inst2 S A xS) V := by
  let z := pairT L (pairT xS V)
  have hL : Γ ⊢[PRAAx] fstT z ≐ L := fst_pair _ _
  have hxS : Γ ⊢[PRAAx] fstT (sndT z) ≐ xS := (congrFst (snd_pair _ _)).eqTrans (fst_pair _ _)
  have hV : Γ ⊢[PRAAx] sndT (sndT z) ≐ V := (congrSnd (snd_pair _ _)).eqTrans (snd_pair _ _)
  change Γ ⊢[PRAAx] Syn.subst ![A, z] (scaledCyclicBody S) ≐ _
  simp only [scaledCyclicBody, subst_rationalScale, subst_inst2, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_congr (rationalScale (var 0) (inst2 S (var 1) (var 2)) (var 3) : PTm 4)
    with [hL, .eqRefl A, hxS, hV] using [subst_rationalScale, subst_inst2]

/-- If `V` is `rationalUnitInvariant L`, then `A ↦ S(A, xS) · V` is `rationalUnitInvariant L`
at every index `A < N`. -/
theorem scaledCyclicBody_unitInvariantAll (S : PTm 2) {L N xS V : PTm n}
    (hL : Γ ⊢[PRAAx] le one L) (hV : Γ ⊢[PRAAx] rationalUnitInvariant L V) :
    Γ ⊢[PRAAx] unitInvariantAll (scaledCyclicBody S) L N (pairT L (pairT xS V)) := by
  unfold unitInvariantAll
  refine .allI (.impI ?_)
  let ΔA := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift
  have hL' : ΔA ⊢[PRAAx] le one (Syn.shift L) := by
    simpa only [Fm.shift, subst_le, subst_one_local, Syn.shift] using hL.shift.wk
  have hV' : ΔA ⊢[PRAAx] rationalUnitInvariant (Syn.shift L) (Syn.shift V) := by
    simpa only [Fm.shift, subst_rationalUnitInvariant, Syn.shift] using hV.shift.wk
  have hsc := rationalScale_unitInvariant (α := inst2 S (var 0) (Syn.shift xS)) hL' hV'
  have hat := scaledCyclicBody_at (Γ := ΔA) S (Syn.shift L) (Syn.shift xS) (Syn.shift V) (var 0)
  have hres := rationalUnitInvariant_congr hat.eqSymm hsc
  simpa only [ΔA, Syn.shift, subst_pairT] using hres

/-- Pointwise rational product body `A ↦ S₁(A, x₁) * S₂(A, x₂)`. -/
def ratProdBody (S₁ S₂ : PTm 2) : PTm 2 :=
  multiply (inst2 S₁ (var 0) (fstT (var 1))) (inst2 S₂ (var 0) (sndT (var 1)))

theorem ratProdBody_at (S₁ S₂ : PTm 2) (x₁ x₂ A : PTm n) :
    Γ ⊢[PRAAx] inst2 (ratProdBody S₁ S₂) A (pairT x₁ x₂) ≐
      multiply (inst2 S₁ A x₁) (inst2 S₂ A x₂) := by
  let z := pairT x₁ x₂
  change Γ ⊢[PRAAx] Syn.subst ![A, z] (ratProdBody S₁ S₂) ≐ _
  simp only [ratProdBody, subst_multiply, subst_inst2, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact multiply_congr (congrInst2 S₁ (.eqRefl A) (fst_pair x₁ x₂))
    (congrInst2 S₂ (.eqRefl A) (snd_pair x₁ x₂))

/-- Bilinear `E_L`-projected cyclic pairing factorization for scalar-scaled unit-invariant vectors:
`E_L * ∑_{A < N} (S₁(A)·V₁) * conj(S₂(A)·V₂) ≐ ((∑_{A < N} S₁(A)·S₂(A)) · readout(V₁)·readout(V₂)) · E_L`. -/
theorem cyclicPairingSum_scaledCyclic_mul_projector (S₁ S₂ : PTm 2) {L N x₁ x₂ V₁ V₂ : PTm n}
    (hL : Γ ⊢[PRAAx] le one L)
    (hV₁ : Γ ⊢[PRAAx] rationalUnitInvariant L V₁)
    (hV₂ : Γ ⊢[PRAAx] rationalUnitInvariant L V₂) :
    Γ ⊢[PRAAx]
      rationalProduct (cyclicTensor L) L (rationalProjector L)
        (cyclicPairingSum (scaledCyclicBody S₁) (scaledCyclicBody S₂) L N
          (pairT L (pairT x₁ V₁)) (pairT L (pairT x₂ V₂))) ≐
      rationalScale L
        (multiply (RationalFiniteSum.sum (ratProdBody S₁ S₂) N (pairT x₁ x₂))
          (multiply (projectorReadout L V₁) (projectorReadout L V₂)))
        (rationalProjector L) := by
  have hi₁ := scaledCyclicBody_unitInvariantAll S₁ (N := N) (xS := x₁) hL hV₁
  have hi₂ := scaledCyclicBody_unitInvariantAll S₂ (N := N) (xS := x₂) hL hV₂
  have hproj := cyclicPairingSum_mul_projector (scaledCyclicBody S₁) (scaledCyclicBody S₂) hL hi₁ hi₂
  let rprod := multiply (projectorReadout L V₁) (projectorReadout L V₂)
  have hgram : Γ ⊢[PRAAx]
      readoutGramSum (scaledCyclicBody S₁) (scaledCyclicBody S₂) L N
        (pairT L (pairT x₁ V₁)) (pairT L (pairT x₂ V₂)) ≐
      multiply (RationalFiniteSum.sum (ratProdBody S₁ S₂) N (pairT x₁ x₂)) rprod := by
    unfold readoutGramSum
    have hcongr : Γ ⊢[PRAAx]
        RationalFiniteSum.sum (AnalyticNumberTheory.Ramanujan.readoutGramBody (scaledCyclicBody S₁) (scaledCyclicBody S₂))
          N (pairT L (pairT (pairT L (pairT x₁ V₁)) (pairT L (pairT x₂ V₂)))) ≐
        RationalFiniteSum.sum (mulRightBody (ratProdBody S₁ S₂)) N (pairT (pairT x₁ x₂) rprod) := by
      refine rational_sum_congr_bounded _ _ N _ _ ?_
      refine .allI (.impI ?_)
      let ΔA := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift
      have hL' : ΔA ⊢[PRAAx] le one (Syn.shift L) := by
        simpa only [Fm.shift, subst_le, subst_one_local, Syn.shift] using hL.shift.wk
      let z := pairT (Syn.shift L) (pairT (pairT (Syn.shift L) (pairT (Syn.shift x₁) (Syn.shift V₁)))
                                          (pairT (Syn.shift L) (pairT (Syn.shift x₂) (Syn.shift V₂))))
      have hread_at : ΔA ⊢[PRAAx]
          inst2 (AnalyticNumberTheory.Ramanujan.readoutGramBody (scaledCyclicBody S₁) (scaledCyclicBody S₂))
            (var 0) z ≐
          multiply (projectorReadout (Syn.shift L) (inst2 (scaledCyclicBody S₁) (var 0)
                      (pairT (Syn.shift L) (pairT (Syn.shift x₁) (Syn.shift V₁)))))
                   (projectorReadout (Syn.shift L) (inst2 (scaledCyclicBody S₂) (var 0)
                      (pairT (Syn.shift L) (pairT (Syn.shift x₂) (Syn.shift V₂))))) := by
        have hLz : ΔA ⊢[PRAAx] fstT z ≐ Syn.shift L := fst_pair _ _
        have hx₁z : ΔA ⊢[PRAAx] fstT (sndT z) ≐ pairT (Syn.shift L) (pairT (Syn.shift x₁) (Syn.shift V₁)) :=
          (congrFst (snd_pair _ _)).eqTrans (fst_pair _ _)
        have hx₂z : ΔA ⊢[PRAAx] sndT (sndT z) ≐ pairT (Syn.shift L) (pairT (Syn.shift x₂) (Syn.shift V₂)) :=
          (congrSnd (snd_pair _ _)).eqTrans (snd_pair _ _)
        change ΔA ⊢[PRAAx] Syn.subst ![var 0, z]
          (AnalyticNumberTheory.Ramanujan.readoutGramBody (scaledCyclicBody S₁) (scaledCyclicBody S₂)) ≐ _
        simp only [AnalyticNumberTheory.Ramanujan.readoutGramBody, subst_multiply,
          subst_projectorReadout, subst_inst2, subst_fstT, subst_sndT,
          Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
        ipra_congr (multiply (projectorReadout (var 0) (inst2 (scaledCyclicBody S₁) (var 1) (var 2)))
                             (projectorReadout (var 0) (inst2 (scaledCyclicBody S₂) (var 1) (var 3))) : PTm 4)
          with [hLz, .eqRefl (var 0), hx₁z, hx₂z]
          using [subst_multiply, subst_projectorReadout, subst_inst2]
      have hp₁ : ΔA ⊢[PRAAx]
          projectorReadout (Syn.shift L) (inst2 (scaledCyclicBody S₁) (var 0)
            (pairT (Syn.shift L) (pairT (Syn.shift x₁) (Syn.shift V₁)))) ≐
          multiply (inst2 S₁ (var 0) (Syn.shift x₁)) (projectorReadout (Syn.shift L) (Syn.shift V₁)) := by
        have hc : ΔA ⊢[PRAAx]
            projectorReadout (Syn.shift L) (inst2 (scaledCyclicBody S₁) (var 0)
              (pairT (Syn.shift L) (pairT (Syn.shift x₁) (Syn.shift V₁)))) ≐
            projectorReadout (Syn.shift L) (rationalScale (Syn.shift L)
              (inst2 S₁ (var 0) (Syn.shift x₁)) (Syn.shift V₁)) := by
          ipra_congr (projectorReadout (var 0) (var 1) : PTm 2)
            with [.eqRefl (Syn.shift L), scaledCyclicBody_at S₁ _ _ _ (var 0)]
            using [subst_projectorReadout]
        exact hc.eqTrans (projectorReadout_scale hL')
      have hp₂ : ΔA ⊢[PRAAx]
          projectorReadout (Syn.shift L) (inst2 (scaledCyclicBody S₂) (var 0)
            (pairT (Syn.shift L) (pairT (Syn.shift x₂) (Syn.shift V₂)))) ≐
          multiply (inst2 S₂ (var 0) (Syn.shift x₂)) (projectorReadout (Syn.shift L) (Syn.shift V₂)) := by
        have hc : ΔA ⊢[PRAAx]
            projectorReadout (Syn.shift L) (inst2 (scaledCyclicBody S₂) (var 0)
              (pairT (Syn.shift L) (pairT (Syn.shift x₂) (Syn.shift V₂)))) ≐
            projectorReadout (Syn.shift L) (rationalScale (Syn.shift L)
              (inst2 S₂ (var 0) (Syn.shift x₂)) (Syn.shift V₂)) := by
          ipra_congr (projectorReadout (var 0) (var 1) : PTm 2)
            with [.eqRefl (Syn.shift L), scaledCyclicBody_at S₂ _ _ _ (var 0)]
            using [subst_projectorReadout]
        exact hc.eqTrans (projectorReadout_scale hL')
      let a₁ := inst2 S₁ (var 0) (Syn.shift x₁)
      let a₂ := inst2 S₂ (var 0) (Syn.shift x₂)
      let b₁ := projectorReadout (Syn.shift L) (Syn.shift V₁)
      let b₂ := projectorReadout (Syn.shift L) (Syn.shift V₂)
      have hshuf : ΔA ⊢[PRAAx]
          multiply (multiply a₁ b₁) (multiply a₂ b₂) ≐ multiply (multiply a₁ a₂) (multiply b₁ b₂) :=
        (multiply_associative a₁ b₁ (multiply a₂ b₂)).eqTrans
          ((multiply_congr (.eqRefl a₁)
            ((multiply_associative b₁ a₂ b₂).eqSymm.eqTrans
              ((multiply_congr (multiply_commutative b₁ a₂) (.eqRefl b₂)).eqTrans
                (multiply_associative a₂ b₁ b₂)))).eqTrans
            (multiply_associative a₁ a₂ (multiply b₁ b₂)).eqSymm)
      have htR := (mulRightBody_at (Γ := ΔA) (ratProdBody S₁ S₂)
          (pairT (Syn.shift x₁) (Syn.shift x₂)) (multiply b₁ b₂) (var 0)).eqTrans
        (multiply_congr (ratProdBody_at S₁ S₂ _ _ (var 0)) (.eqRefl (multiply b₁ b₂)))
      have hres := hread_at.eqTrans ((multiply_congr hp₁ hp₂).eqTrans (hshuf.eqTrans htR.eqSymm))
      simpa only [ΔA, z, rprod, b₁, b₂, Syn.shift, subst_pairT, subst_multiply, subst_projectorReadout] using hres
    exact hcongr.eqTrans (rationalSum_mul_right (ratProdBody S₁ S₂) N (pairT x₁ x₂) rprod)
  refine hproj.eqTrans ?_
  ipra_congr (rationalScale (var 0) (var 1) (var 2) : PTm 3)
    with [.eqRefl L, hgram, .eqRefl (rationalProjector L)] using [subst_rationalScale]

/-- Two-variable body for `normInducedFlagPrimary w dH`. -/
def normInducedFlagPrimaryBody (w dH : PTm 2) : PTm 2 :=
  let pN := fstT (var 1)
  let rxD := sndT (var 1)
  normInducedFlagPrimary w dH (fstT pN) (sndT pN) (fstT rxD) (fstT (sndT rxD)) (sndT (sndT rxD)) (var 0)

/-- Packed parameter tuple for `normInducedFlagPrimaryBody`. -/
def normInducedFlagPrimaryData (p N r x zD : PTm n) : PTm n :=
  pairT (pairT p N) (pairT r (pairT x zD))

theorem normInducedFlagPrimaryBody_at (w dH : PTm 2) (p N r x zD A : PTm n) :
    Γ ⊢[PRAAx] inst2 (normInducedFlagPrimaryBody w dH) A (normInducedFlagPrimaryData p N r x zD) ≐
      normInducedFlagPrimary w dH p N r x zD A := by
  let z := normInducedFlagPrimaryData p N r x zD
  have hp : Γ ⊢[PRAAx] fstT (fstT z) ≐ p := (congrFst (fst_pair _ _)).eqTrans (fst_pair _ _)
  have hN : Γ ⊢[PRAAx] sndT (fstT z) ≐ N := (congrSnd (fst_pair _ _)).eqTrans (snd_pair _ _)
  have hrx : Γ ⊢[PRAAx] sndT z ≐ pairT r (pairT x zD) := snd_pair _ _
  have hr : Γ ⊢[PRAAx] fstT (sndT z) ≐ r := (congrFst hrx).eqTrans (fst_pair _ _)
  have hx : Γ ⊢[PRAAx] fstT (sndT (sndT z)) ≐ x :=
    (congrFst (congrSnd hrx)).eqTrans ((congrFst (snd_pair _ _)).eqTrans (fst_pair _ _))
  have hzD : Γ ⊢[PRAAx] sndT (sndT (sndT z)) ≐ zD :=
    (congrSnd (congrSnd hrx)).eqTrans ((congrSnd (snd_pair _ _)).eqTrans (snd_pair _ _))
  change Γ ⊢[PRAAx] Syn.subst ![A, z] (normInducedFlagPrimaryBody w dH) ≐ _
  simp only [normInducedFlagPrimaryBody, subst_normInducedFlagPrimary,
    subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_congr (normInducedFlagPrimary w dH (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
    with [hp, hN, hr, hx, hzD, .eqRefl A] using [subst_normInducedFlagPrimary]

/-- `E_L`-projected Gram dichotomy on `GL_N(𝔽_p)` for normalized standard-flag induced primary
class functions scaled by any `rationalUnitInvariant L` cyclic vectors `V₁, V₂`. -/
theorem stdFlag_cyclic_gram_dichotomy {wF wG dHF dHG multF multG : PTm 2}
    {L p N r s xF xG zDF zDG zMF zMG V₁ V₂ : PTm n}
    (hL : Γ ⊢[PRAAx] le one L)
    (hV₁ : Γ ⊢[PRAAx] rationalUnitInvariant L V₁)
    (hV₂ : Γ ⊢[PRAAx] rationalUnitInvariant L V₂)
    (hp : Γ ⊢[PRAAx] prime p)
    (hsumF : Γ ⊢[PRAAx] compSum wF r xF ≐ N)
    (hsumG : Γ ⊢[PRAAx] compSum wG s xG ≐ N)
    (hsqfF : Γ ⊢[PRAAx] boundedInjective (canonPair dHF) r zDF)
    (hsqfG : Γ ⊢[PRAAx] boundedInjective (canonPair dHG) s zDG)
    (hspecF : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift r) ⟶
      valid (Syn.shift p) (fstT (inst2 dHF (var 0) (Syn.shift zDF))) (sndT (inst2 dHF (var 0) (Syn.shift zDF))) ⋏
      neg (fstT (inst2 dHF (var 0) (Syn.shift zDF)) ≐ one ⋏ sndT (inst2 dHF (var 0) (Syn.shift zDF)) ≐ zero) ⋏
      le one (inst2 multF (var 0) (Syn.shift zMF)) ⋏
      inst2 wF (var 0) (Syn.shift xF) ≐ fstT (inst2 dHF (var 0) (Syn.shift zDF)) * inst2 multF (var 0) (Syn.shift zMF)))
    (hspecG : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift s) ⟶
      valid (Syn.shift p) (fstT (inst2 dHG (var 0) (Syn.shift zDG))) (sndT (inst2 dHG (var 0) (Syn.shift zDG))) ⋏
      neg (fstT (inst2 dHG (var 0) (Syn.shift zDG)) ≐ one ⋏ sndT (inst2 dHG (var 0) (Syn.shift zDG)) ≐ zero) ⋏
      le one (inst2 multG (var 0) (Syn.shift zMG)) ⋏
      inst2 wG (var 0) (Syn.shift xG) ≐ fstT (inst2 dHG (var 0) (Syn.shift zDG)) * inst2 multG (var 0) (Syn.shift zMG))) :
    let SF := normInducedFlagPrimaryBody wF dHF
    let SG := normInducedFlagPrimaryBody wG dHG
    let x₁ := normInducedFlagPrimaryData p N r xF zDF
    let x₂ := normInducedFlagPrimaryData p N s xG zDG
    let C := ap2 (prodF (clearFactor (flagStepWidth (stdFlag wF)))) r (pairT p (flagData p N (stdFlagData p N xF)))
    let M := ap2 (prodF multF) r zMF
    Γ ⊢[PRAAx]
      (rationalProduct (cyclicTensor L) L (rationalProjector L)
        (cyclicPairingSum (scaledCyclicBody SF) (scaledCyclicBody SG) L (size p N N)
          (pairT L (pairT x₁ V₁)) (pairT L (pairT x₂ V₂))) ≐ rationalZero L) ⋎
      ((r ≐ s) ⋏
        (rationalProduct (cyclicTensor L) L (rationalProjector L)
          (cyclicPairingSum (scaledCyclicBody SF) (scaledCyclicBody SG) L (size p N N)
            (pairT L (pairT x₁ V₁)) (pairT L (pairT x₂ V₂))) ≐
          rationalScale L
            (multiply (divide (natCode (M * glOrder p N)) (natCode C))
              (multiply (projectorReadout L V₁) (projectorReadout L V₂)))
            (rationalProjector L)) ⋏
        Fm.all (lt (var 0) (Syn.shift (size p N N)) ⟶
          normInducedFlagPrimary wF dHF (Syn.shift p) (Syn.shift N) (Syn.shift r)
            (Syn.shift xF) (Syn.shift zDF) (var 0) ≐
          normInducedFlagPrimary wG dHG (Syn.shift p) (Syn.shift N) (Syn.shift s)
            (Syn.shift xG) (Syn.shift zDG) (var 0))) := by
  intro SF SG x₁ x₂ C M
  have hfac := cyclicPairingSum_scaledCyclic_mul_projector SF SG (N := size p N N) (x₁ := x₁) (x₂ := x₂) hL hV₁ hV₂
  have hprod_eq : Γ ⊢[PRAAx]
      RationalFiniteSum.sum (ratProdBody SF SG) (size p N N) (pairT x₁ x₂) ≐
      RationalFiniteSum.sum (normGramBody wF wG dHF dHG) (size p N N)
        (normGramData p N r xF zDF s xG zDG) := by
    refine rational_sum_congr_bounded _ _ (size p N N) _ _ ?_
    refine .allI (.impI ?_)
    let ΔA := lt (var 0) (Syn.shift (size p N N)) :: Γ.map Fm.shift
    have hL1 : ΔA ⊢[PRAAx] inst2 SF (var 0) (Syn.shift x₁) ≐
        normInducedFlagPrimary wF dHF (Syn.shift p) (Syn.shift N) (Syn.shift r)
          (Syn.shift xF) (Syn.shift zDF) (var 0) := by
      simpa only [SF, x₁, normInducedFlagPrimaryData, Syn.shift, subst_pairT] using
        normInducedFlagPrimaryBody_at (Γ := ΔA) wF dHF
          (Syn.shift p) (Syn.shift N) (Syn.shift r) (Syn.shift xF) (Syn.shift zDF) (var 0)
    have hL2 : ΔA ⊢[PRAAx] inst2 SG (var 0) (Syn.shift x₂) ≐
        normInducedFlagPrimary wG dHG (Syn.shift p) (Syn.shift N) (Syn.shift s)
          (Syn.shift xG) (Syn.shift zDG) (var 0) := by
      simpa only [SG, x₂, normInducedFlagPrimaryData, Syn.shift, subst_pairT] using
        normInducedFlagPrimaryBody_at (Γ := ΔA) wG dHG
          (Syn.shift p) (Syn.shift N) (Syn.shift s) (Syn.shift xG) (Syn.shift zDG) (var 0)
    have htL := (ratProdBody_at (Γ := ΔA) SF SG (Syn.shift x₁) (Syn.shift x₂) (var 0)).eqTrans
      (multiply_congr hL1 hL2)
    have htR := normGramBody_at (Γ := ΔA) wF wG dHF dHG
      (Syn.shift p) (Syn.shift N) (Syn.shift r) (Syn.shift xF) (Syn.shift zDF)
      (Syn.shift s) (Syn.shift xG) (Syn.shift zDG) (var 0)
    simpa only [ΔA, normGramData, Syn.shift, subst_pairT] using htL.eqTrans htR.eqSymm
  have hfac' : Γ ⊢[PRAAx]
      rationalProduct (cyclicTensor L) L (rationalProjector L)
        (cyclicPairingSum (scaledCyclicBody SF) (scaledCyclicBody SG) L (size p N N)
          (pairT L (pairT x₁ V₁)) (pairT L (pairT x₂ V₂))) ≐
      rationalScale L
        (multiply (RationalFiniteSum.sum (normGramBody wF wG dHF dHG) (size p N N)
          (normGramData p N r xF zDF s xG zDG))
          (multiply (projectorReadout L V₁) (projectorReadout L V₂)))
        (rationalProjector L) := by
    refine hfac.eqTrans ?_
    ipra_congr (rationalScale (var 0) (multiply (var 1) (var 2)) (var 3) : PTm 4)
      with [.eqRefl L, hprod_eq, .eqRefl _, .eqRefl _] using [subst_rationalScale, subst_multiply]
  have hdich := stdFlag_norm_gram_dichotomy hp hsumF hsumG hsqfF hsqfG hspecF hspecG
  refine .orE hdich ?_ ?_
  · refine .orI₁ ?_
    let ΔZ := (RationalFiniteSum.sum (normGramBody wF wG dHF dHG) (size p N N)
      (normGramData p N r xF zDF s xG zDG) ≐ natCode zero) :: Γ
    have hz_sc : ΔZ ⊢[PRAAx]
        multiply (RationalFiniteSum.sum (normGramBody wF wG dHF dHG) (size p N N)
          (normGramData p N r xF zDF s xG zDG))
          (multiply (projectorReadout L V₁) (projectorReadout L V₂)) ≐ natCode zero :=
      (multiply_congr (Prf.hyp0.eqTrans natCode_zero_eq_scalarZero) (.eqRefl _)).eqTrans
        ((multiply_zero_left _).eqTrans natCode_zero_eq_scalarZero.eqSymm)
    refine hfac'.wk.eqTrans ?_
    have hsc0 : ΔZ ⊢[PRAAx]
        rationalScale L
          (multiply (RationalFiniteSum.sum (normGramBody wF wG dHF dHG) (size p N N)
            (normGramData p N r xF zDF s xG zDG))
            (multiply (projectorReadout L V₁) (projectorReadout L V₂)))
          (rationalProjector L) ≐
        rationalScale L (natCode zero) (rationalProjector L) := by
      ipra_congr (rationalScale (var 0) (var 1) (var 2) : PTm 3)
        with [.eqRefl L, hz_sc, .eqRefl _] using [subst_rationalScale]
    exact hsc0.eqTrans (rationalScale_zero_vec L _)
  · let ψM := (r ≐ s) ⋏
        (RationalFiniteSum.sum (normGramBody wF wG dHF dHG) (size p N N)
          (normGramData p N r xF zDF s xG zDG) ≐ divide (natCode (M * glOrder p N)) (natCode C)) ⋏
        Fm.all (lt (var 0) (Syn.shift (size p N N)) ⟶
          normInducedFlagPrimary wF dHF (Syn.shift p) (Syn.shift N) (Syn.shift r)
            (Syn.shift xF) (Syn.shift zDF) (var 0) ≐
          normInducedFlagPrimary wG dHG (Syn.shift p) (Syn.shift N) (Syn.shift s)
            (Syn.shift xG) (Syn.shift zDG) (var 0))
    let ΔM := ψM :: Γ
    have hm : ΔM ⊢[PRAAx] ψM := Prf.hyp0
    refine .orI₂ (.andI hm.andE₁ (.andI ?_ hm.andE₂.andE₂))
    refine hfac'.wk.eqTrans ?_
    ipra_congr (rationalScale (var 0) (multiply (var 1) (var 2)) (var 3) : PTm 4)
      with [.eqRefl L, hm.andE₂.andE₁, .eqRefl _, .eqRefl _] using [subst_rationalScale, subst_multiply]

/-! ## Section 4 — Identity-at-zero reindexing & `GL_N(𝔽_p)` grouped packet budgets -/

/-- Reindex a packet row family `F(r, ⟨g, x⟩)` on `[0, size p N N)` by `swapZero (unit p N)`
so that index `0` evaluates at the identity matrix `unit p N`. -/
def reindexUnitRow (F : PTm 2) : PTm 2 :=
  let g := fstT (var 1)
  let pNx := sndT (var 1)
  let p := fstT pNx
  let N := fstT (sndT pNx)
  let x := sndT (sndT pNx)
  inst2 F (var 0) (pairT (swapZero (unit p N) g) x)

/-- Parameter packing for `reindexUnitRow`: `⟨p, ⟨N, x⟩⟩`. -/
def reindexUnitData (p N x : PTm n) : PTm n := pairT p (pairT N x)

theorem reindexUnitRow_at (F : PTm 2) (r p N x g : PTm n) :
    Γ ⊢[PRAAx] inst2 (reindexUnitRow F) r (pairT g (reindexUnitData p N x)) ≐
      inst2 F r (pairT (swapZero (unit p N) g) x) := by
  let z := pairT g (reindexUnitData p N x)
  have hg : Γ ⊢[PRAAx] fstT z ≐ g := fst_pair _ _
  have hpNx : Γ ⊢[PRAAx] sndT z ≐ pairT p (pairT N x) := snd_pair _ _
  have hp : Γ ⊢[PRAAx] fstT (sndT z) ≐ p := (congrFst hpNx).eqTrans (fst_pair _ _)
  have hN : Γ ⊢[PRAAx] fstT (sndT (sndT z)) ≐ N :=
    (congrFst (congrSnd hpNx)).eqTrans ((congrFst (snd_pair _ _)).eqTrans (fst_pair _ _))
  have hx : Γ ⊢[PRAAx] sndT (sndT (sndT z)) ≐ x :=
    (congrSnd (congrSnd hpNx)).eqTrans ((congrSnd (snd_pair _ _)).eqTrans (snd_pair _ _))
  change Γ ⊢[PRAAx] Syn.subst ![r, z] (reindexUnitRow F) ≐ _
  simp only [reindexUnitRow, subst_inst2, subst_pairT, subst_swapZero, subst_unit,
    subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_congr (inst2 F (var 0) (pairT (swapZero (unit (var 1) (var 2)) (var 3)) (var 4)) : PTm 5)
    with [.eqRefl r, hp, hN, hg, hx] using [subst_inst2, subst_pairT, subst_swapZero, subst_unit]

/-- At index `0`, `reindexUnitRow F` evaluates at the identity matrix `unit p N`. -/
theorem reindexUnitRow_at_zero (F : PTm 2) (r p N x : PTm n) :
    Γ ⊢[PRAAx] inst2 (reindexUnitRow F) r (pairT zero (reindexUnitData p N x)) ≐
      inst2 F r (pairT (unit p N) x) := by
  refine (reindexUnitRow_at F r p N x zero).eqTrans ?_
  ipra_congr (inst2 F (var 0) (pairT (var 1) (var 2)) : PTm 3)
    with [.eqRefl r, swapZero_zero (unit p N), .eqRefl x] using [subst_inst2, subst_pairT]

/-- `reindexUnitRow` preserves `unitInvariantAll` on `[0, size p N N)`. -/
theorem reindexUnitRow_unitInvariantAll (F : PTm 2) {L p N r x : PTm n}
    (hp : Γ ⊢[PRAAx] le one p)
    (hinv : Γ ⊢[PRAAx] unitInvariantAll (rowAt F) L (size p N N) (pairT r x)) :
    Γ ⊢[PRAAx] unitInvariantAll (rowAt (reindexUnitRow F)) L (size p N N)
      (pairT r (reindexUnitData p N x)) := by
  unfold unitInvariantAll
  refine .allI (.impI ?_)
  let Δg := lt (var 0) (Syn.shift (size p N N)) :: Γ.map Fm.shift
  have hu : Δg ⊢[PRAAx] lt (unit (Syn.shift p) (Syn.shift N)) (Syn.shift (size p N N)) := by
    have h1 : Δg ⊢[PRAAx] le one (Syn.shift p) := by
      simpa only [Fm.shift, subst_le, subst_one_local, Syn.shift] using hp.shift.wk
    simpa only [Syn.shift, subst_size] using unit_lt (Γ := Δg) (Syn.shift N) h1
  have hsw_lt : Δg ⊢[PRAAx] lt (swapZero (unit (Syn.shift p) (Syn.shift N)) (var 0)) (Syn.shift (size p N N)) :=
    swapZero_lt hu Prf.hyp0
  have hinv' : Δg ⊢[PRAAx] unitInvariantAll (rowAt F) (Syn.shift L) (Syn.shift (size p N N))
      (pairT (Syn.shift r) (Syn.shift x)) := by
    simpa only [Fm.shift, subst_unitInvariantAll, subst_pairT, Syn.shift] using hinv.shift.wk
  have hq := Prf.allE (swapZero (unit (Syn.shift p) (Syn.shift N)) (var 0)) hinv'
  simp only [Fm.subst_imp, subst_lt, subst_inst2, subst_rationalUnitInvariant,
    Syn.subst_var, Syn.inst_zero, subst_inst_shift_local] at hq
  have hvec := hq.impE hsw_lt
  have hrow_eq : Δg ⊢[PRAAx]
      inst2 (rowAt F) (swapZero (unit (Syn.shift p) (Syn.shift N)) (var 0)) (pairT (Syn.shift r) (Syn.shift x)) ≐
      inst2 (rowAt (reindexUnitRow F)) (var 0) (pairT (Syn.shift r) (reindexUnitData (Syn.shift p) (Syn.shift N) (Syn.shift x))) :=
    (rowAt_at F _ _ _).eqTrans
      ((reindexUnitRow_at F _ _ _ _ _).eqSymm.eqTrans
        (rowAt_at (reindexUnitRow F) _ _ _).eqSymm)
  have hres := rationalUnitInvariant_congr hrow_eq hvec
  simpa only [Δg, reindexUnitData, Syn.shift, subst_pairT] using hres

/-- Reindexing both rows by `swapZero (unit p N)` preserves `readoutGramSum` over `[0, size p N N)`. -/
theorem readoutGramSum_reindexUnitRow (F : PTm 2) {L p N r₁ r₂ x : PTm n}
    (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx]
      readoutGramSum (rowAt (reindexUnitRow F)) (rowAt (reindexUnitRow F)) L (size p N N)
        (pairT r₁ (reindexUnitData p N x)) (pairT r₂ (reindexUnitData p N x)) ≐
      readoutGramSum (rowAt F) (rowAt F) L (size p N N) (pairT r₁ x) (pairT r₂ x) := by
  unfold readoutGramSum
  have hu : Γ ⊢[PRAAx] lt (unit p N) (size p N N) := unit_lt N hp
  have hswap := rationalSum_swapZero
    (AnalyticNumberTheory.Ramanujan.readoutGramBody (rowAt F) (rowAt F))
    (N := size p N N) (u := unit p N)
    (x := pairT L (pairT (pairT r₁ x) (pairT r₂ x))) hu
  refine Prf.eqTrans ?_ hswap.eqSymm
  refine rational_sum_congr_bounded _ _ (size p N N) _ _ ?_
  refine .allI (.impI ?_)
  let Δg := lt (var 0) (Syn.shift (size p N N)) :: Γ.map Fm.shift
  let g : PTm (n + 1) := var 0
  let p' := Syn.shift p; let N' := Syn.shift N; let L' := Syn.shift L
  let r₁' := Syn.shift r₁; let r₂' := Syn.shift r₂; let x' := Syn.shift x
  let sw := swapZero (unit p' N') g
  have hL_eq : Δg ⊢[PRAAx]
      inst2 (AnalyticNumberTheory.Ramanujan.readoutGramBody (rowAt (reindexUnitRow F)) (rowAt (reindexUnitRow F)))
        g (pairT L' (pairT (pairT r₁' (reindexUnitData p' N' x')) (pairT r₂' (reindexUnitData p' N' x')))) ≐
      multiply (projectorReadout L' (inst2 F r₁' (pairT sw x')))
               (projectorReadout L' (inst2 F r₂' (pairT sw x'))) := by
    have hr1 : Δg ⊢[PRAAx]
        inst2 (rowAt (reindexUnitRow F)) g (pairT r₁' (reindexUnitData p' N' x')) ≐
        inst2 F r₁' (pairT sw x') :=
      (rowAt_at (reindexUnitRow F) _ _ _).eqTrans
        (reindexUnitRow_at F r₁' p' N' x' g)
    have hr2 : Δg ⊢[PRAAx]
        inst2 (rowAt (reindexUnitRow F)) g (pairT r₂' (reindexUnitData p' N' x')) ≐
        inst2 F r₂' (pairT sw x') :=
      (rowAt_at (reindexUnitRow F) _ _ _).eqTrans
        (reindexUnitRow_at F r₂' p' N' x' g)
    have hbody := readoutGramBody_at (Γ := Δg)
      (rowAt (reindexUnitRow F)) (rowAt (reindexUnitRow F)) L'
      (pairT r₁' (reindexUnitData p' N' x')) (pairT r₂' (reindexUnitData p' N' x')) g
    exact hbody.eqTrans (multiply_congr
      (by ipra_congr (projectorReadout (var 0) (var 1) : PTm 2) with [.eqRefl L', hr1] using [subst_projectorReadout])
      (by ipra_congr (projectorReadout (var 0) (var 1) : PTm 2) with [.eqRefl L', hr2] using [subst_projectorReadout]))
  have hR_eq : Δg ⊢[PRAAx]
      inst2 (inst2 (AnalyticNumberTheory.Ramanujan.readoutGramBody (rowAt F) (rowAt F))
              (swapZero (fstT (var 1)) (var 0)) (sndT (var 1)))
        g (pairT (unit p' N') (pairT L' (pairT (pairT r₁' x') (pairT r₂' x')))) ≐
      multiply (projectorReadout L' (inst2 F r₁' (pairT sw x')))
               (projectorReadout L' (inst2 F r₂' (pairT sw x'))) := by
    change Δg ⊢[PRAAx] Syn.subst ![g, pairT (unit p' N') (pairT L' (pairT (pairT r₁' x') (pairT r₂' x')))]
      (inst2 (AnalyticNumberTheory.Ramanujan.readoutGramBody (rowAt F) (rowAt F))
        (swapZero (fstT (var 1)) (var 0)) (sndT (var 1))) ≐ _
    simp only [subst_inst2, subst_swapZero, subst_fstT, subst_sndT,
      Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hstep : Δg ⊢[PRAAx]
        inst2 (AnalyticNumberTheory.Ramanujan.readoutGramBody (rowAt F) (rowAt F))
          (swapZero (fstT (pairT (unit p' N') (pairT L' (pairT (pairT r₁' x') (pairT r₂' x'))))) g)
          (sndT (pairT (unit p' N') (pairT L' (pairT (pairT r₁' x') (pairT r₂' x'))))) ≐
        inst2 (AnalyticNumberTheory.Ramanujan.readoutGramBody (rowAt F) (rowAt F))
          sw (pairT L' (pairT (pairT r₁' x') (pairT r₂' x'))) := by
      ipra_congr (inst2 (AnalyticNumberTheory.Ramanujan.readoutGramBody (rowAt F) (rowAt F))
          (swapZero (var 0) (var 1)) (var 2) : PTm 3)
        with [fst_pair _ _, .eqRefl g, snd_pair _ _] using [subst_inst2, subst_swapZero]
    have hbody := readoutGramBody_at (Γ := Δg) (rowAt F) (rowAt F) L' (pairT r₁' x') (pairT r₂' x') sw
    exact hstep.eqTrans (hbody.eqTrans (multiply_congr
      (by ipra_congr (projectorReadout (var 0) (var 1) : PTm 2) with [.eqRefl L', rowAt_at F r₁' sw x'] using [subst_projectorReadout])
      (by ipra_congr (projectorReadout (var 0) (var 1) : PTm 2) with [.eqRefl L', rowAt_at F r₂' sw x'] using [subst_projectorReadout])))
  simpa only [Δg, g, p', N', L', r₁', r₂', x', reindexUnitData, Syn.shift, subst_pairT, subst_unit]
    using hL_eq.eqTrans hR_eq.eqSymm

/-- Reindexing both rows by `swapZero (unit p N)` preserves `E_L`-projected cyclic pairings
over `[0, size p N N)`. -/
theorem cyclicPairingSum_reindexUnitRow_mul_projector (F : PTm 2) {L p N r₁ r₂ x : PTm n}
    (hL : Γ ⊢[PRAAx] le one L) (hp : Γ ⊢[PRAAx] le one p)
    (hi₁ : Γ ⊢[PRAAx] unitInvariantAll (rowAt F) L (size p N N) (pairT r₁ x))
    (hi₂ : Γ ⊢[PRAAx] unitInvariantAll (rowAt F) L (size p N N) (pairT r₂ x)) :
    Γ ⊢[PRAAx]
      rationalProduct (cyclicTensor L) L (rationalProjector L)
        (cyclicPairingSum (rowAt (reindexUnitRow F)) (rowAt (reindexUnitRow F)) L (size p N N)
          (pairT r₁ (reindexUnitData p N x)) (pairT r₂ (reindexUnitData p N x))) ≐
      rationalProduct (cyclicTensor L) L (rationalProjector L)
        (cyclicPairingSum (rowAt F) (rowAt F) L (size p N N) (pairT r₁ x) (pairT r₂ x)) := by
  have h1 := cyclicPairingSum_mul_projector (rowAt (reindexUnitRow F)) (rowAt (reindexUnitRow F)) hL
    (reindexUnitRow_unitInvariantAll F hp hi₁) (reindexUnitRow_unitInvariantAll F hp hi₂)
  have h2 := cyclicPairingSum_mul_projector (rowAt F) (rowAt F) hL hi₁ hi₂
  have hgr := readoutGramSum_reindexUnitRow F (L := L) (p := p) (N := N) (r₁ := r₁) (r₂ := r₂) (x := x) hp
  refine h1.eqTrans (Prf.eqTrans ?_ h2.eqSymm)
  ipra_congr (rationalScale (var 0) (var 1) (var 2) : PTm 3)
    with [.eqRefl L, hgr, .eqRefl (rationalProjector L)] using [subst_rationalScale]

private def reindexWeight (W : PTm 2) : PTm 2 :=
  inst2 W (var 0) (sndT (sndT (var 1)))

private theorem reindexWeight_at (W : PTm 2) (r p N x : PTm n) :
    Γ ⊢[PRAAx] inst2 (reindexWeight W) r (reindexUnitData p N x) ≐ inst2 W r x := by
  change Γ ⊢[PRAAx] Syn.subst ![r, reindexUnitData p N x] (reindexWeight W) ≐ _
  simp only [reindexWeight, subst_inst2, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  exact congrInst2 W (.eqRefl r) ((congrSnd (snd_pair p (pairT N x))).eqTrans (snd_pair N x))

private theorem sumF_reindexWeight (W : PTm 2) (R p N x : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF (reindexWeight W)) R (reindexUnitData p N x) ≐ ap2 (sumF W) R x := by
  ipra_induct R using [subst_ap2, reindexUnitData, subst_pairT]
  · exact (sum_zero (reindexWeight W) _).eqTrans (sum_zero W x).eqSymm
  · ipra_step [ih] using [subst_ap2, reindexUnitData, subst_pairT]
    ipra_scope r sh Δ0 shifting [p, N, x]
    exact (sum_succ (reindexWeight W) r _).eqTrans
      ((congrAdd ih (reindexWeight_at W r p' N' x')).eqTrans (sum_succ W r x').eqSymm)

/-- Master `GL_N(𝔽_p)` grouped packet budget theorem (`single_place_packets.md` lines 29, 41–44, 217):
reindexes a family of `R` mutually orthogonal, unit-invariant packet rows by `swapZero (unit p N)`
so the identity matrix lies at index `0`, and delivers the exact grouped identity readout
`∑_{r<R} W(r, x)` and total `GL_N(𝔽_p)` squared-norm budget `|GL_N(𝔽_p)| · ∑_{r<R} W(r, x)`. -/
theorem gl_grouped_packet_budget (F W : PTm 2) {L p N R x : PTm n}
    (hL : Γ ⊢[PRAAx] le one L) (hp : Γ ⊢[PRAAx] le one p)
    (hinv : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift R) ⟶
      unitInvariantAll (rowAt F) (Syn.shift L) (Syn.shift (size p N N)) (pairT (var 0) (Syn.shift x))))
    (hid : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift R) ⟶
      rationalProduct (cyclicTensor (Syn.shift L)) (Syn.shift L)
        (rationalProjector (Syn.shift L))
        (inst2 F (var 0) (pairT (unit (Syn.shift p) (Syn.shift N)) (Syn.shift x))) ≐
      rationalScale (Syn.shift L) (natCode (inst2 W (var 0) (Syn.shift x)))
        (rationalProjector (Syn.shift L))))
    (hdiag : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift R) ⟶
      rationalProduct (cyclicTensor (Syn.shift L)) (Syn.shift L)
        (rationalProjector (Syn.shift L))
        (cyclicPairingSum (rowAt F) (rowAt F) (Syn.shift L) (Syn.shift (size p N N))
          (pairT (var 0) (Syn.shift x)) (pairT (var 0) (Syn.shift x))) ≐
      rationalScale (Syn.shift L)
        (natCode (glOrder (Syn.shift p) (Syn.shift N) * inst2 W (var 0) (Syn.shift x)))
        (rationalProjector (Syn.shift L))))
    (horth : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift R) ⟶
      Fm.all (lt (var 0) (Syn.shift (Syn.shift R)) ⟶
        neg (Syn.shift (var 0) ≐ var 0) ⟶
        rationalProduct (cyclicTensor (Syn.shift (Syn.shift L))) (Syn.shift (Syn.shift L))
          (rationalProjector (Syn.shift (Syn.shift L)))
          (cyclicPairingSum (rowAt F) (rowAt F) (Syn.shift (Syn.shift L)) (Syn.shift (Syn.shift (size p N N)))
            (pairT (Syn.shift (var 0)) (Syn.shift (Syn.shift x)))
            (pairT (var 0) (Syn.shift (Syn.shift x)))) ≐
        rationalZero (Syn.shift (Syn.shift L))))) :
    let px := pairT L (pairT R (reindexUnitData p N x))
    Γ ⊢[PRAAx]
      unitInvariantAll (groupedRow (reindexUnitRow F)) L (size p N N) px ⋏
      (projectorReadout L (inst2 (groupedRow (reindexUnitRow F)) zero px) ≐
        natCode (ap2 (sumF W) R x)) ⋏
      (readoutGramSum (groupedRow (reindexUnitRow F)) (groupedRow (reindexUnitRow F))
        L (size p N N) px px ≐
        natCode (glOrder p N * ap2 (sumF W) R x)) := by
  have hraw :
      let px := pairT L (pairT R (reindexUnitData p N x))
      Γ ⊢[PRAAx]
        unitInvariantAll (groupedRow (reindexUnitRow F)) L (size p N N) px ⋏
        (projectorReadout L (inst2 (groupedRow (reindexUnitRow F)) zero px) ≐
          natCode (ap2 (sumF (reindexWeight W)) R (reindexUnitData p N x))) ⋏
        (readoutGramSum (groupedRow (reindexUnitRow F)) (groupedRow (reindexUnitRow F))
          L (size p N N) px px ≐
          natCode (glOrder p N * ap2 (sumF (reindexWeight W)) R (reindexUnitData p N x))) := by
    refine grouped_packet_budget_of_projected_gram (reindexUnitRow F) (reindexWeight W) (m := glOrder p N)
        (N := size p N N) (x := reindexUnitData p N x) hL ?_ ?_ ?_ ?_
    · refine .allI (.impI ?_)
      let Δr := lt (var 0) (Syn.shift R) :: Γ.map Fm.shift
      have hp' : Δr ⊢[PRAAx] le one (Syn.shift p) := by
        simpa only [Fm.shift, subst_le, subst_one_local, Syn.shift] using hp.shift.wk
      have hinv' := Prf.wk (ψ := lt (var 0) (Syn.shift R)) (Prf.shift hinv)
      simp only [Fm.shift, Fm.subst_all, Fm.subst_imp, subst_lt, subst_unitInvariantAll,
        subst_pairT, Syn.subst_up_shift, Syn.subst_var, Syn.up_zero] at hinv'
      have hq := Prf.allE (var 0) hinv'
      simp only [Fm.subst_imp, subst_lt, subst_unitInvariantAll, subst_pairT,
        Syn.subst_var, Syn.inst_zero, subst_inst_shift_local] at hq
      have hr_lt : Δr ⊢[PRAAx] lt (var 0) (Syn.shift R) := Prf.hyp0
      have hri : Δr ⊢[PRAAx] unitInvariantAll (rowAt F) (Syn.shift L) (size (Syn.shift p) (Syn.shift N) (Syn.shift N)) (pairT (var 0) (Syn.shift x)) := by
        simpa only [Δr, Syn.shift, subst_size] using hq.impE hr_lt
      simpa only [Δr, reindexUnitData, Syn.shift, subst_pairT, subst_size] using reindexUnitRow_unitInvariantAll F hp' hri
    · refine .allI (.impI ?_)
      let Δr := lt (var 0) (Syn.shift R) :: Γ.map Fm.shift
      have hid' := Prf.wk (ψ := lt (var 0) (Syn.shift R)) (Prf.shift hid)
      simp only [Fm.shift, Fm.subst_all, Fm.subst_imp, Fm.subst_eq, subst_lt,
        subst_rationalProduct, subst_cyclicTensor, subst_rationalProjector, subst_inst2,
        subst_pairT, subst_unit, subst_rationalScale, subst_natCode,
        Syn.subst_up_shift, Syn.subst_var, Syn.up_zero] at hid'
      have hq := Prf.allE (var 0) hid'
      simp only [Fm.subst_imp, Fm.subst_eq, subst_lt, subst_rationalProduct, subst_cyclicTensor,
        subst_rationalProjector, subst_inst2, subst_pairT, subst_unit, subst_rationalScale, subst_natCode,
        Syn.subst_var, Syn.inst_zero, subst_inst_shift_local] at hq
      have hrow := hq.impE (by simpa only [Syn.shift] using Prf.hyp0)
      have h0 := reindexUnitRow_at_zero (Γ := Δr) F (var 0) (Syn.shift p) (Syn.shift N) (Syn.shift x)
      have hcong : Δr ⊢[PRAAx]
          rationalProduct (cyclicTensor (Syn.shift L)) (Syn.shift L) (rationalProjector (Syn.shift L))
            (inst2 (reindexUnitRow F) (var 0) (pairT zero (reindexUnitData (Syn.shift p) (Syn.shift N) (Syn.shift x)))) ≐
          rationalProduct (cyclicTensor (Syn.shift L)) (Syn.shift L) (rationalProjector (Syn.shift L))
            (inst2 F (var 0) (pairT (unit (Syn.shift p) (Syn.shift N)) (Syn.shift x))) := by
        ipra_congr (rationalProduct (cyclicTensor (var 0)) (var 0) (var 1) (var 2) : PTm 3)
          with [.eqRefl (Syn.shift L), .eqRefl _, h0] using [subst_rationalProduct, subst_cyclicTensor]
      have hwr : Δr ⊢[PRAAx]
          rationalScale (Syn.shift L) (natCode (inst2 W (var 0) (Syn.shift x))) (rationalProjector (Syn.shift L)) ≐
          rationalScale (Syn.shift L)
            (natCode (inst2 (reindexWeight W) (var 0) (reindexUnitData (Syn.shift p) (Syn.shift N) (Syn.shift x))))
            (rationalProjector (Syn.shift L)) := by
        ipra_congr (rationalScale (var 0) (natCode (var 1)) (var 2) : PTm 3)
          with [.eqRefl (Syn.shift L), (reindexWeight_at W (var 0) (Syn.shift p) (Syn.shift N) (Syn.shift x)).eqSymm, .eqRefl _]
          using [subst_rationalScale, subst_natCode]
      simpa only [Δr, reindexUnitData, Syn.shift, subst_pairT] using hcong.eqTrans (hrow.eqTrans hwr)
    · refine .allI (.impI ?_)
      let Δr := lt (var 0) (Syn.shift R) :: Γ.map Fm.shift
      have hL' : Δr ⊢[PRAAx] le one (Syn.shift L) := by
        simpa only [Fm.shift, subst_le, subst_one_local, Syn.shift] using hL.shift.wk
      have hp' : Δr ⊢[PRAAx] le one (Syn.shift p) := by
        simpa only [Fm.shift, subst_le, subst_one_local, Syn.shift] using hp.shift.wk
      have hinv' := Prf.wk (ψ := lt (var 0) (Syn.shift R)) (Prf.shift hinv)
      simp only [Fm.shift, Fm.subst_all, Fm.subst_imp, subst_lt, subst_unitInvariantAll,
        subst_pairT, Syn.subst_up_shift, Syn.subst_var, Syn.up_zero] at hinv'
      have hqi := Prf.allE (var 0) hinv'
      simp only [Fm.subst_imp, subst_lt, subst_unitInvariantAll, subst_pairT,
        Syn.subst_var, Syn.inst_zero, subst_inst_shift_local] at hqi
      have hr_lt : Δr ⊢[PRAAx] lt (var 0) (Syn.shift R) := Prf.hyp0
      have hri : Δr ⊢[PRAAx] unitInvariantAll (rowAt F) (Syn.shift L) (size (Syn.shift p) (Syn.shift N) (Syn.shift N)) (pairT (var 0) (Syn.shift x)) := by
        simpa only [Δr, Syn.shift, subst_size] using hqi.impE hr_lt
      have hdiag' := Prf.wk (ψ := lt (var 0) (Syn.shift R)) (Prf.shift hdiag)
      simp only [Fm.shift, Fm.subst_all, Fm.subst_imp, Fm.subst_eq, subst_lt,
        subst_rationalProduct, subst_cyclicTensor, subst_rationalProjector, subst_cyclicPairingSum,
        subst_pairT, subst_rationalScale, subst_natCode, PTm.subst_mul, subst_glOrder, subst_inst2,
        Syn.subst_up_shift, Syn.subst_var, Syn.up_zero] at hdiag'
      have hqd := Prf.allE (var 0) hdiag'
      simp only [Fm.subst_imp, Fm.subst_eq, subst_lt, subst_rationalProduct, subst_cyclicTensor,
        subst_rationalProjector, subst_cyclicPairingSum, subst_pairT, subst_rationalScale,
        subst_natCode, PTm.subst_mul, subst_glOrder, subst_inst2,
        Syn.subst_var, Syn.inst_zero, subst_inst_shift_local] at hqd
      have hrd' := hqd.impE (by simpa only [Syn.shift] using Prf.hyp0)
      have hrd : Δr ⊢[PRAAx] rationalProduct (cyclicTensor (Syn.shift L)) (Syn.shift L) (rationalProjector (Syn.shift L)) (cyclicPairingSum (rowAt F) (rowAt F) (Syn.shift L) (size (Syn.shift p) (Syn.shift N) (Syn.shift N)) (pairT (var 0) (Syn.shift x)) (pairT (var 0) (Syn.shift x))) ≐ rationalScale (Syn.shift L) (natCode (glOrder (Syn.shift p) (Syn.shift N) * inst2 W (var 0) (Syn.shift x))) (rationalProjector (Syn.shift L)) := by
        simpa only [Δr, Syn.shift, subst_size] using hrd'
      have hre := cyclicPairingSum_reindexUnitRow_mul_projector F hL' hp' hri hri
      have hwd : Δr ⊢[PRAAx]
          rationalScale (Syn.shift L)
            (natCode (glOrder (Syn.shift p) (Syn.shift N) * inst2 W (var 0) (Syn.shift x)))
            (rationalProjector (Syn.shift L)) ≐
          rationalScale (Syn.shift L)
            (natCode (glOrder (Syn.shift p) (Syn.shift N) *
              inst2 (reindexWeight W) (var 0) (reindexUnitData (Syn.shift p) (Syn.shift N) (Syn.shift x))))
            (rationalProjector (Syn.shift L)) := by
        ipra_congr (rationalScale (var 0) (natCode (var 1 * var 2)) (var 3) : PTm 4)
          with [.eqRefl (Syn.shift L), .eqRefl (glOrder (Syn.shift p) (Syn.shift N)),
            (reindexWeight_at W (var 0) (Syn.shift p) (Syn.shift N) (Syn.shift x)).eqSymm, .eqRefl _]
          using [subst_rationalScale, subst_natCode, PTm.subst_mul]
      simpa only [Δr, reindexUnitData, Syn.shift, subst_pairT, subst_glOrder, subst_size] using hre.eqTrans (hrd.eqTrans hwd)
    · refine .allI (.impI (.allI (.impI (.impI ?_))))
      change Γ ⊢[PRAAx] rowUnitInvAll F L R (size p N N) x at hinv
      change Γ ⊢[PRAAx] rowOrthAll F L R (size p N N) x at horth
      let Δ2 := neg (Syn.shift (var 0) ≐ var 0) :: lt (var 0) (Syn.shift (Syn.shift R)) ::
        (lt (var 0) (Syn.shift R)).shift :: (Γ.map Fm.shift).map Fm.shift
      have hL2 : Δ2 ⊢[PRAAx] le one (Syn.shift (Syn.shift L)) := by
        simpa only [Fm.shift, subst_le, subst_one_local, Syn.shift] using hL.shift.shift.wk.wk.wk
      have hp2 : Δ2 ⊢[PRAAx] le one (Syn.shift (Syn.shift p)) := by
        simpa only [Fm.shift, subst_le, subst_one_local, Syn.shift] using hp.shift.shift.wk.wk.wk
      have hr1 : Δ2 ⊢[PRAAx] lt (Syn.shift (var 0)) (Syn.shift (Syn.shift R)) := by
        have hraw : Δ2 ⊢[PRAAx] (lt (var 0) (Syn.shift R)).shift :=
          Prf.hyp (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
        simpa only [Fm.shift, subst_lt, Syn.shift] using hraw
      have hr2 : Δ2 ⊢[PRAAx] lt (var 0) (Syn.shift (Syn.shift R)) :=
        Prf.hyp (List.Mem.tail _ (List.Mem.head _))
      have hne : Δ2 ⊢[PRAAx] neg (Syn.shift (var 0) ≐ var 0) := Prf.hyp0
      have hinv2 : Δ2 ⊢[PRAAx] rowUnitInvAll F (Syn.shift (Syn.shift L)) (Syn.shift (Syn.shift R))
          (size (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift N)) (Syn.shift (Syn.shift N)))
          (Syn.shift (Syn.shift x)) := by
        simpa only [Fm.shift, subst_rowUnitInvAll, subst_size, Syn.shift] using hinv.shift.shift.wk.wk.wk
      have horth2 : Δ2 ⊢[PRAAx] rowOrthAll F (Syn.shift (Syn.shift L)) (Syn.shift (Syn.shift R))
          (size (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift N)) (Syn.shift (Syn.shift N)))
          (Syn.shift (Syn.shift x)) := by
        simpa only [Fm.shift, subst_rowOrthAll, subst_size, Syn.shift] using horth.shift.shift.wk.wk.wk
      have hre := cyclicPairingSum_reindexUnitRow_mul_projector F hL2 hp2
        (rowUnitInvAll_at hinv2 hr1) (rowUnitInvAll_at hinv2 hr2)
      have hzero := rowOrthAll_at horth2 hr1 hr2 hne
      simpa only [Δ2, reindexUnitData, Syn.shift, subst_pairT, subst_size, List.map_cons] using hre.eqTrans hzero

  have hws := sumF_reindexWeight (Γ := Γ) W R p N x
  exact .andI hraw.andE₁ (.andI (hraw.andE₂.andE₁.eqTrans (natCode_congr hws))
    (hraw.andE₂.andE₂.eqTrans (natCode_congr (congrMul (.eqRefl (glOrder p N)) hws))))

/-- Square-weight body `D(r, x) * D(r, x)` for degree-weighted packet budgets. -/
def sqWeightBody (D : PTm 2) : PTm 2 := inst2 D (var 0) (var 1) * inst2 D (var 0) (var 1)

private theorem sqWeightBody_at (D : PTm 2) (r x : PTm n) :
    inst2 (sqWeightBody D) r x = inst2 D r x * inst2 D r x := by
  change Syn.subst ![r, x] (inst2 D (var 0) (var 1) * inst2 D (var 0) (var 1)) = _
  simp only [PTm.subst_mul, subst_inst2, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]

/-- Degree-weighted `GL_N(𝔽_p)` grouped packet budget (`single_place_packets.md` lines 39–44):
with packet weights `W(r, x) = D(r, x)²`, the grouped packet satisfies
`F_S(I_N) ≐ ∑_{r<R} D(r, x)²` and `∑_{g ∈ GL_N} F_S(g)² ≐ |GL_N(𝔽_p)| · ∑_{r<R} D(r, x)²`. -/
theorem gl_degree_weighted_packet_budget (F D : PTm 2) {L p N R x : PTm n}
    (hL : Γ ⊢[PRAAx] le one L) (hp : Γ ⊢[PRAAx] le one p)
    (hinv : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift R) ⟶
      unitInvariantAll (rowAt F) (Syn.shift L) (Syn.shift (size p N N)) (pairT (var 0) (Syn.shift x))))
    (hid : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift R) ⟶
      rationalProduct (cyclicTensor (Syn.shift L)) (Syn.shift L)
        (rationalProjector (Syn.shift L))
        (inst2 F (var 0) (pairT (unit (Syn.shift p) (Syn.shift N)) (Syn.shift x))) ≐
      rationalScale (Syn.shift L) (natCode (inst2 D (var 0) (Syn.shift x) * inst2 D (var 0) (Syn.shift x)))
        (rationalProjector (Syn.shift L))))
    (hdiag : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift R) ⟶
      rationalProduct (cyclicTensor (Syn.shift L)) (Syn.shift L)
        (rationalProjector (Syn.shift L))
        (cyclicPairingSum (rowAt F) (rowAt F) (Syn.shift L) (Syn.shift (size p N N))
          (pairT (var 0) (Syn.shift x)) (pairT (var 0) (Syn.shift x))) ≐
      rationalScale (Syn.shift L)
        (natCode (glOrder (Syn.shift p) (Syn.shift N) * (inst2 D (var 0) (Syn.shift x) * inst2 D (var 0) (Syn.shift x))))
        (rationalProjector (Syn.shift L))))
    (horth : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift R) ⟶
      Fm.all (lt (var 0) (Syn.shift (Syn.shift R)) ⟶
        neg (Syn.shift (var 0) ≐ var 0) ⟶
        rationalProduct (cyclicTensor (Syn.shift (Syn.shift L))) (Syn.shift (Syn.shift L))
          (rationalProjector (Syn.shift (Syn.shift L)))
          (cyclicPairingSum (rowAt F) (rowAt F) (Syn.shift (Syn.shift L)) (Syn.shift (Syn.shift (size p N N)))
            (pairT (Syn.shift (var 0)) (Syn.shift (Syn.shift x)))
            (pairT (var 0) (Syn.shift (Syn.shift x)))) ≐
        rationalZero (Syn.shift (Syn.shift L))))) :
    let px := pairT L (pairT R (reindexUnitData p N x))
    Γ ⊢[PRAAx]
      unitInvariantAll (groupedRow (reindexUnitRow F)) L (size p N N) px ⋏
      (projectorReadout L (inst2 (groupedRow (reindexUnitRow F)) zero px) ≐
        natCode (ap2 (sumF (sqWeightBody D)) R x)) ⋏
      (readoutGramSum (groupedRow (reindexUnitRow F)) (groupedRow (reindexUnitRow F))
        L (size p N N) px px ≐
        natCode (glOrder p N * ap2 (sumF (sqWeightBody D)) R x)) :=
  gl_grouped_packet_budget F (sqWeightBody D) hL hp hinv (by simpa only [sqWeightBody_at] using hid) (by simpa only [sqWeightBody_at] using hdiag) horth

end LeanProofs.IPRA.Algebra.FiniteFields.AllowedPacketBudget

