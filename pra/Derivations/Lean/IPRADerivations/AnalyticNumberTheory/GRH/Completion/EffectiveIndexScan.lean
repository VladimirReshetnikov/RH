import IPRADerivations.AnalyticNumberTheory.GRH.Completion.EffectiveIndexSupport
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.Elementary.HarmonicUpper
import IPRADerivations.AnalyticNumberTheory.PrimeNumberTheorem.Moduli.HarmonicChebyshev
import IPRADerivations.Core.Fubini

/-!
# The source index product is bounded by a level power and a harmonic power

With `S(a, U) = Σ_{1 ≤ j ≤ a} ⌊U / j⌋` (`Harmonic.S`), the main theorem `index_product_le` derives

    indexProduct N X d q m U E ≤ (N + 1) ^ E · (X + 1) ^ S(X, U)

for arbitrary terms in an arbitrary context, without hypotheses. Here
`SourceIndexProduct.indexProduct` is the product over the scan `p < N + 1 + X` of the factors
`p ^ e(p)` on the support of the index loss, with `e(N) = E` and `e(p) = ⌊U / p⌋` for `p ≠ N`.

The proof is one induction on the scan length. The invariant `Bounds` holds the two inequalities

    scan(len) ≤ (N + 1) ^ (E · c(len)) · (X + 1) ^ S(len - 1, U),
    scan(len) ≤ (N + 1) ^ (E · c(len)) · (X + 1) ^ S(X, U),

where `c(len)` (`levelCount`) counts the positions below `len` that are equal to `N`; it is at
most one. A step at the level multiplies by at most `(N + 1) ^ E`. A step at `p ≠ N` with
`1 ≤ p < X` multiplies by at most `(X + 1) ^ ⌊U / p⌋`, which is the increment of the first
harmonic power. Every other step multiplies by at most one.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.EffectiveIndexScan

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Harmonic (S hB S_at_succ)
open LeanProofs.IPRA.AnalyticNumberTheory.HarmonicChebyshev (S_mono)
open LeanProofs.IPRA.Combinatorics.BinomialTheorem (congrPw)
open SourceIndexArithmetic (factor)
open SourceIndexProduct (exponent scanProduct scan_product_succ indexProduct)
open EffectiveIndexSupport

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-! ## The level count -/

/-- The number of positions below `len` that are equal to `N`. -/
def levelCount (N len : PTm k) : PTm k := dS (one : PTm 2) len N zero

ipra_subst levelCount [subst_ap2, subst_pairT]

/-- A scan step adds the level bit of its position to the level count. -/
theorem levelCount_succ (N p : PTm k) :
    Γ ⊢[PRAAx] levelCount N (succ p) ≐ levelCount N p + eqb p N := by
  have h := dS_succ (Γ := Γ) (one : PTm 2) p N zero
  have e : inst2 (one : PTm 2) p (zero : PTm k) = one := by simp [inst2]
  rw [e] at h
  exact h.eqTrans (congrAdd (.eqRefl _) ((Common.mul_one_right _).eqTrans (eqb_comm' N p)))

/-- At most one position is equal to the level. -/
theorem levelCount_le_one (N len : PTm k) : Γ ⊢[PRAAx] le (levelCount N len) one := by
  have e : inst2 (one : PTm 2) N (zero : PTm k) = one := by simp [inst2]
  refine .orE (lt_or_le N len) ?_ ?_
  · have h := sum_delta (one : PTm 2) (x := (zero : PTm k)) (Prf.hyp0 : (lt N len :: Γ) ⊢[PRAAx] lt N len)
    rw [e] at h
    exact le_congr h.eqSymm (.eqRefl _) (le_refl one)
  · have h := sum_delta_zero (one : PTm 2) (x := (zero : PTm k))
      (Prf.hyp0 : (le len N :: Γ) ⊢[PRAAx] le len N)
    exact le_congr h.eqSymm (.eqRefl _) (zero_le one)

/-! ## The two powers of the invariant -/

/-- `(N + 1) ^ (E · c(len))`. -/
def levelPower (N E len : PTm k) : PTm k := pw (succ N) (E * levelCount N len)

/-- `(X + 1) ^ S(a, U)`. -/
def harmonicPower (X U a : PTm k) : PTm k := pw (succ X) (S a U)

ipra_subst levelPower [subst_levelCount, subst_ap2]
ipra_subst harmonicPower [subst_ap2]

private theorem le_of_eq {a b : PTm k} (h : Γ ⊢[PRAAx] a ≐ b) : Γ ⊢[PRAAx] le a b :=
  le_congr (.eqRefl _) h (le_refl _)

private theorem pred_le (a : PTm k) : Γ ⊢[PRAAx] le (pred a) a := by
  refine .orE (zero_or_succ a) ?_ ?_
  · exact le_congr ((congrPred Prf.hyp0).eqTrans pred_zero).eqSymm (.eqRefl _) (zero_le a)
  · exact le_congr (.eqRefl _) (Prf.hyp0 : ((a ≐ succ (pred a)) :: Γ) ⊢[PRAAx] a ≐ succ (pred a)).eqSymm
      (le_succ_self (pred a))

/-- At the level the level power gains the factor `(N + 1) ^ E`. -/
theorem levelPower_at_level {p N : PTm k} (E : PTm k) (h : Γ ⊢[PRAAx] eqb p N ≐ one) :
    Γ ⊢[PRAAx] levelPower N E (succ p) ≐ levelPower N E p * pw (succ N) E := by
  have count := (levelCount_succ (Γ := Γ) N p).eqTrans (congrAdd (.eqRefl _) h)
  have expo : Γ ⊢[PRAAx] E * levelCount N (succ p) ≐ E * levelCount N p + E :=
    (congrMul (.eqRefl E) count).eqTrans (by ipra_ring)
  exact (congrPw (.eqRefl _) expo).eqTrans (pw_add _ _ _)

/-- Away from the level the level power is unchanged. -/
theorem levelPower_off_level {p N : PTm k} (E : PTm k) (h : Γ ⊢[PRAAx] eqb p N ≐ zero) :
    Γ ⊢[PRAAx] levelPower N E (succ p) ≐ levelPower N E p :=
  congrPw (.eqRefl _) (congrMul (.eqRefl E)
    ((levelCount_succ N p).eqTrans ((congrAdd (.eqRefl _) h).eqTrans (add_zero _))))

/-- The harmonic power is nondecreasing in the length of its sum. -/
theorem harmonicPower_mono {a b : PTm k} (X U : PTm k) (h : Γ ⊢[PRAAx] le a b) :
    Γ ⊢[PRAAx] le (harmonicPower X U a) (harmonicPower X U b) :=
  pw_le_pw_exp (Common.one_le_succ X) (S_mono U h)

/-- At a positive length the harmonic power gains the factor `(X + 1) ^ ⌊U / p⌋`. -/
theorem harmonicPower_succ {p : PTm k} (X U : PTm k) (hp : Γ ⊢[PRAAx] p ≐ succ (pred p)) :
    Γ ⊢[PRAAx] harmonicPower X U p ≐ harmonicPower X U (pred p) * pw (succ X) (quo U p) := by
  have sum : Γ ⊢[PRAAx] S p U ≐ S (pred p) U + quo U p :=
    (congrAp2 (sumF hB) hp (.eqRefl U)).eqTrans
      ((S_at_succ (pred p) U).eqTrans (congrAdd (.eqRefl _) (congrAp2 quoF (.eqRefl U) hp.eqSymm)))
  exact (congrPw (.eqRefl _) sum).eqTrans (pw_add _ _ _)

/-! ## The invariant -/

/-- The two bounds of the scan carried by the induction on its length. -/
def Bounds (N X d q m U E len : PTm k) : Fm PTm k :=
  le (scanProduct N X d q m U E len) (levelPower N E len * harmonicPower X U (pred len)) ⋏
    le (scanProduct N X d q m U E len) (levelPower N E len * harmonicPower X U X)

ipra_subst Bounds [subst_scanProduct, subst_levelPower, subst_harmonicPower]

private theorem advance {s s' fac lev lev' B B' G H : PTm k}
    (hs : Γ ⊢[PRAAx] s' ≐ s * fac) (ih : Γ ⊢[PRAAx] le s (lev * B))
    (hf : Γ ⊢[PRAAx] le fac (G * H)) (hlev : Γ ⊢[PRAAx] le (lev * G) lev')
    (hB : Γ ⊢[PRAAx] le (B * H) B') : Γ ⊢[PRAAx] le s' (lev' * B') :=
  le_congr hs.eqSymm (.eqRefl _)
    (le_trans (le_congr (.eqRefl _) (by ipra_ring) (Common.mul_le_mul ih hf))
      (Common.mul_le_mul hlev hB))

/-- The empty scan satisfies both bounds. -/
theorem bounds_zero (N X d q m U E : PTm k) : Γ ⊢[PRAAx] Bounds N X d q m U E zero := by
  have start (a : PTm k) : Γ ⊢[PRAAx]
      le (scanProduct N X d q m U E zero) (levelPower N E zero * harmonicPower X U a) :=
    le_congr (scan_zero N X d q m U E).eqSymm (.eqRefl _)
      (Common.one_le_mul _ _ (pw_one_le (Common.one_le_succ N) _) (pw_one_le (Common.one_le_succ X) _))
  exact .andI (start _) (start _)

/-- A step whose factor is absorbed by the level power preserves both bounds. -/
private theorem step_absorbed {N X d q m U E p G : PTm k}
    (ih : Γ ⊢[PRAAx] Bounds N X d q m U E p)
    (hf : Γ ⊢[PRAAx] le (factor p N X d q m (exponent p N U E)) G)
    (hlev : Γ ⊢[PRAAx] le (levelPower N E p * G) (levelPower N E (succ p))) :
    Γ ⊢[PRAAx] Bounds N X d q m U E (succ p) := by
  unfold Bounds at ih ⊢
  have hs := scan_product_succ (Γ := Γ) N X d q m U E p
  have hf' : Γ ⊢[PRAAx] le (factor p N X d q m (exponent p N U E)) (G * one) :=
    le_congr (.eqRefl _) (Common.mul_one_right' G) hf
  have grow : Γ ⊢[PRAAx]
      le (harmonicPower X U (pred p) * one) (harmonicPower X U (pred (succ p))) :=
    le_congr (Common.mul_one_right' _) (.eqRefl _)
      (harmonicPower_mono X U (le_congr (.eqRefl _) (pred_succ p).eqSymm (pred_le p)))
  have same : Γ ⊢[PRAAx] le (harmonicPower X U X * one) (harmonicPower X U X) :=
    le_of_eq (Common.mul_one_right _)
  exact .andI (advance hs ih.andE₁ hf' hlev grow) (advance hs ih.andE₂ hf' hlev same)

/-- A step at a positive position below the cutoff and away from the level preserves both
bounds: its factor is the increment of the harmonic power. -/
private theorem step_harmonic {N X d q m U E p : PTm k}
    (ih : Γ ⊢[PRAAx] Bounds N X d q m U E p) (h0 : Γ ⊢[PRAAx] eqb p N ≐ zero)
    (hlt : Γ ⊢[PRAAx] lt p X) (hp : Γ ⊢[PRAAx] p ≐ succ (pred p)) :
    Γ ⊢[PRAAx] Bounds N X d q m U E (succ p) := by
  unfold Bounds at ih ⊢
  have hs := scan_product_succ (Γ := Γ) N X d q m U E p
  have hf : Γ ⊢[PRAAx] le (factor p N X d q m (exponent p N U E)) (one * pw (succ X) (quo U p)) :=
    le_congr (.eqRefl _) (one_mul _).eqSymm
      (factor_off_level_le X d q m U E h0 (le_trans (le_of_lt hlt) (le_succ_self X))
        (Common.one_le_succ X))
  have hlev : Γ ⊢[PRAAx] le (levelPower N E p * one) (levelPower N E (succ p)) :=
    le_of_eq ((Common.mul_one_right _).eqTrans (levelPower_off_level E h0).eqSymm)
  have here : Γ ⊢[PRAAx] harmonicPower X U p ≐ harmonicPower X U (pred (succ p)) :=
    congrPw (.eqRefl _) (congrAp2 (sumF hB) (pred_succ p).eqSymm (.eqRefl U))
  have grow : Γ ⊢[PRAAx]
      le (harmonicPower X U (pred p) * pw (succ X) (quo U p)) (harmonicPower X U (pred (succ p))) :=
    le_congr (harmonicPower_succ X U hp) here (le_refl _)
  have capped : Γ ⊢[PRAAx]
      le (harmonicPower X U (pred p) * pw (succ X) (quo U p)) (harmonicPower X U X) :=
    le_congr (harmonicPower_succ X U hp) (.eqRefl _) (harmonicPower_mono X U (le_of_lt hlt))
  exact .andI (advance hs ih.andE₁ hf hlev grow) (advance hs ih.andE₁ hf hlev capped)

/-- Every scan step preserves both bounds. -/
theorem bounds_succ {N X d q m U E p : PTm k} (ih : Γ ⊢[PRAAx] Bounds N X d q m U E p) :
    Γ ⊢[PRAAx] Bounds N X d q m U E (succ p) := by
  have keep {Δ : List (Fm PTm k)} (h : Δ ⊢[PRAAx] eqb p N ≐ zero) :
      Δ ⊢[PRAAx] le (levelPower N E p * one) (levelPower N E (succ p)) :=
    le_of_eq ((Common.mul_one_right _).eqTrans (levelPower_off_level E h).eqSymm)
  refine .orE (Common.eqb_zero_or_one p N) ?_ ?_
  · refine .orE (lt_or_le p X) ?_ ?_
    · refine .orE (zero_or_succ p) ?_ ?_
      · exact step_absorbed ih.wk.wk.wk
          (factor_at_zero_le_one X d q m U E Prf.hyp2 Prf.hyp0) (keep Prf.hyp2)
      · exact step_harmonic ih.wk.wk.wk Prf.hyp2 Prf.hyp1 Prf.hyp0
    · exact step_absorbed ih.wk.wk
        (le_of_eq (factor_beyond_cutoff d q m U E Prf.hyp1 Prf.hyp0)) (keep Prf.hyp1)
  · exact step_absorbed ih.wk
      (le_congr (factor_at_level X d q m U E Prf.hyp0).eqSymm (.eqRefl _)
        (pw_le_pw E (le_succ_self N)))
      (le_of_eq (levelPower_at_level E Prf.hyp0).eqSymm)

/-- Both bounds hold at every scan length. -/
theorem scan_bounds (N X d q m U E len : PTm k) : Γ ⊢[PRAAx] Bounds N X d q m U E len := by
  let φ : Fm PTm (k + 1) := Bounds (Syn.shift N) (Syn.shift X) (Syn.shift d) (Syn.shift q)
    (Syn.shift m) (Syn.shift U) (Syn.shift E) (var 0)
  have all : Γ ⊢[PRAAx] Fm.all φ := by
    refine PRA.qfInd φ ⟨le_QF _ _, le_QF _ _⟩ ?_ ?_
    · simp only [φ, subst_Bounds, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift]
      exact bounds_zero N X d q m U E
    · simp only [φ, subst_Bounds, Syn.subst_var, Syn.repl_zero, subst_repl_shift]
      exact bounds_succ Prf.hyp0
  simpa only [φ, subst_Bounds, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using all.allE len

/-- The source index product is at most `(N + 1) ^ E · (X + 1) ^ S(X, U)`, where
`S(X, U) = Σ_{1 ≤ j ≤ X} ⌊U / j⌋`. -/
theorem index_product_le (N X d q m U E : PTm k) :
    Γ ⊢[PRAAx] le (indexProduct N X d q m U E) (pw (succ N) E * pw (succ X) (S X U)) := by
  have h := scan_bounds (Γ := Γ) N X d q m U E (succ N + X)
  unfold Bounds at h
  have lev : Γ ⊢[PRAAx] le (levelPower N E (succ N + X)) (pw (succ N) E) :=
    pw_le_pw_exp (Common.one_le_succ N)
      (le_congr (.eqRefl _) (Common.mul_one_right E) (mul_le_mul_left E (levelCount_le_one N _)))
  exact le_trans h.andE₂ (mul_le_mul_right _ lev)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.EffectiveIndexScan
