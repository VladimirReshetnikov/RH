import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedCorrection
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedHorizontal
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedKernelSpan
import IPRADerivations.Combinatorics.FiberTranslations
import IPRADerivations.Core.Fubini

/-! # Block affine fiber counts and line-hyperplane incidence in iPRA

1. **General block affine fiber count** (arbitrary modulus `p ≥ 2`, prime or composite):
   Given a left-invertible `t × d` matrix `V` (`R V = I_d`) and any `m × d` matrices `A, C`,
   `blockFiberCount p m t d A V C` counts `X < size p m t` with `A + X V = C`.
   Theorem `blockFiberCount_mul_size` proves `count * size p m d = size p m t`, and
   `blockFiberCount_eq_size` yields `count = size p m r` when `t = d + r`.
2. **Prime-field nonzero column section and line-hyperplane incidence**:
   For prime `p` and nonzero `V < size p t 1`, `nonzero_column_section` produces a `1 × t`
   row `R` with `R V = I_1`. Specializing to normalized coordinate-0 linear forms
   `normLineForm p t X = horizontal p 1 1 (unit p 1) X` gives:
   * `lineIncidenceCount_on_line`: `eqb z₀ (unit p 1) * p^t` on the first coordinate line;
   * `lineIncidenceCount_off_line`: `p^(t - 1)` off the first coordinate line;
   * `lineIncidence_weighted_sum`: the exact iPRA analogue of `LineCount.sum_sum_dotProduct_eq_one_eq_smul`. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports
open LeanProofs.IPRA.Algebra.FiniteFields (companion_extension companion_one linear_one extensionSplitter)
open LeanProofs.IPRA.Algebra.WordTranslations (translate translate_at permutations)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH (test_of_prime)
open LeanProofs.IPRA.Combinatorics.FiniteRetraction (embeds subst_embeds identifies_sum)
open LeanProofs.IPRA.Foundations.SingleIndexSums (single_sum sum_supported_at)
open LeanProofs.IPRA.Foundations.BoundedReflection (one_ne_zero)
open LeanProofs.IPRA.Foundations.FiniteSetExponential (rem_of_lt)
open LeanProofs.IPRA (oB pB oB_at pB_at fubini)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.PacketLanguage (primeCode)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {p m t d r N A V C R X Z z₀ z : PTm n}

private theorem digit_zero_eq (K x : PTm n) :
    Γ ⊢[PRAAx] Foundations.RuntimePermutationWords.digit K x zero ≐ rem x K := by
  unfold Foundations.RuntimePermutationWords.digit
  exact congrAp2 remF
    ((congrAp2 quoF (.eqRefl x) (pw_zero K)).eqTrans
      (Division.quo_eq_mul (.eqRefl one) (IPRA.one_mul x).eqSymm))
    (.eqRefl K)

private theorem digit_zero_of_lt {K x : PTm n} (hK : Γ ⊢[PRAAx] le one K)
    (hx : Γ ⊢[PRAAx] lt x K) :
    Γ ⊢[PRAAx] Foundations.RuntimePermutationWords.digit K x zero ≐ x :=
  (digit_zero_eq K x).eqTrans (rem_of_lt (Common.pos_of_one_le hK) hx)

private theorem eq_succ_monus_one {a : PTm n} (ha : Γ ⊢[PRAAx] le one a) :
    Γ ⊢[PRAAx] a ≐ succ (monus a one) :=
  (eq_add_of_le ha).eqTrans
    ((IPRA.add_comm one (monus a one)).eqTrans (succ_eq_add_one (monus a one)).eqSymm)

/-! ## Section 1: General block affine fiber count -/

def blockFiberData (p m t d A V C : PTm n) :=
  pairT (pairT (shape p m d) (pairT t A)) (pairT V C)

def blockFiberTest : PTm 2 :=
  let s := fstT (fstT (var 1))
  let p := fstT s
  let m := fstT (sndT s)
  let d := sndT (sndT s)
  let ta := sndT (fstT (var 1))
  let t := fstT ta
  let A := sndT ta
  let vc := sndT (var 1)
  eqb (add p m d A (mul p m t d (var 0) (fstT vc))) (sndT vc)

def blockFiberCount (p m t d A V C : PTm n) :=
  ap2 (sumF blockFiberTest) (size p m t) (blockFiberData p m t d A V C)

ipra_subst blockFiberData [subst_shape]
ipra_subst blockFiberCount [subst_size, subst_blockFiberData]

theorem blockFiberTest_at (p m t d A V C X : PTm n) :
    Γ ⊢[PRAAx] inst2 blockFiberTest X (blockFiberData p m t d A V C) ≐
      eqb (add p m d A (mul p m t d X V)) C := by
  unfold blockFiberData shape
  ipra_eval [blockFiberTest, subst_eqb, subst_add, subst_mul]

private def perturbFiberBody : PTm 3 :=
  let r := fstT (var 2)
  let data := sndT (var 2)
  let s := fstT (fstT data)
  let p := fstT s
  let m := fstT (sndT s)
  let d := sndT (sndT s)
  let t := fstT (sndT (fstT data))
  eqb (add p m d (sndT (sndT (fstT data)))
        (mul p m t d (perturb p m d t (var 1) (var 0) r) (fstT (sndT data))))
      (sndT (sndT data))

private theorem perturbFiberBody_at (p m t d A V C R Z X : PTm n) :
    Γ ⊢[PRAAx] inst3 perturbFiberBody Z X (pairT R (blockFiberData p m t d A V C)) ≐
      eqb (add p m d A (mul p m t d (perturb p m d t X Z R) V)) C := by
  unfold blockFiberData shape
  ipra_eval [perturbFiberBody, subst_eqb, subst_add, subst_mul, subst_perturb]

theorem blockFiberCount_mul_size (hp : Γ ⊢[PRAAx] le two p)
    (hc : Γ ⊢[PRAAx] lt C (size p m d))
    (hrv : Γ ⊢[PRAAx] mul p d t d R V ≐ unit p d) :
    Γ ⊢[PRAAx] blockFiberCount p m t d A V C * size p m d ≐ size p m t := by
  have swap := fubini (Γ := Γ) perturbFiberBody (size p m d) (size p m t)
    (pairT R (blockFiberData p m t d A V C))
  have lhs_eq : Γ ⊢[PRAAx] ap2 (sumF (oB perturbFiberBody)) (size p m d)
      (pairT (size p m t) (pairT R (blockFiberData p m t d A V C))) ≐
      blockFiberCount p m t d A V C * size p m d := by
    refine (SumTactics.sum_const_of _ (size p m d) (blockFiberCount p m t d A V C)
      (pairT (size p m t) (pairT R (blockFiberData p m t d A V C))) ?_).eqTrans
      (IPRA.mul_comm _ _)
    ipra_enter [hz] with [hp, hrv] using [subst_blockFiberCount, subst_size, subst_blockFiberData]
    ipra_scope z sh Δ
    have h1' := le_trans Common.one_le_two hp
    have perm : Δ ⊢[PRAAx] embeds (translate false (var 0)) (translate true (var 0))
        (size (sh p) (sh m) (sh t)) (size (sh p) (sh m) (sh t))
        (pairT (mul (sh p) (sh m) (sh d) (sh t) z (sh R))
          (pairT zero (Algebra.WordTranslations.args (sh p) ((sh t)*(sh m)) zero))) := by
      ipra_rw [size_eq] using [subst_embeds]
      exact permutations _ _ _ _ _ h1'
    refine (oB_at perturbFiberBody z (size (sh p) (sh m) (sh t))
      (pairT (sh R) (blockFiberData (sh p) (sh m) (sh t) (sh d) (sh A) (sh V) (sh C)))).eqTrans ?_
    unfold blockFiberCount
    refine identifies_sum (f := rowB perturbFiberBody) (g := blockFiberTest)
      (N := size (sh p) (sh m) (sh t))
      (x := pairT z (pairT (sh R)
        (blockFiberData (sh p) (sh m) (sh t) (sh d) (sh A) (sh V) (sh C))))
      (y := blockFiberData (sh p) (sh m) (sh t) (sh d) (sh A) (sh V) (sh C))
      (.andI perm ?_)
    ipra_enter [hx] with [h1'] using [subst_size, subst_blockFiberData, subst_perturb,
      subst_inst2, Algebra.WordTranslations.subst_args]
    ipra_scope x sh₂ Δ₂
    refine (Fubini.row_pt perturbFiberBody (sh₂ z) x _).eqTrans ?_
    refine (perturbFiberBody_at (sh₂ (sh p)) (sh₂ (sh m)) (sh₂ (sh t))
      (sh₂ (sh d)) (sh₂ (sh A)) (sh₂ (sh V)) (sh₂ (sh C)) (sh₂ (sh R)) (sh₂ z) x).eqTrans ?_
    refine Prf.eqTrans ?_ (blockFiberTest_at (sh₂ (sh p)) (sh₂ (sh m)) (sh₂ (sh t))
      (sh₂ (sh d)) (sh₂ (sh A)) (sh₂ (sh V)) (sh₂ (sh C)) _).eqSymm
    have htrans := translate_at (Γ := Δ₂) false (var 0)
      (sh₂ (sh p)) (sh₂ (sh t) * sh₂ (sh m)) zero zero
      (mul (sh₂ (sh p)) (sh₂ (sh m)) (sh₂ (sh d)) (sh₂ (sh t)) (sh₂ z) (sh₂ (sh R))) x
    exact Common.congrEqb
      (add_eq _ _ _ (.eqRefl _) (mul_eq _ _ _ _ htrans.eqSymm (.eqRefl _))) (.eqRefl _)
  have rhs_eq : Γ ⊢[PRAAx] ap2 (sumF (pB perturbFiberBody)) (size p m t)
      (pairT (size p m d) (pairT R (blockFiberData p m t d A V C))) ≐ size p m t := by
    refine (SumTactics.sum_const_of _ (size p m t) one
      (pairT (size p m d) (pairT R (blockFiberData p m t d A V C))) ?_).eqTrans
      (Common.mul_one_right _)
    ipra_enter [hx] with [hp, hc, hrv] using [subst_size, subst_blockFiberData]
    ipra_scope x sh Δ
    refine (pB_at perturbFiberBody x (size (sh p) (sh m) (sh d))
      (pairT (sh R) (blockFiberData (sh p) (sh m) (sh t) (sh d) (sh A) (sh V) (sh C)))).eqTrans ?_
    refine single_sum _ (size (sh p) (sh m) (sh d))
      (correction (sh p) (sh m) (sh t) (sh d) x (sh V) (sh A) (sh C)) one _
      (correction_lt (sh m) (sh t) (sh d) x (sh V) (sh A) (sh C) (le_trans Common.one_le_two hp)) ?_
    ipra_enter [hz] with [hp, hc, hrv] using [subst_correction, subst_size, subst_blockFiberData]
    ipra_scope z sh₂ Δ₂
    exact (Fubini.col_pt perturbFiberBody z (sh₂ x)
      (pairT (sh₂ (sh R))
        (blockFiberData (sh₂ (sh p)) (sh₂ (sh m)) (sh₂ (sh t)) (sh₂ (sh d))
          (sh₂ (sh A)) (sh₂ (sh V)) (sh₂ (sh C))))).eqTrans
      ((perturbFiberBody_at (sh₂ (sh p)) (sh₂ (sh m)) (sh₂ (sh t)) (sh₂ (sh d))
          (sh₂ (sh A)) (sh₂ (sh V)) (sh₂ (sh C)) (sh₂ (sh R)) z (sh₂ x)).eqTrans
        ((correction_hit (sh₂ (sh A)) (sh₂ x) hp hc hz hrv).eqTrans
          (Common.mul_one_right _).eqSymm))
  exact lhs_eq.eqSymm.eqTrans (swap.eqTrans rhs_eq)

theorem size_add_cols (p m d r : PTm n) :
    Γ ⊢[PRAAx] size p m (d + r) ≐ size p m r * size p m d :=
  (size_eq p m (d + r)).eqTrans
    ((congrAp2 powF ((IPRA.add_mul d r m).eqTrans (IPRA.add_comm _ _)) (.eqRefl _)).eqTrans
      ((pw_add _ _ _).eqTrans (congrMul (size_eq p m r).eqSymm (size_eq p m d).eqSymm)))

theorem blockFiberCount_eq_size (hp : Γ ⊢[PRAAx] le two p)
    (ht : Γ ⊢[PRAAx] t ≐ d + r) (hc : Γ ⊢[PRAAx] lt C (size p m d))
    (hrv : Γ ⊢[PRAAx] mul p d t d R V ≐ unit p d) :
    Γ ⊢[PRAAx] blockFiberCount p m t d A V C ≐ size p m r := by
  have h1 := le_trans Common.one_le_two hp
  have sz : Γ ⊢[PRAAx] size p m t ≐ size p m r * size p m d := by
    ipra_rw [ht] using [subst_size]
    exact size_add_cols p m d r
  exact Common.mul_cancel_eq (Common.pos_of_one_le (zero_lt m d h1))
    ((IPRA.mul_comm _ _).eqTrans ((blockFiberCount_mul_size hp hc hrv).eqTrans
      (sz.eqTrans (IPRA.mul_comm _ _))))

/-! ## Section 2: Prime-field nonzero column section and line-hyperplane incidence -/

theorem nonzero_column_section (hp : Γ ⊢[PRAAx] prime p)
    (hv : Γ ⊢[PRAAx] lt V (size p t one)) (hne : Γ ⊢[PRAAx] neg (V ≐ zero)) :
    let R := extensionSplitter p one (monus p one) t zero (unit p t) zero zero V
    Γ ⊢[PRAAx] mul p one t one R V ≐ unit p one := by
  have h1 := le_trans Common.one_le_two hp.andE₁
  have p₀ : Γ ⊢[PRAAx] le one (ap1 primeCode p) :=
    le_congr (.eqRefl one) (test_of_prime hp).eqSymm (le_refl one)
  have sz0 : Γ ⊢[PRAAx] size p zero zero ≐ one :=
    (size_eq p zero zero).eqTrans
      ((congrAp2 powF (IPRA.zero_mul zero) (.eqRefl p)).eqTrans (pw_zero p))
  have hl : Γ ⊢[PRAAx] mul p zero t zero zero zero ≐ unit p zero := by
    have a : Γ ⊢[PRAAx] mul p zero t zero zero zero ≐ zero :=
      le_antisymm (Common.le_of_lt_succ (lt_congr (.eqRefl _) sz0 (mul_lt zero t zero zero zero h1)))
        (zero_le _)
    have b : Γ ⊢[PRAAx] unit p zero ≐ zero :=
      le_antisymm (Common.le_of_lt_succ (lt_congr (.eqRefl _) sz0 (unit_lt zero h1))) (zero_le _)
    exact a.eqTrans b.eqSymm
  have tm : Γ ⊢[PRAAx] mul p t t zero (unit p t) zero ≐ mul p t zero zero zero zero :=
    (mul_zero t t zero (unit p t) h1).eqTrans (mul_zero t zero zero zero h1).eqSymm
  have tv : Γ ⊢[PRAAx] mul p t t one (unit p t) V ≐
      mul p t one one V (Algebra.FiniteFields.companionMatrix p one (monus p one)) :=
    (unit_mul hp.andE₁ hv).eqTrans
      ((mul_unit hp.andE₁ hv).eqSymm.eqTrans
        (mul_eq p t one one (.eqRefl V) (companion_one p₀).eqSymm))
  have res : Γ ⊢[PRAAx] residual p t zero zero zero ≐ unit p t := by
    unfold residual
    ipra_rw [mul_zero t zero t zero h1] using [subst_sub]
    have hzu : Γ ⊢[PRAAx] unit p t ≐ add p t t zero (unit p t) :=
      (add_zero h1 (unit_lt t h1)).eqSymm.eqTrans (add_comm t t (unit p t) zero h1)
    exact (add_eq p t t hzu (.eqRefl _)).eqTrans (sub_add_left zero h1 (unit_lt t h1))
  have hne' : Γ ⊢[PRAAx] neg (mul p t t one (residual p t zero zero zero) V ≐ zero) :=
    .impI (hne.wk.impE ((unit_mul hp.andE₁.wk hv.wk).eqSymm.eqTrans
      ((mul_eq _ _ _ _ res.wk.eqSymm (.eqRefl _)).eqTrans Prf.hyp0)))
  exact (companion_extension (linear_one p₀) (zero_lt t zero h1) hl tm tv hne').andE₂

def normLineForm (p _t X : PTm n) := horizontal p one one (unit p one) X

ipra_subst normLineForm [subst_horizontal, subst_unit]

theorem normLineForm_mul_vertical (hp : Γ ⊢[PRAAx] le two p) (hn : Γ ⊢[PRAAx] N ≐ one + t)
    (hz₀ : Γ ⊢[PRAAx] lt z₀ (size p one one)) :
    Γ ⊢[PRAAx] mul p one N one (normLineForm p t X) (vertical p one t one z₀ V) ≐
      add p one one z₀ (mul p one t one X V) := by
  have h1 := le_trans Common.one_le_two hp
  unfold normLineForm
  refine (mul_horizontal_vertical one X z₀ V h1 hn (unit_lt one h1)).eqTrans ?_
  exact add_eq p one one (unit_mul hp hz₀) (.eqRefl _)

theorem size_one_cols (p t : PTm n) : Γ ⊢[PRAAx] size p one t ≐ pw p t :=
  (size_eq p one t).eqTrans (congrAp2 powF (Common.mul_one_right t) (.eqRefl p))

theorem size_one_one (p : PTm n) : Γ ⊢[PRAAx] size p one one ≐ p :=
  (size_one_cols p one).eqTrans (pw_one p)

theorem unit_one_eq_one (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] unit p one ≐ one := by
  have h1 := le_trans Common.one_le_two hp
  have e := unit_at hp (le_refl one) (le_refl one)
  have u_lt_p : Γ ⊢[PRAAx] lt (unit p one) p :=
    lt_congr (.eqRefl _) (size_one_one p) (unit_lt one h1)
  have inner : Γ ⊢[PRAAx] Foundations.RuntimePermutationWords.digit (pw p one) (unit p one) zero ≐
      unit p one :=
    digit_zero_of_lt (pw_one_le h1 one) (lt_congr (.eqRefl _) (pw_one p).eqSymm u_lt_p)
  have d : Γ ⊢[PRAAx] entry p one (unit p one) zero zero ≐ unit p one := by
    refine (entry_digit (unit p one) zero h1 (le_refl one)).eqTrans ?_
    refine (congrAp2 remF (congrAp2 quoF inner (pw_zero p)) (.eqRefl p)).eqTrans ?_
    exact (congrAp2 remF (Division.quo_eq_mul (.eqRefl one) (IPRA.one_mul (unit p one)).eqSymm)
      (.eqRefl p)).eqTrans ((digit_zero_eq p (unit p one)).eqSymm.eqTrans (digit_zero_of_lt h1 u_lt_p))
  exact d.eqSymm.eqTrans (e.eqTrans (eqb_of_eq (.eqRefl zero)))

def lineIncidenceData (p N t z : PTm n) := pairT (pairT p (pairT N t)) z

def lineIncidenceTest : PTm 2 :=
  let a := fstT (var 1)
  let p := fstT a
  let N := fstT (sndT a)
  let t := sndT (sndT a)
  eqb (mul p one N one (normLineForm p t (var 0)) (sndT (var 1))) (unit p one)

def lineIncidenceCount (p N t z : PTm n) :=
  ap2 (sumF lineIncidenceTest) (size p one t) (lineIncidenceData p N t z)

ipra_subst lineIncidenceData []
ipra_subst lineIncidenceCount [subst_size, subst_lineIncidenceData]

theorem lineIncidenceTest_at (p N t z X : PTm n) :
    Γ ⊢[PRAAx] inst2 lineIncidenceTest X (lineIncidenceData p N t z) ≐
      eqb (mul p one N one (normLineForm p t X) z) (unit p one) := by
  unfold lineIncidenceData
  ipra_eval [lineIncidenceTest, subst_eqb, subst_mul, subst_normLineForm, subst_unit]

theorem lineIncidenceCount_eq_blockFiberCount (hp : Γ ⊢[PRAAx] le two p)
    (hn : Γ ⊢[PRAAx] N ≐ one + t) (hz₀ : Γ ⊢[PRAAx] lt z₀ (size p one one)) :
    Γ ⊢[PRAAx] lineIncidenceCount p N t (vertical p one t one z₀ V) ≐
      blockFiberCount p one t one z₀ V (unit p one) := by
  unfold lineIncidenceCount blockFiberCount
  refine sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hx] with [hp, hn, hz₀] using
    [subst_size, subst_lineIncidenceData, subst_blockFiberData, subst_vertical, subst_unit]
  refine (lineIncidenceTest_at _ _ _ _ _).eqTrans ?_
  exact (Common.congrEqb (normLineForm_mul_vertical hp hn hz₀) (.eqRefl _)).eqTrans
    (blockFiberTest_at _ _ _ _ _ _ _ _).eqSymm

theorem lineIncidenceCount_on_line (hp : Γ ⊢[PRAAx] le two p)
    (hn : Γ ⊢[PRAAx] N ≐ one + t) (hz₀ : Γ ⊢[PRAAx] lt z₀ (size p one one)) :
    Γ ⊢[PRAAx] lineIncidenceCount p N t (vertical p one t one z₀ zero) ≐
      eqb z₀ (unit p one) * size p one t := by
  have h1 := le_trans Common.one_le_two hp
  refine (lineIncidenceCount_eq_blockFiberCount hp hn hz₀).eqTrans ?_
  unfold blockFiberCount
  refine (SumTactics.sum_const_of _ (size p one t) (eqb z₀ (unit p one))
    (blockFiberData p one t one z₀ zero (unit p one)) ?_).eqTrans (IPRA.mul_comm _ _)
  ipra_enter [hx] with [h1, hz₀] using [subst_size, subst_blockFiberData, subst_unit]
  ipra_scope x sh Δ
  refine (blockFiberTest_at _ _ _ _ _ _ _ _).eqTrans ?_
  exact Common.congrEqb
    ((add_eq (sh p) one one (.eqRefl (sh z₀)) (mul_zero one (sh t) one x h1)).eqTrans
      (add_zero h1 hz₀))
    (.eqRefl _)

theorem lineIncidenceCount_off_line (hp : Γ ⊢[PRAAx] prime p)
    (hn : Γ ⊢[PRAAx] N ≐ one + t) (ht : Γ ⊢[PRAAx] le one t)
    (hz₀ : Γ ⊢[PRAAx] lt z₀ (size p one one))
    (hv : Γ ⊢[PRAAx] lt V (size p t one)) (hne : Γ ⊢[PRAAx] neg (V ≐ zero)) :
    Γ ⊢[PRAAx] lineIncidenceCount p N t (vertical p one t one z₀ V) ≐
      size p one (monus t one) := by
  have h1 := le_trans Common.one_le_two hp.andE₁
  refine (lineIncidenceCount_eq_blockFiberCount hp.andE₁ hn hz₀).eqTrans ?_
  exact blockFiberCount_eq_size hp.andE₁ (eq_add_of_le ht)
    (unit_lt one h1) (nonzero_column_section hp hv hne)

theorem vertical_one_eq (p t z₀ V : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (hn : Γ ⊢[PRAAx] N ≐ one + t)
    (hz₀ : Γ ⊢[PRAAx] lt z₀ (size p one one)) (hv : Γ ⊢[PRAAx] lt V (size p t one)) :
    Γ ⊢[PRAAx] vertical p one t one z₀ V ≐ V * p + z₀ := by
  have hcol := vertical_column (p := p) (m := one) (t := t) (N := N) (d := one) (j := zero)
    z₀ V hp hn (le_refl one)
  have c_id (k A : PTm n) (hA : Γ ⊢[PRAAx] lt A (size p k one)) :
      Γ ⊢[PRAAx] column p k A zero ≐ A :=
    digit_zero_of_lt (pw_one_le hp k) (lt_congr (.eqRefl A) (pw_one (pw p k)) hA)
  have vlt := vertical_lt one z₀ V hp hn
  exact (c_id N _ vlt).eqSymm.eqTrans
    (hcol.eqTrans (congrAdd (congrMul (c_id t V hv) (pw_one p)) (c_id one z₀ hz₀)))

private def blockBody (g : PTm 2) : PTm 3 :=
  inst2 g (var 0 * fstT (var 2) + var 1) (sndT (var 2))

private theorem blockBody_at (g : PTm 2) (i j B y : PTm n) :
    Γ ⊢[PRAAx] inst3 (blockBody g) i j (pairT B y) ≐ inst2 g (i * B + j) y := by
  have h : inst3 (blockBody g) i j (pairT B y) =
      inst2 g (i * fstT (pairT B y) + j) (sndT (pairT B y)) := by
    simp only [blockBody, inst3, inst2, Syn.subst_subst]
    congr 1; funext k; fin_cases k <;> simp
  rw [h]
  exact congrInst2 g (congrAdd (congrMul (.eqRefl i) (fst_pair B y)) (.eqRefl j)) (snd_pair B y)

private theorem sum_mul_blocks (g : PTm 2) (M B y : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF g) (M * B) y ≐
      ap2 (sumF (oB (blockBody g))) M (pairT B (pairT B y)) := by
  ipra_induct M
  · exact (SumTactics.sum_zero_mul_left g B y).eqTrans
      (sum_zero (oB (blockBody g)) (pairT B (pairT B y))).eqSymm
  · ipra_step [ih]
    ipra_scope m sh Δ
    refine (SumTactics.sum_succ_mul_left g m (sh B) (sh y)).eqTrans ?_
    refine Prf.eqTrans ?_
      (sum_succ (oB (blockBody g)) m (pairT (sh B) (pairT (sh B) (sh y)))).eqSymm
    refine congrAdd ih ?_
    refine Prf.eqTrans ?_ (oB_at (blockBody g) m (sh B) (pairT (sh B) (sh y))).eqSymm
    refine sum_congr_bounded (offB g) (rowB (blockBody g))
      (pairT (m * sh B) (sh y)) (pairT m (pairT (sh B) (sh y))) (sh B) ?_
    ipra_enter [hr]
    ipra_scope r sh₂ Δ₂
    refine (inst2_offB_pair g r (sh₂ m * sh₂ (sh B)) (sh₂ (sh y))).eqTrans ?_
    exact (blockBody_at g (sh₂ m) r (sh₂ (sh B)) (sh₂ (sh y))).eqSymm.eqTrans
      (Fubini.row_pt (blockBody g) (sh₂ m) r (pairT (sh₂ (sh B)) (sh₂ (sh y)))).eqSymm

def lineIncidenceLhsBody (F : PTm 2) : PTm 3 :=
  let d := fstT (var 2)
  let p := fstT d
  let N := fstT (sndT d)
  let t := sndT (sndT d)
  let w := sndT (var 2)
  eqb (mul p one N one (normLineForm p t (var 0)) (var 1)) (unit p one) *
    inst2 F (var 1) w

def lineIncidenceNzBody (F : PTm 2) : PTm 2 :=
  monus one (eqb (var 0) zero) * inst2 F (var 0) (sndT (var 1))

private def lineIncidenceCountBody (F : PTm 2) : PTm 2 :=
  let d := fstT (var 1)
  lineIncidenceCount (fstT d) (fstT (sndT d)) (sndT (sndT d)) (var 0) *
    inst2 F (var 0) (sndT (var 1))

/-- The exact iPRA analogue of `LineCount.sum_sum_dotProduct_eq_one_eq_smul`:
for prime `p`, `N = 1 + t` (`t ≥ 1`), and any body `F : PTm 2` constant on
nonzero multiples of the first basis vector `e₀ = vertical p 1 t 1 (unit p 1) 0`. -/
theorem lineIncidence_weighted_sum (F : PTm 2) (w : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hn : Γ ⊢[PRAAx] N ≐ one + t) (ht : Γ ⊢[PRAAx] le one t)
    (hconst : Γ ⊢[PRAAx] Fm.all (lt (var 0) (size (Syn.shift p) one one) ⟶
      neg (var 0 ≐ zero) ⟶
      inst2 F (vertical (Syn.shift p) one (Syn.shift t) one (var 0) zero) (Syn.shift w) ≐
      inst2 F (vertical (Syn.shift p) one (Syn.shift t) one (unit (Syn.shift p) one) zero)
        (Syn.shift w))) :
    let e₀ := vertical p one t one (unit p one) zero
    let param := pairT (pairT p (pairT N t)) w
    Γ ⊢[PRAAx]
      ap2 (sumF (oB (lineIncidenceLhsBody F))) (size p one t) (pairT (size p N one) param) ≐
      size p one (monus t one) *
        (inst2 F e₀ w + ap2 (sumF (lineIncidenceNzBody F)) (size p N one) param) := by
  dsimp only
  have h1 := le_trans Common.one_le_two hp.andE₁
  have hpt : Γ ⊢[PRAAx] size p one t ≐ p * size p one (monus t one) := by
    have teq := eq_add_of_le ht
    exact (size_one_cols p t).eqTrans
      ((congrAp2 powF teq (.eqRefl p)).eqTrans
        ((pw_add p one (monus t one)).eqTrans
          (congrMul (pw_one p) (size_one_cols p (monus t one)).eqSymm)))
  have hszN : Γ ⊢[PRAAx] size p N one ≐ size p t one * p :=
    (pw_one (pw p N)).eqTrans
      ((vertical_radix p hn).eqTrans (congrMul (pw_one (pw p t)).eqSymm (pw_one p)))
  have hswap : Γ ⊢[PRAAx]
      ap2 (sumF (oB (lineIncidenceLhsBody F))) (size p one t)
        (pairT (size p N one) (pairT (pairT p (pairT N t)) w)) ≐
      ap2 (sumF (pB (lineIncidenceLhsBody F))) (size p N one)
        (pairT (size p one t) (pairT (pairT p (pairT N t)) w)) :=
    fubini (lineIncidenceLhsBody F) (size p one t) (size p N one) (pairT (pairT p (pairT N t)) w)
  -- Step 1: evaluate inner X-sum to `lineIncidenceCount p N t z * F(z, w)`.
  have hlhs_z : Γ ⊢[PRAAx]
      ap2 (sumF (pB (lineIncidenceLhsBody F))) (size p N one)
        (pairT (size p one t) (pairT (pairT p (pairT N t)) w)) ≐
      ap2 (sumF (lineIncidenceCountBody F)) (size p N one) (pairT (pairT p (pairT N t)) w) := by
    refine sum_congr_bounded _ (lineIncidenceCountBody F) _ _ _ ?_
    ipra_enter [hz] with [h1] using [subst_size, subst_pairT]
    ipra_scope z sh Δ
    refine (pB_at (lineIncidenceLhsBody F) z (size (sh p) one (sh t))
      (pairT (pairT (sh p) (pairT (sh N) (sh t))) (sh w))).eqTrans ?_
    have scale_eq : Δ ⊢[PRAAx]
        ap2 (sumF (colB (lineIncidenceLhsBody F))) (size (sh p) one (sh t))
          (pairT z (pairT (pairT (sh p) (pairT (sh N) (sh t))) (sh w))) ≐
        inst2 F z (sh w) * lineIncidenceCount (sh p) (sh N) (sh t) z := by
      unfold lineIncidenceCount
      refine sum_scale_bounded (colB (lineIncidenceLhsBody F)) lineIncidenceTest
        (size (sh p) one (sh t)) (inst2 F z (sh w))
        (lineIncidenceData (sh p) (sh N) (sh t) z)
        (pairT z (pairT (pairT (sh p) (pairT (sh N) (sh t))) (sh w))) ?_
      ipra_enter [hx] using [subst_lineIncidenceData, subst_pairT]
      ipra_scope x sh₂ Δ₂
      refine (Fubini.col_pt (lineIncidenceLhsBody F) x (sh₂ z)
        (pairT (pairT (sh₂ (sh p)) (pairT (sh₂ (sh N)) (sh₂ (sh t)))) (sh₂ (sh w)))).eqTrans ?_
      have hev : Δ₂ ⊢[PRAAx]
          inst3 (lineIncidenceLhsBody F) x (sh₂ z)
            (pairT (pairT (sh₂ (sh p)) (pairT (sh₂ (sh N)) (sh₂ (sh t)))) (sh₂ (sh w))) ≐
          eqb (mul (sh₂ (sh p)) one (sh₂ (sh N)) one
            (normLineForm (sh₂ (sh p)) (sh₂ (sh t)) x) (sh₂ z)) (unit (sh₂ (sh p)) one) *
            inst2 F (sh₂ z) (sh₂ (sh w)) := by
        ipra_eval [lineIncidenceLhsBody, subst_eqb, subst_mul, subst_normLineForm,
          subst_unit, subst_inst2]
        exact congrMul (.eqRefl _) (congrInst2 F (.eqRefl _) (snd_pair _ _))
      exact hev.eqTrans
        ((IPRA.mul_comm _ _).eqTrans
          (congrMul (.eqRefl _) (lineIncidenceTest_at _ _ _ _ _).eqSymm))
    have hev₂ : Δ ⊢[PRAAx]
        inst2 (lineIncidenceCountBody F) z (pairT (pairT (sh p) (pairT (sh N) (sh t))) (sh w)) ≐
        lineIncidenceCount (sh p) (sh N) (sh t) z * inst2 F z (sh w) := by
      ipra_eval [lineIncidenceCountBody, subst_lineIncidenceCount, subst_inst2]
      exact congrMul (.eqRefl _) (congrInst2 F (.eqRefl _) (snd_pair _ _))
    exact scale_eq.eqTrans ((IPRA.mul_comm _ _).eqTrans hev₂.eqSymm)
  -- Step 2: split both sums over `z < size p t one * p` into `V = 0` and `1 ≤ V < size p t one`.
  have hlhs_blk : Γ ⊢[PRAAx]
      ap2 (sumF (lineIncidenceCountBody F)) (size p N one) (pairT (pairT p (pairT N t)) w) ≐
      ap2 (sumF (oB (blockBody (lineIncidenceCountBody F)))) (size p t one)
        (pairT p (pairT p (pairT (pairT p (pairT N t)) w))) := by
    ipra_rw [hszN]
    exact sum_mul_blocks (lineIncidenceCountBody F) (size p t one) p (pairT (pairT p (pairT N t)) w)
  have hrhs_blk : Γ ⊢[PRAAx]
      ap2 (sumF (lineIncidenceNzBody F)) (size p N one) (pairT (pairT p (pairT N t)) w) ≐
      ap2 (sumF (oB (blockBody (lineIncidenceNzBody F)))) (size p t one)
        (pairT p (pairT p (pairT (pairT p (pairT N t)) w))) := by
    ipra_rw [hszN]
    exact sum_mul_blocks (lineIncidenceNzBody F) (size p t one) p (pairT (pairT p (pairT N t)) w)
  have hV_pos : Γ ⊢[PRAAx] le one (size p t one) := pw_one_le (pw_one_le h1 t) one
  have hsplit_eq (B : PTm 3) : Γ ⊢[PRAAx]
      ap2 (sumF (oB B)) (size p t one) (pairT p (pairT p (pairT (pairT p (pairT N t)) w))) ≐
        inst2 (oB B) zero (pairT p (pairT p (pairT (pairT p (pairT N t)) w))) +
        ap2 (sumF (shiftBody (oB B))) (monus (size p t one) one)
          (pairT p (pairT p (pairT (pairT p (pairT N t)) w))) :=
    SumTactics.sum_shift_of_eq (oB B) (eq_succ_monus_one hV_pos)
  -- Compare V = 0 slice: LHS = p^t * F(e₀, w), RHS = (p - 1) * F(e₀, w).
  have hp_eq : Γ ⊢[PRAAx] p ≐ one + monus p one := eq_add_of_le h1
  have hV0_L : Γ ⊢[PRAAx]
      inst2 (oB (blockBody (lineIncidenceCountBody F))) zero
        (pairT p (pairT p (pairT (pairT p (pairT N t)) w))) ≐
      size p one t * inst2 F (vertical p one t one (unit p one) zero) w := by
    refine (oB_at (blockBody (lineIncidenceCountBody F)) zero p
      (pairT p (pairT (pairT p (pairT N t)) w))).eqTrans ?_
    refine single_sum _ p (unit p one)
      (size p one t * inst2 F (vertical p one t one (unit p one) zero) w) _
      (lt_congr (.eqRefl _) (size_one_one p) (unit_lt one h1)) ?_
    ipra_enter [hz₀] with [hp, hn, h1] using [subst_unit, subst_size, subst_pairT]
    ipra_scope z₀ sh Δ
    have hz_sz : Δ ⊢[PRAAx] lt z₀ (size (sh p) one one) :=
      lt_congr (.eqRefl _) (size_one_one (sh p)).eqSymm hz₀
    have hveq : Δ ⊢[PRAAx] zero * sh p + z₀ ≐ vertical (sh p) one (sh t) one z₀ zero :=
      ((congrAdd (IPRA.zero_mul (sh p)) (.eqRefl _)).eqTrans (IPRA.zero_add z₀)).eqTrans
        ((vertical_one_eq (sh p) (sh t) z₀ zero h1 hn hz_sz (zero_lt _ _ h1)).eqTrans
          ((congrAdd (IPRA.zero_mul (sh p)) (.eqRefl _)).eqTrans (IPRA.zero_add z₀))).eqSymm
    have hcnt := lineIncidenceCount_on_line hp.andE₁ hn hz_sz
    have hst : Δ ⊢[PRAAx]
        inst2 (rowB (blockBody (lineIncidenceCountBody F))) z₀
          (pairT zero (pairT (sh p) (pairT (pairT (sh p) (pairT (sh N) (sh t))) (sh w)))) ≐
        eqb z₀ (unit (sh p) one) *
          (size (sh p) one (sh t) * inst2 F (vertical (sh p) one (sh t) one z₀ zero) (sh w)) := by
      refine (Fubini.row_pt (blockBody (lineIncidenceCountBody F)) zero z₀
        (pairT (sh p) (pairT (pairT (sh p) (pairT (sh N) (sh t))) (sh w)))).eqTrans ?_
      refine (blockBody_at (lineIncidenceCountBody F) zero z₀ (sh p)
        (pairT (pairT (sh p) (pairT (sh N) (sh t))) (sh w))).eqTrans ?_
      have hev : Δ ⊢[PRAAx]
          inst2 (lineIncidenceCountBody F) (zero * sh p + z₀)
            (pairT (pairT (sh p) (pairT (sh N) (sh t))) (sh w)) ≐
          lineIncidenceCount (sh p) (sh N) (sh t) (zero * sh p + z₀) *
            inst2 F (zero * sh p + z₀) (sh w) := by
        ipra_eval [lineIncidenceCountBody, subst_lineIncidenceCount, subst_inst2]
        exact congrMul (.eqRefl _) (congrInst2 F (.eqRefl _) (snd_pair _ _))
      refine hev.eqTrans ?_
      refine (congrMul ((congrAp2 (sumF lineIncidenceTest) (.eqRefl _)
          (congrPairT (.eqRefl _) hveq)).eqTrans hcnt)
        (congrInst2 F hveq (.eqRefl _))).eqTrans ?_
      dsimp only [sh, Syn.shift]
      ipra_ring
    refine hst.eqTrans ?_
    ipra_cases eq_or_ne z₀ (unit (sh p) one) as [eqU, neU] with [hz₀]
    · ipra_rw [eqU, eqb_of_eq (.eqRefl _)]
    · have neU' := Prf.impI (neU.wk.impE Prf.hyp0.eqSymm)
      ipra_rw [eqb_of_ne neU, eqb_of_ne neU']
      exact (IPRA.zero_mul _).eqTrans (IPRA.zero_mul _).eqSymm
  have hV0_R : Γ ⊢[PRAAx]
      inst2 (oB (blockBody (lineIncidenceNzBody F))) zero
        (pairT p (pairT p (pairT (pairT p (pairT N t)) w))) ≐
      monus p one * inst2 F (vertical p one t one (unit p one) zero) w := by
    refine (oB_at (blockBody (lineIncidenceNzBody F)) zero p
      (pairT p (pairT (pairT p (pairT N t)) w))).eqTrans ?_
    have h0_zero : Γ ⊢[PRAAx]
        inst2 (rowB (blockBody (lineIncidenceNzBody F))) zero
          (pairT zero (pairT p (pairT (pairT p (pairT N t)) w))) ≐ zero := by
      refine (Fubini.row_pt (blockBody (lineIncidenceNzBody F)) zero zero
        (pairT p (pairT (pairT p (pairT N t)) w))).eqTrans ?_
      refine (blockBody_at (lineIncidenceNzBody F) zero zero p
        (pairT (pairT p (pairT N t)) w)).eqTrans ?_
      have hev : Γ ⊢[PRAAx]
          inst2 (lineIncidenceNzBody F) (zero * p + zero) (pairT (pairT p (pairT N t)) w) ≐
          monus one (eqb (zero * p + zero) zero) * inst2 F (zero * p + zero) w := by
        ipra_eval [lineIncidenceNzBody, subst_inst2, subst_eqb]
        exact congrMul (.eqRefl _) (congrInst2 F (.eqRefl _) (snd_pair _ _))
      refine hev.eqTrans ?_
      ipra_rw [IPRA.zero_mul, IPRA.zero_add, eqb_of_eq (.eqRefl zero), monus_self]
      exact IPRA.zero_mul _
    refine (SumTactics.sum_shift_of_eq (rowB (blockBody (lineIncidenceNzBody F)))
      (eq_succ_monus_one h1)).eqTrans ?_
    refine (congrAdd h0_zero ?_).eqTrans (IPRA.zero_add _)
    refine SumTactics.sum_const_of (shiftBody (rowB (blockBody (lineIncidenceNzBody F))))
      (monus p one) (inst2 F (vertical p one t one (unit p one) zero) w)
      (pairT zero (pairT p (pairT (pairT p (pairT N t)) w))) ?_
    ipra_enter [hj] with [h1, hn, hconst] using [subst_size, subst_unit, subst_vertical,
      subst_inst2, subst_pairT]
    ipra_scope j sh Δ
    have hlt_p : Δ ⊢[PRAAx] lt (succ j) (sh p) :=
      lt_congr (.eqRefl _) (eq_succ_monus_one h1).eqSymm (Common.succ_le_succ hj)
    have hlt_sz : Δ ⊢[PRAAx] lt (succ j) (size (sh p) one one) :=
      lt_congr (.eqRefl _) (size_one_one (sh p)).eqSymm hlt_p
    have hval : Δ ⊢[PRAAx] zero * sh p + succ j ≐
        vertical (sh p) one (sh t) one (succ j) zero :=
      ((congrAdd (IPRA.zero_mul (sh p)) (.eqRefl _)).eqTrans (IPRA.zero_add _)).eqTrans
        ((vertical_one_eq (sh p) (sh t) (succ j) zero h1 hn hlt_sz (zero_lt _ _ h1)).eqTrans
          ((congrAdd (IPRA.zero_mul (sh p)) (.eqRefl _)).eqTrans (IPRA.zero_add _))).eqSymm
    have hne : Δ ⊢[PRAAx] neg (succ j ≐ zero) := .impI (succ_ne_zero Prf.hyp0)
    have hfc : Δ ⊢[PRAAx]
        inst2 F (vertical (sh p) one (sh t) one (succ j) zero) (sh w) ≐
        inst2 F (vertical (sh p) one (sh t) one (unit (sh p) one) zero) (sh w) := by
      have h := Prf.allE (succ j) hconst
      have hcomp (u : PTm n) :
          Syn.subst (Syn.inst (succ j))
            (Syn.subst (Syn.up (fun i => var i.succ)) (Syn.subst (fun i => var i.succ) u)) = sh u := by
        simp only [sh, Syn.shift, Syn.subst_subst]
        congr 1
      simp only [neg, Fm.subst_imp, Fm.subst_bot, Fm.subst_eq, subst_lt, subst_size, subst_unit,
        subst_vertical, subst_inst2, Syn.subst_var, PTm.subst_zero, PTm.subst_succ,
        Syn.inst, Fin.cases_zero, hcomp] at h
      exact (h.impE hlt_sz).impE hne
    rw [inst2_shiftBody]
    refine (Fubini.row_pt (blockBody (lineIncidenceNzBody F)) zero (succ j)
      (pairT (sh p) (pairT (pairT (sh p) (pairT (sh N) (sh t))) (sh w)))).eqTrans ?_
    refine (blockBody_at (lineIncidenceNzBody F) zero (succ j) (sh p)
      (pairT (pairT (sh p) (pairT (sh N) (sh t))) (sh w))).eqTrans ?_
    have hev : Δ ⊢[PRAAx]
        inst2 (lineIncidenceNzBody F) (zero * sh p + succ j)
          (pairT (pairT (sh p) (pairT (sh N) (sh t))) (sh w)) ≐
        monus one (eqb (zero * sh p + succ j) zero) * inst2 F (zero * sh p + succ j) (sh w) := by
      ipra_eval [lineIncidenceNzBody, subst_inst2, subst_eqb]
      exact congrMul (.eqRefl _) (congrInst2 F (.eqRefl _) (snd_pair _ _))
    refine hev.eqTrans ?_
    refine (congrMul (congrMonus (.eqRefl one)
      ((Common.congrEqb ((congrAdd (IPRA.zero_mul _) (.eqRefl _)).eqTrans (IPRA.zero_add _)) (.eqRefl zero)).eqTrans
        (eqb_of_ne hne))) (congrInst2 F hval (.eqRefl _))).eqTrans ?_
    ipra_rw [monus_zero, IPRA.one_mul _]
    exact hfc
  -- Compare V ≥ 1 slice: pointwise LHS = size p one (monus t one) * RHS.
  have hVpos : Γ ⊢[PRAAx]
      ap2 (sumF (shiftBody (oB (blockBody (lineIncidenceCountBody F))))) (monus (size p t one) one)
        (pairT p (pairT p (pairT (pairT p (pairT N t)) w))) ≐
      size p one (monus t one) *
        ap2 (sumF (shiftBody (oB (blockBody (lineIncidenceNzBody F))))) (monus (size p t one) one)
          (pairT p (pairT p (pairT (pairT p (pairT N t)) w))) := by
    refine sum_scale_bounded
      (shiftBody (oB (blockBody (lineIncidenceCountBody F))))
      (shiftBody (oB (blockBody (lineIncidenceNzBody F))))
      (monus (size p t one) one) (size p one (monus t one))
      (pairT p (pairT p (pairT (pairT p (pairT N t)) w)))
      (pairT p (pairT p (pairT (pairT p (pairT N t)) w))) ?_
    ipra_enter [hv] with [hp, hn, ht, h1] using [subst_size, subst_pairT]
    ipra_scope v sh Δ
    rw [inst2_shiftBody, inst2_shiftBody]
    have hv_lt : Δ ⊢[PRAAx] lt (succ v) (size (sh p) (sh t) one) :=
      lt_congr (.eqRefl _) (eq_succ_monus_one (pw_one_le (pw_one_le h1 (sh t)) one)).eqSymm
        (Common.succ_le_succ hv)
    have hv_ne : Δ ⊢[PRAAx] neg (succ v ≐ zero) := .impI (succ_ne_zero Prf.hyp0)
    refine (oB_at (blockBody (lineIncidenceCountBody F)) (succ v) (sh p)
      (pairT (sh p) (pairT (pairT (sh p) (pairT (sh N) (sh t))) (sh w)))).eqTrans ?_
    refine (sum_scale_bounded _ _ (sh p) (size (sh p) one (monus (sh t) one)) _ _ ?_).eqTrans
      (congrMul (.eqRefl _) (oB_at (blockBody (lineIncidenceNzBody F)) (succ v) (sh p)
        (pairT (sh p) (pairT (pairT (sh p) (pairT (sh N) (sh t))) (sh w)))).eqSymm)
    ipra_enter [hz₀] with [hp, hn, ht, h1, hv_lt, hv_ne] using [subst_size, subst_vertical,
      subst_pairT]
    ipra_scope z₀ sh₂ Δ₂
    have hz_sz : Δ₂ ⊢[PRAAx] lt z₀ (size (sh₂ (sh p)) one one) :=
      lt_congr (.eqRefl _) (size_one_one (sh₂ (sh p))).eqSymm hz₀
    have hveq : Δ₂ ⊢[PRAAx] succ (sh₂ v) * sh₂ (sh p) + z₀ ≐
        vertical (sh₂ (sh p)) one (sh₂ (sh t)) one z₀ (succ (sh₂ v)) :=
      (vertical_one_eq (sh₂ (sh p)) (sh₂ (sh t)) z₀ (succ (sh₂ v)) h1 hn hz_sz hv_lt).eqSymm
    have hcnt := lineIncidenceCount_off_line hp hn ht hz_sz hv_lt hv_ne
    have hsum_ne : Δ₂ ⊢[PRAAx] neg (succ (sh₂ v) * sh₂ (sh p) + z₀ ≐ zero) := by
      refine .impI ?_
      have pos_mul : Δ₂ ⊢[PRAAx] le one (succ (sh₂ v) * sh₂ (sh p)) :=
        Common.one_le_mul _ _ (Common.one_le_succ (sh₂ v)) h1
      have le1 : Δ₂ ⊢[PRAAx] le one (succ (sh₂ v) * sh₂ (sh p) + z₀) :=
        le_trans pos_mul (le_add_right _ _)
      exact one_ne_zero _ (le_antisymm (le_congr (.eqRefl _) Prf.hyp0 le1.wk) (zero_le _))
    refine (Fubini.row_pt (blockBody (lineIncidenceCountBody F)) (succ (sh₂ v)) z₀
      (pairT (sh₂ (sh p))
        (pairT (pairT (sh₂ (sh p)) (pairT (sh₂ (sh N)) (sh₂ (sh t)))) (sh₂ (sh w))))).eqTrans ?_
    refine (blockBody_at (lineIncidenceCountBody F) (succ (sh₂ v)) z₀ (sh₂ (sh p))
      (pairT (pairT (sh₂ (sh p)) (pairT (sh₂ (sh N)) (sh₂ (sh t)))) (sh₂ (sh w)))).eqTrans ?_
    have hevL : Δ₂ ⊢[PRAAx]
        inst2 (lineIncidenceCountBody F) (succ (sh₂ v) * sh₂ (sh p) + z₀)
          (pairT (pairT (sh₂ (sh p)) (pairT (sh₂ (sh N)) (sh₂ (sh t)))) (sh₂ (sh w))) ≐
        lineIncidenceCount (sh₂ (sh p)) (sh₂ (sh N)) (sh₂ (sh t)) (succ (sh₂ v) * sh₂ (sh p) + z₀) *
          inst2 F (succ (sh₂ v) * sh₂ (sh p) + z₀) (sh₂ (sh w)) := by
      ipra_eval [lineIncidenceCountBody, subst_lineIncidenceCount, subst_inst2]
      exact congrMul (.eqRefl _) (congrInst2 F (.eqRefl _) (snd_pair _ _))
    have hevR : Δ₂ ⊢[PRAAx]
        inst2 (lineIncidenceNzBody F) (succ (sh₂ v) * sh₂ (sh p) + z₀)
          (pairT (pairT (sh₂ (sh p)) (pairT (sh₂ (sh N)) (sh₂ (sh t)))) (sh₂ (sh w))) ≐
        monus one (eqb (succ (sh₂ v) * sh₂ (sh p) + z₀) zero) *
          inst2 F (succ (sh₂ v) * sh₂ (sh p) + z₀) (sh₂ (sh w)) := by
      ipra_eval [lineIncidenceNzBody, subst_inst2, subst_eqb]
      exact congrMul (.eqRefl _) (congrInst2 F (.eqRefl _) (snd_pair _ _))
    refine hevL.eqTrans ?_
    refine (congrMul ((congrAp2 (sumF lineIncidenceTest) (.eqRefl _)
        (congrPairT (.eqRefl _) hveq)).eqTrans hcnt)
      (congrInst2 F hveq (.eqRefl _))).eqTrans ?_
    refine congrMul (.eqRefl _) (Prf.eqTrans ?_
      (Fubini.row_pt (blockBody (lineIncidenceNzBody F)) (succ (sh₂ v)) z₀
        (pairT (sh₂ (sh p))
          (pairT (pairT (sh₂ (sh p)) (pairT (sh₂ (sh N)) (sh₂ (sh t)))) (sh₂ (sh w))))).eqSymm)
    refine Prf.eqTrans ?_ (blockBody_at (lineIncidenceNzBody F) (succ (sh₂ v)) z₀ (sh₂ (sh p))
      (pairT (pairT (sh₂ (sh p)) (pairT (sh₂ (sh N)) (sh₂ (sh t)))) (sh₂ (sh w)))).eqSymm
    refine Prf.eqTrans ?_ hevR.eqSymm
    refine Prf.eqTrans ?_
      (congrMul (congrMonus (.eqRefl one) (eqb_of_ne hsum_ne)) (.eqRefl _)).eqSymm
    ipra_rw [monus_zero, IPRA.one_mul _]
    exact congrInst2 F hveq.eqSymm (.eqRefl _)
  -- Combine V = 0 and V ≥ 1 slices.
  have hcombine_L := hswap.eqTrans (hlhs_z.eqTrans
    (hlhs_blk.eqTrans (hsplit_eq (blockBody (lineIncidenceCountBody F)))))
  have hcombine_R := hrhs_blk.eqTrans (hsplit_eq (blockBody (lineIncidenceNzBody F)))
  refine hcombine_L.eqTrans (Prf.eqTrans ?_ (congrMul (.eqRefl _) (congrAdd (.eqRefl _) hcombine_R)).eqSymm)
  have hpt' : Γ ⊢[PRAAx] size p one t ≐ (one + monus p one) * size p one (monus t one) :=
    hpt.eqTrans (congrMul hp_eq (.eqRefl _))
  ipra_rw [hV0_L, hV0_R, hVpos, hpt']
  ipra_ring

#print axioms blockFiberTest_at
#print axioms blockFiberCount_mul_size
#print axioms size_add_cols
#print axioms blockFiberCount_eq_size
#print axioms nonzero_column_section
#print axioms normLineForm_mul_vertical
#print axioms size_one_cols
#print axioms size_one_one
#print axioms unit_one_eq_one
#print axioms lineIncidenceTest_at
#print axioms lineIncidenceCount_eq_blockFiberCount
#print axioms lineIncidenceCount_on_line
#print axioms lineIncidenceCount_off_line
#print axioms vertical_one_eq
#print axioms lineIncidence_weighted_sum

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
