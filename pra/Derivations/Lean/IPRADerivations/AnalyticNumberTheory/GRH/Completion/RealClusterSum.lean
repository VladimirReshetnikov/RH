import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RealClusterSign
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalUpperAddition
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.GaussianRationalFiniteSum

/-!
# A lower bound for the real part of a finite Gaussian sum with one dominant term

`t` is a summand program, `Σ_{i<N} t(i, x)` the actual finite Gaussian sum
(`GaussianRationalFiniteSum.sum t N x`), `k < N` a distinguished index, `w` a program of natural
weights. The statement is about real parts only (`fstT` of a Gaussian code is its real coordinate;
`RationalValueBounds.upper a b A B` is `a ≤ b + A/B`).

* `realRows t w N x z k E D`: for every `i < N`, `i ≠ k`: `0 ≤ re t(i, x) + w(i, z)·E/D`.
  A term with nonnegative real part satisfies this with any weight; a term of norm at most `E/D`
  satisfies it with weight one.
* `prefix_floor`: for `j ≤ k`: `0 ≤ re Σ_{i<j} t(i, x) + (Σ_{i<j} w(i, z))·E/D`.
* `sum_real_lower`: if moreover `g ≤ re t(k, x)`, then
  `g ≤ re Σ_{i<N} t(i, x) + (Σ_{i<N} w(i, z))·E/D`.

So the dominant term is not cancelled by the other terms: each of them lowers the real part of the
sum by at most its weight times `E/D`. The proofs are two quantifier-free inductions on the length
of the prefix.

Hypotheses: `1 ≤ D`, `k < N`, `realRows`, and the lower bound `g ≤ re t(k, x)` of the dominant
term. None of them is proved here.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RealClusterSum

open_ipra
open LeanProofs.IPRA.Analysis
open RationalArgmin (rationalLE rationalLE_congr)
open RationalValueBounds (upper subst_upper upper_congr upper_of_order upper_order_left)
open RationalUpperAddition (add_upper_same)
open GaussianRationalHorner (qzero subst_qzero)
open GaussianRationalFiniteSum (subst_sum)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- For every `i < N`, `i ≠ k`: `0 ≤ re t(i, x) + w(i, z)·E/D`. -/
def realRows (t w : PTm 2) (N x z k E D : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift N) ⟶ neg (var 0 ≐ Syn.shift k) ⟶
    upper (fstT (qzero : PTm (n + 1))) (fstT (inst2 t (var 0) (Syn.shift x)))
      (inst2 w (var 0) (Syn.shift z) * Syn.shift E) (Syn.shift D))

ipra_subst realRows [Syn.subst_shift, Syn.shift_subst]

/-- One row. -/
theorem real_row (t w : PTm 2) (N x z k E D i : PTm n)
    (rows : Γ ⊢[PRAAx] realRows t w N x z k E D) (hi : Γ ⊢[PRAAx] lt i N)
    (hne : Γ ⊢[PRAAx] neg (i ≐ k)) :
    Γ ⊢[PRAAx] upper (fstT (qzero : PTm n)) (fstT (inst2 t i x)) (inst2 w i z * E) D := by
  have e : Γ ⊢[PRAAx] lt i N ⟶ neg (i ≐ k) ⟶
      upper (fstT (qzero : PTm n)) (fstT (inst2 t i x)) (inst2 w i z * E) D := by
    simpa [realRows] using rows.allE i
  exact (e.impE hi).impE hne

/-- `0 ≤ 0 + 0` for the real part of the zero code. -/
theorem zero_le_double :
    Γ ⊢[PRAAx] rationalLE (fstT (qzero : PTm n))
      (RationalArithmetic.add (fstT (qzero : PTm n)) (fstT (qzero : PTm n))) := by
  refine RationalArithmetic.order_of_representations _ _ _ _ _ _
    (RationalGaussianRealPart.real_zero_represents one)
    (RationalRepresentations.represents_add _ _ _ _ _ _
      (RationalGaussianRealPart.real_zero_represents one)
      (RationalGaussianRealPart.real_zero_represents one))
    (le_refl one) (GaussianRationalHorner.positive_product _ _ (le_refl one) (le_refl one)) ?_
  refine zle_of_toZ zero ?_
  simp only [ZT.toZ_add, ZT.toZ_mul, ZT.toZ_ofNat]
  ipra_simps
  ring

/-- `g ≤ g + 0`. -/
theorem le_add_zero (g : PTm n) :
    Γ ⊢[PRAAx] rationalLE g (RationalArithmetic.add g (fstT (qzero : PTm n))) := by
  refine RationalArithmetic.order_of_representations _ _ _ _ _ _
    (RationalRepresentations.represents_self g)
    (RationalRepresentations.represents_add _ _ _ _ _ _ (RationalRepresentations.represents_self g)
      (RationalGaussianRealPart.real_zero_represents one))
    (RationalArgmin.denominator_positive g)
    (GaussianRationalHorner.positive_product _ _ (RationalArgmin.denominator_positive g)
      (le_refl one)) ?_
  refine zle_of_toZ zero ?_
  simp only [ZT.toZ_add, ZT.toZ_mul, ZT.toZ_ofNat]
  ipra_simps
  ring

/-- `g ≤ 0 + g`. -/
theorem le_zero_add (g : PTm n) :
    Γ ⊢[PRAAx] rationalLE g (RationalArithmetic.add (fstT (qzero : PTm n)) g) :=
  rationalLE_congr (.eqRefl g) (RationalAlgebra.add_commutative g _) (le_add_zero g)

/-- One step of the prefix sums: lower bounds of the prefix and of the next term add. -/
theorem step_upper (t w : PTm 2) (x z E D j a b : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (prev : Γ ⊢[PRAAx] upper a (fstT (GaussianRationalFiniteSum.sum t j x))
      (ap2 (LeanProofs.IPRA.sumF w) j z * E) D)
    (row : Γ ⊢[PRAAx] upper b (fstT (inst2 t j x)) (inst2 w j z * E) D) :
    Γ ⊢[PRAAx] upper (RationalArithmetic.add a b)
      (fstT (GaussianRationalFiniteSum.sum t (succ j) x))
      (ap2 (LeanProofs.IPRA.sumF w) (succ j) z * E) D :=
  upper_congr (.eqRefl _)
    ((congrFst (GaussianRationalFiniteSum.sum_succ t j x)).eqTrans
      (RationalGaussianRealPart.real_add _ _)).eqSymm
    ((add_mul (ap2 (LeanProofs.IPRA.sumF w) j z) (inst2 w j z) E).eqSymm.eqTrans
      (congrMul (LeanProofs.IPRA.sum_succ' w j z).eqSymm (.eqRefl E)))
    (.eqRefl D) (add_upper_same hD prev row)

/-- The step of the prefix before the dominant index. -/
theorem floor_step (t w : PTm 2) (N x z k E D j : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (hjk : Γ ⊢[PRAAx] lt j k) (hk : Γ ⊢[PRAAx] lt k N)
    (rows : Γ ⊢[PRAAx] realRows t w N x z k E D)
    (prev : Γ ⊢[PRAAx] upper (fstT (qzero : PTm n)) (fstT (GaussianRationalFiniteSum.sum t j x))
      (ap2 (LeanProofs.IPRA.sumF w) j z * E) D) :
    Γ ⊢[PRAAx] upper (fstT (qzero : PTm n)) (fstT (GaussianRationalFiniteSum.sum t (succ j) x))
      (ap2 (LeanProofs.IPRA.sumF w) (succ j) z * E) D := by
  have hne : Γ ⊢[PRAAx] neg (j ≐ k) :=
    .impI (lt_irrefl k _ (lt_congr Prf.hyp0 (.eqRefl k) hjk.wk))
  have row := real_row t w N x z k E D j rows (lt_of_lt_of_le hjk (le_of_lt hk)) hne
  exact upper_order_left _ _ _ _ _ zero_le_double (step_upper t w x z E D j _ _ hD prev row)

private def floorLaw (t w : PTm 2) (x z k E D j : PTm n) : Fm PTm n :=
  le j k ⟶ upper (fstT (qzero : PTm n)) (fstT (GaussianRationalFiniteSum.sum t j x))
    (ap2 (LeanProofs.IPRA.sumF w) j z * E) D

ipra_subst floorLaw

/-- **The prefix before the dominant index**: for `j ≤ k`,
`0 ≤ re Σ_{i<j} t(i, x) + (Σ_{i<j} w(i, z))·E/D`. -/
theorem prefix_floor (t w : PTm 2) (N x z k E D j : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (hk : Γ ⊢[PRAAx] lt k N) (rows : Γ ⊢[PRAAx] realRows t w N x z k E D)
    (hj : Γ ⊢[PRAAx] le j k) :
    Γ ⊢[PRAAx] upper (fstT (qzero : PTm n)) (fstT (GaussianRationalFiniteSum.sum t j x))
      (ap2 (LeanProofs.IPRA.sumF w) j z * E) D := by
  have hDs := Order.shift_one_le hD
  have hks := Order.shift_lt hk
  have rs : Γ.map Fm.shift ⊢[PRAAx] realRows t w (Syn.shift N) (Syn.shift x) (Syn.shift z)
      (Syn.shift k) (Syn.shift E) (Syn.shift D) := by
    simpa only [Fm.shift, subst_realRows, Syn.shift] using rows.shift
  have all : Γ ⊢[PRAAx] .all (floorLaw t w (Syn.shift x) (Syn.shift z) (Syn.shift k) (Syn.shift E)
      (Syn.shift D) (var 0)) := by
    ipra_qfind (⟨le_QF _ _, le_QF _ _⟩) [subst_floorLaw]
    · refine .impI ?_
      exact upper_congr (.eqRefl _) (congrFst (GaussianRationalFiniteSum.sum_zero t x)).eqSymm
        ((congrMul (LeanProofs.IPRA.sum_zero w z) (.eqRefl E)).eqTrans (zero_mul E)).eqSymm
        (.eqRefl D) (upper_of_order _ _ zero D (le_refl _))
    · refine .impI ?_
      exact floor_step t w (Syn.shift N) (Syn.shift x) (Syn.shift z) (Syn.shift k) (Syn.shift E)
        (Syn.shift D) (var 0) hDs.wk.wk Prf.hyp0 hks.wk.wk rs.wk.wk
        (Prf.impE Prf.hyp1 (le_trans (le_succ_self _) Prf.hyp0))
  have last : Γ ⊢[PRAAx] floorLaw t w x z k E D j := by
    simpa only [subst_floorLaw, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using all.allE j
  exact .impE last hj

/-- The step after the dominant index. -/
theorem top_step_far (t w : PTm 2) (N x z k g E D j : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (rows : Γ ⊢[PRAAx] realRows t w N x z k E D) (hjN : Γ ⊢[PRAAx] lt j N)
    (hkj : Γ ⊢[PRAAx] lt k j)
    (prev : Γ ⊢[PRAAx] upper g (fstT (GaussianRationalFiniteSum.sum t j x))
      (ap2 (LeanProofs.IPRA.sumF w) j z * E) D) :
    Γ ⊢[PRAAx] upper g (fstT (GaussianRationalFiniteSum.sum t (succ j) x))
      (ap2 (LeanProofs.IPRA.sumF w) (succ j) z * E) D := by
  have hne : Γ ⊢[PRAAx] neg (j ≐ k) :=
    .impI (lt_irrefl k _ (lt_congr (.eqRefl k) Prf.hyp0 hkj.wk))
  have row := real_row t w N x z k E D j rows hjN hne
  exact upper_order_left _ _ _ _ _ (le_add_zero g) (step_upper t w x z E D j _ _ hD prev row)

/-- The step at the dominant index. -/
theorem top_step_at (t w : PTm 2) (N x z k g E D j : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (hk : Γ ⊢[PRAAx] lt k N) (rows : Γ ⊢[PRAAx] realRows t w N x z k E D)
    (ejk : Γ ⊢[PRAAx] j ≐ k)
    (dominant : Γ ⊢[PRAAx] rationalLE g (fstT (inst2 t k x))) :
    Γ ⊢[PRAAx] upper g (fstT (GaussianRationalFiniteSum.sum t (succ j) x))
      (ap2 (LeanProofs.IPRA.sumF w) (succ j) z * E) D := by
  have floor := prefix_floor t w N x z k E D j hD hk rows (le_congr (.eqRefl j) ejk (le_refl j))
  have dom := rationalLE_congr (.eqRefl g) (congrFst (congrInst2 t ejk.eqSymm (.eqRefl x))) dominant
  have row := upper_of_order g (fstT (inst2 t j x)) (inst2 w j z * E) D dom
  exact upper_order_left _ _ _ _ _ (le_zero_add g) (step_upper t w x z E D j _ _ hD floor row)

private def topLaw (t w : PTm 2) (N x z k g E D j : PTm n) : Fm PTm n :=
  le j N ⟶ lt k j ⟶ upper g (fstT (GaussianRationalFiniteSum.sum t j x))
    (ap2 (LeanProofs.IPRA.sumF w) j z * E) D

ipra_subst topLaw

/-- **The real part of a sum with one dominant term.** If `0 ≤ re t(i, x) + w(i, z)·E/D` for every
`i < N`, `i ≠ k`, and `g ≤ re t(k, x)`, then `g ≤ re Σ_{i<N} t(i, x) + (Σ_{i<N} w(i, z))·E/D`. -/
theorem sum_real_lower (t w : PTm 2) (N x z k g E D : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (hk : Γ ⊢[PRAAx] lt k N) (rows : Γ ⊢[PRAAx] realRows t w N x z k E D)
    (dominant : Γ ⊢[PRAAx] rationalLE g (fstT (inst2 t k x))) :
    Γ ⊢[PRAAx] upper g (fstT (GaussianRationalFiniteSum.sum t N x))
      (ap2 (LeanProofs.IPRA.sumF w) N z * E) D := by
  have hDs := Order.shift_one_le hD
  have hks := Order.shift_lt hk
  have rs : Γ.map Fm.shift ⊢[PRAAx] realRows t w (Syn.shift N) (Syn.shift x) (Syn.shift z)
      (Syn.shift k) (Syn.shift E) (Syn.shift D) := by
    simpa only [Fm.shift, subst_realRows, Syn.shift] using rows.shift
  have ds : Γ.map Fm.shift ⊢[PRAAx]
      rationalLE (Syn.shift g) (fstT (inst2 t (Syn.shift k) (Syn.shift x))) := by
    simpa only [Fm.shift, Syn.shift, RationalArgmin.subst_rationalLE, subst_fstT, subst_inst2]
      using dominant.shift
  have all : Γ ⊢[PRAAx] .all (topLaw t w (Syn.shift N) (Syn.shift x) (Syn.shift z) (Syn.shift k)
      (Syn.shift g) (Syn.shift E) (Syn.shift D) (var 0)) := by
    ipra_qfind (⟨le_QF _ _, ⟨le_QF _ _, le_QF _ _⟩⟩) [subst_topLaw]
    · exact .impI (.impI (lt_irrefl k _ (lt_of_lt_of_le Prf.hyp0 (zero_le k))))
    · refine .impI (.impI ?_)
      refine .orE (lt_or_le (Syn.shift k) (var 0)) ?_ ?_
      · exact top_step_far t w (Syn.shift N) (Syn.shift x) (Syn.shift z) (Syn.shift k) (Syn.shift g)
          (Syn.shift E) (Syn.shift D) (var 0) hDs.wk.wk.wk.wk rs.wk.wk.wk.wk Prf.hyp2 Prf.hyp0
          ((Prf.impE Prf.hyp3 (le_trans (le_succ_self _) Prf.hyp2)).impE Prf.hyp0)
      · exact top_step_at t w (Syn.shift N) (Syn.shift x) (Syn.shift z) (Syn.shift k) (Syn.shift g)
          (Syn.shift E) (Syn.shift D) (var 0) hDs.wk.wk.wk.wk hks.wk.wk.wk.wk rs.wk.wk.wk.wk
          (le_antisymm Prf.hyp0 (Order.le_of_lt_succ Prf.hyp1)) ds.wk.wk.wk.wk
  have last : Γ ⊢[PRAAx] topLaw t w N x z k g E D N := by
    simpa only [subst_topLaw, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using all.allE N
  exact (last.impE (le_refl N)).impE hk

#print axioms prefix_floor
#print axioms sum_real_lower

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RealClusterSum
