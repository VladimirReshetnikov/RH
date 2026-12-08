import IPRADerivations.Core.Fubini
import IPRADerivations.Analysis.Polynomials.Representation.GaussianRationalPolynomialBuffers
import IPRADerivations.Analysis.Euler.CompactExhaustion.Tails.GaussianEulerNamedUpperTail

/-!
# Sums of Gaussian rationals against sums of natural numbers

* `weighted_sum_bound`: if every summand of `Σ f(i)`, multiplied by a fixed `Q`, is at most
  `C·g(i)/E` in absolute value with natural numbers `g(i)`, then `|(Σ f(i))·Q| ≤ C·(Σ g(i))/E`.
* `tail_sum_le`: a sum of natural numbers from an index `m` on is at most the whole sum.
* `imageBody F h`: the body `t ↦ Σ_{m < N} [h(m) = t]·F(t, x)`, the values of `F` on the image of
  the map `h`, counted with multiplicity.
  `image_point`: `F(t, x) ≤ imageBody F h (t)` if `t = h(m)` with `m < N`.
  `image_sum_le`: `Σ_{t < M} imageBody F h (t) ≤ Σ_{m < N} F(h(m), x)` for every `M`. A sum over
  a sparse set is thereby bounded by a sum over a parameter of that set.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerTailSumTransfer

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalFiniteSum (sum subst_sum)
open GaussianRationalHorner (qadd qmul subst_qmul)
open GaussianRationalMetric (bounded subst_bounded)
open GaussianRationalPowerDifference (bounded_sum_same)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalPolynomialBuffers (distribute_right)
open GaussianRationalSyntheticDivision (qmul_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## The comparison -/

/-- Every summand below `N`, multiplied by `Q`, is at most `C·g/E`. -/
def weightedRows (f g : PTm 2) (N x y Q C E : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift N) ⟶
    bounded (qmul (inst2 f (var 0) (Syn.shift x)) (Syn.shift Q))
      (Syn.shift C*inst2 g (var 0) (Syn.shift y)) (Syn.shift E))

/-- **A weighted triangle inequality.** -/
theorem weighted_sum_bound (f g : PTm 2) (N x y Q C E : PTm n) (hE : Γ ⊢[PRAAx] le one E)
    (h : Γ ⊢[PRAAx] weightedRows f g N x y Q C E) :
    Γ ⊢[PRAAx] bounded (qmul (sum f N x) Q) (C*ap2 (sumF g) N y) E := by
  let P : Fm PTm (n+1) := bounded (qmul (sum f (var 0) (Syn.shift x)) (Syn.shift Q))
    (Syn.shift C*ap2 (sumF g) (var 0) (Syn.shift y)) (Syn.shift E)
  have atBound : Γ ⊢[PRAAx] P.subst (Syn.inst N) := by
    refine qfIndUpTo N (by
      simp [P, bounded, RationalArgmin.rationalLE, Fm.QF, le_QF]) ?_ ?_
    · simp only [P, subst_bounded, subst_qmul, subst_sum, PTm.subst_mul, subst_ap2, Syn.subst_var,
        Syn.inst_zero, Syn.subst_inst_shift]
      exact bound_congr
        ((qmul_congr (GaussianRationalFiniteSum.sum_zero f x) (.eqRefl Q)).eqTrans
          (GaussianRationalSyntheticDivision.qmul_zero_left Q)).eqSymm (.eqRefl _) (.eqRefl _)
        (GaussianEulerNamedUpperTail.zero_bound _ _ hE)
    · simp only [P, subst_bounded, subst_qmul, subst_sum, PTm.subst_mul, subst_ap2, Syn.subst_var,
        Syn.repl_zero, subst_repl_shift]
      refine .impI ?_
      have row := Prf.impE h.allOpen.wk.wk
        (Prf.hyp0 : (lt (var 0) (Syn.shift N)::P::Γ.map Fm.shift) ⊢[PRAAx] _)
      have add := bounded_sum_same _ _ _ _ _ (Order.shift_one_le hE).wk.wk Prf.hyp1 row
      exact bound_congr
        ((qmul_congr (GaussianRationalFiniteSum.sum_succ f (var 0) _) (.eqRefl _)).eqTrans
          (distribute_right _ _ _)).eqSymm
        ((congrMul (.eqRefl _) (sum_succ' g (var 0) _)).eqTrans (mul_add _ _ _)).eqSymm
        (.eqRefl _) add
  simpa only [P, subst_bounded, subst_qmul, subst_sum, PTm.subst_mul, subst_ap2, Syn.subst_var,
    Syn.inst_zero, Syn.subst_inst_shift] using atBound

/-- **The sum from an index on is at most the whole sum.** -/
theorem tail_sum_le (g : PTm 2) (m M y : PTm n) (h : Γ ⊢[PRAAx] le m M) :
    Γ ⊢[PRAAx] le (ap2 (sumF (offB g)) (monus M m) (pairT m y)) (ap2 (sumF g) M y) :=
  le_congr (.eqRefl _)
    ((congrAp2 (sumF g) (eq_add_of_le h) (.eqRefl y)).eqTrans (sum_split g m (monus M m) y)).eqSymm
    (le_add_left _ _)

/-! ## The values on an image -/

/-- The entry `[h(m) = t]·F(t, x)`; the variables are `t`, `m`, `x`. -/
def imageEntry (F : PTm 2) (h : PTm 1) : PTm 3 :=
  eqb (Syn.subst ![var 1] h) (var 0)*Syn.subst ![var 0, var 2] F

/-- The body `t ↦ Σ_{m < N} [h(m) = t]·F(t, x)` with the parameter `pairT N x`. -/
def imageBody (F : PTm 2) (h : PTm 1) : PTm 2 := oB (imageEntry F h)

/-- The body `m ↦ F(h(m), x)`. -/
def pullBody (F : PTm 2) (h : PTm 1) : PTm 2 := Syn.subst ![Syn.subst ![var 0] h, var 1] F

theorem image_entry_at (F : PTm 2) (h : PTm 1) (t m x : PTm n) :
    inst3 (imageEntry F h) t m x = eqb (Syn.subst ![m] h) t*inst2 F t x := by
  simp only [inst3, imageEntry, PTm.subst_mul, subst_eqb, Syn.subst_subst, inst2]
  congr 1
  · congr 1
    congr 1
    funext i
    fin_cases i
    simp
  · congr 1
    funext i
    fin_cases i <;> simp

theorem pull_body_at (F : PTm 2) (h : PTm 1) (m x : PTm n) :
    inst2 (pullBody F h) m x = inst2 F (Syn.subst ![m] h) x := by
  simp only [inst2, pullBody, Syn.subst_subst]
  congr 1
  funext i
  fin_cases i
  · simp only [Fin.zero_eta, Matrix.cons_val_zero, Syn.subst_subst]
    congr 1
    funext j
    fin_cases j
    simp
  · simp

/-- **A value on the image.** -/
theorem image_point (F : PTm 2) (h : PTm 1) (t m N x : PTm n) (hm : Γ ⊢[PRAAx] lt m N)
    (e : Γ ⊢[PRAAx] Syn.subst ![m] h ≐ t) :
    Γ ⊢[PRAAx] le (inst2 F t x) (inst2 (imageBody F h) t (pairT N x)) := by
  have term := sum_term_le (rowB (imageEntry F h)) (x := pairT t x) hm
  have value : Γ ⊢[PRAAx] inst2 (rowB (imageEntry F h)) m (pairT t x) ≐ inst2 F t x := by
    rw [inst2_rowB]
    refine (congrInst3 (imageEntry F h) (fst_pair t x) (.eqRefl m) (snd_pair t x)).eqTrans ?_
    rw [image_entry_at]
    exact (congrMul (eqb_of_eq e) (.eqRefl _)).eqTrans (one_mul _)
  exact le_congr value (oB_at (imageEntry F h) t N x).eqSymm term

/-- **The sum of the values on the image is at most the sum over the parameter.** -/
theorem image_sum_le (F : PTm 2) (h : PTm 1) (M N x : PTm n) :
    Γ ⊢[PRAAx] le (ap2 (sumF (imageBody F h)) M (pairT N x)) (ap2 (sumF (pullBody F h)) N x) := by
  refine le_congr (fubini (imageEntry F h) M N x).eqSymm (.eqRefl _)
    (sum_le_params _ _ _ _ _ (.allI (.impI ?_)))
  let j : PTm (n+1) := var 0
  let M' := Syn.shift M
  let x' := Syn.shift x
  let Δ := lt j (Syn.shift N)::Γ.map Fm.shift
  let c : PTm (n+1) := Syn.subst ![j] h
  have hs : Syn.shift (pairT M x) = pairT M' x' := by simp only [Syn.shift, subst_pairT, M', x']
  have column : Δ ⊢[PRAAx] ap2 (sumF (colB (imageEntry F h))) M' (pairT j x') ≐
      ap2 (sumF (dB F)) M' (pairT c x') := by
    refine sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
    have h₁ : Syn.shift (pairT j x') = pairT (Syn.shift j) (Syn.shift x') := by
      simp only [Syn.shift, subst_pairT]
    have h₂ : Syn.shift (pairT c x') = pairT (Syn.shift c) (Syn.shift x') := by
      simp only [Syn.shift, subst_pairT]
    have h₃ : Syn.shift c = Syn.subst ![Syn.shift j] h := by
      simp only [c, Syn.shift, Syn.subst_subst]
      congr 1
      funext i
      fin_cases i
      simp
    rw [h₁, h₂, inst2_colB, inst2_dB]
    refine (congrInst3 (imageEntry F h) (.eqRefl _) (fst_pair _ _) (snd_pair _ _)).eqTrans ?_
    rw [image_entry_at, h₃]
    refine congrMul ?_ (congrInst2 F (.eqRefl _) (snd_pair _ _).eqSymm)
    ipra_congr (eqb (var 0) (var 1) : PTm 2) with [(fst_pair _ _).eqSymm, .eqRefl _]
  rw [hs, pull_body_at]
  refine le_congr ((pB_at (imageEntry F h) j M' x').eqTrans column).eqSymm (.eqRefl _) ?_
  refine .orE (lt_or_le c M') ?_ ?_
  · exact le_congr (sum_delta F Prf.hyp0).eqSymm (.eqRefl _) (le_refl _)
  · exact le_congr (sum_delta_zero F Prf.hyp0).eqSymm (.eqRefl _) (zero_le _)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerTailSumTransfer
