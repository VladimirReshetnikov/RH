import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Convolution.ConvolutionDivisorWeights

/-!
# Dirichlet convolution preserves multiplicativity

Packet: `diophantine-number-theory/number_theory_ipra_2026-11-22`,
`chapters/elementary.tex`, `el:convolution`.
On positive coprime inputs the existing divisor factorization
reindexes the original convolution sum as a double sum. For a pair
of divisors the original weight is the product of the two weights.
Two applications of scaling for finite sums then split the double
sum into the two original convolutions.

The first closed endpoint uses only the product tests on the actual
divisor rectangle. The second proves the usual preservation of the
unit value and the coprime product law. Both are schemata in the
primitive recursive bodies, with object-level quantifiers over the
natural arguments and their common parameter.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.ConvolutionMultiplicative

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.ConvolutionDivisorWeights
open LeanProofs.IPRA.AnalyticNumberTheory.DirichletLeibniz (cvB conv)
open LeanProofs.IPRA.AnalyticNumberTheory.DivisorFactor
  (Xp lB riB rB lB_at riB_at rB_at divisor_factor pos_sh on_coprime_divisor_pairs shift_succ_mul)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_up_shift')
open LeanProofs.IPRA.AnalyticNumberTheory.PNTStageStep (pos_of_one_le)
open LeanProofs.IPRA.Probability.Independence (sum_scale shift_inst2)
open SumPhi renaming shift_mul' → shift_product

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem inner_point (f g : PTm 2) {m N y a b : PTm n}
    (hm : Γ ⊢[PRAAx] m ≐ succ (pred m)) (hN : Γ ⊢[PRAAx] N ≐ succ (pred N))
    (ha : Γ ⊢[PRAAx] dvd a m)
    (hf : Γ ⊢[PRAAx] productLaw f m N y) (hg : Γ ⊢[PRAAx] productLaw g m N y) :
    Γ ⊢[PRAAx] inst2 (riB (cvB f g)) b (pairT a (Xp m N (pairT (m * N) y))) ≐
      inst2 (cvB f g) a (pairT m y) * inst2 (cvB f g) b (pairT N y) :=
  (riB_at (cvB f g) b a m N _).eqTrans (.orE (eq_or_ne (rem N b) zero)
    ((congrMul (eqb_of_eq Prf.hyp0) (weight_product f g hm.wk hN.wk ha.wk Prf.hyp0 hf.wk hg.wk)).eqTrans (one_mul _))
    ((zero_mul_l (eqb_of_ne Prf.hyp0) _).eqTrans (mul_eq_zero_of_right (weight_false f g Prf.hyp0)).eqSymm))

private theorem inner_sum (f g : PTm 2) {m N y a : PTm n}
    (hm : Γ ⊢[PRAAx] m ≐ succ (pred m)) (hN : Γ ⊢[PRAAx] N ≐ succ (pred N))
    (ha : Γ ⊢[PRAAx] dvd a m)
    (hf : Γ ⊢[PRAAx] productLaw f m N y) (hg : Γ ⊢[PRAAx] productLaw g m N y) :
    Γ ⊢[PRAAx] ap2 (sumF (riB (cvB f g))) (succ N) (pairT a (Xp m N (pairT (m * N) y))) ≐
      inst2 (cvB f g) a (pairT m y) * conv f g N y := by
  refine sum_scale (riB (cvB f g)) (cvB f g) (succ N) (inst2 (cvB f g) a (pairT m y))
    (pairT N y) (pairT a (Xp m N (pairT (m * N) y))) (.allI (.impI ?_))
  simp only [shift_pairT, shift_product, shift_inst2]
  exact inner_point f g (pos_sh hm).wk (pos_sh hN).wk (dvd_shift ha).wk
    (product_law_shift hf).wk (product_law_shift hg).wk

private theorem outer_point (f g : PTm 2) {m N y a : PTm n}
    (hm : Γ ⊢[PRAAx] m ≐ succ (pred m)) (hN : Γ ⊢[PRAAx] N ≐ succ (pred N))
    (hf : Γ ⊢[PRAAx] productLaw f m N y) (hg : Γ ⊢[PRAAx] productLaw g m N y) :
    Γ ⊢[PRAAx] inst2 (rB (cvB f g)) a (Xp m N (pairT (m * N) y)) ≐
      conv f g N y * inst2 (cvB f g) a (pairT m y) :=
  (rB_at (cvB f g) a m N _).eqTrans (.orE (eq_or_ne (rem m a) zero)
    ((congrMul (eqb_of_eq Prf.hyp0) (inner_sum f g hm.wk hN.wk Prf.hyp0 hf.wk hg.wk)).eqTrans
      ((one_mul _).eqTrans (mul_comm _ _)))
    ((zero_mul_l (eqb_of_ne Prf.hyp0) _).eqTrans (mul_eq_zero_of_right (weight_false f g Prf.hyp0)).eqSymm))

/-- The actual convolution product law under the bounded divisor tests. -/
theorem conv_product (f g : PTm 2) {m N y : PTm n}
    (hm : Γ ⊢[PRAAx] m ≐ succ (pred m)) (hN : Γ ⊢[PRAAx] N ≐ succ (pred N))
    (hc : Γ ⊢[PRAAx] gcd m N ≐ one)
    (hf : Γ ⊢[PRAAx] productLaw f m N y) (hg : Γ ⊢[PRAAx] productLaw g m N y) :
    Γ ⊢[PRAAx] conv f g (m * N) y ≐ conv f g m y * conv f g N y :=
  (sum_congr_bounded (cvB f g) (lB (cvB f g)) _ _ _ (.allI (.impI (by
    simp only [shift_pairT, shift_product]
    exact ((lB_at (cvB f g) (var 0) _ _ _).eqTrans (weight_absorb f g (var 0) _ _)).eqSymm)))).eqTrans
    ((divisor_factor (cvB f g) hm hN hc (pairT (m * N) y)).eqTrans
      ((sum_scale (rB (cvB f g)) (cvB f g) (succ m) (conv f g N y) (pairT m y)
        (Xp m N (pairT (m * N) y)) (.allI (.impI (by
          simpa [Syn.shift] using
            outer_point f g (pos_sh hm).wk (pos_sh hN).wk (product_law_shift hf).wk (product_law_shift hg).wk)))).eqTrans
        (mul_comm _ _)))

/-- Coprime positive factors and the product tests on their finite divisor rectangle. -/
def rectangleFormula (f g : PTm 2) : Fm PTm 3 :=
  le one (var 0) ⟶ le one (var 1) ⟶ gcd (var 0) (var 1) ≐ one ⟶
    productLaw f (var 0) (var 1) (var 2) ⟶ productLaw g (var 0) (var 1) (var 2) ⟶
      conv f g (var 0 * var 1) (var 2) ≐ conv f g (var 0) (var 2) * conv f g (var 1) (var 2)

theorem conv_on_divisor_rectangle_closed (f g : PTm 2) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 3 (rectangleFormula f g) :=
  closeUniv 3 (.impI (.impI (.impI (.impI (.impI
    (conv_product f g (pos_of_one_le hyp2.wk.wk) (pos_of_one_le hyp2.wk) hyp2 Prf.hyp1 Prf.hyp0))))))

theorem conv_at_one (f g : PTm 2) (y : PTm n) :
    Γ ⊢[PRAAx] conv f g one y ≐ inst2 f one y * inst2 g one y :=
  (sum_succ' _ _ _).eqTrans ((congrAdd
    ((sum_singleton (Γ := Γ) (cvB f g) (pairT one y)).eqTrans (DirichletLeibniz.cv_at_zero f g (.eqRefl zero)))
    ((weight_true f g (y := y) (pos_of_eq_succ (c := zero) (.eqRefl _)) (dvd_self zero)).eqTrans
      (congrMul (.eqRefl _) (congrInst2 g (RSA.quo_one one) (.eqRefl _))))).eqTrans (zero_add _))

/-- The unit law and the coprime product law for a body at its parameter. -/
def multiplicative (f : PTm 2) (y : PTm n) : Fm PTm n :=
  (inst2 f one y ≐ one) ⋏ Fm.all (Fm.all (le one (var 1) ⟶ le one (var 0) ⟶ gcd (var 1) (var 0) ≐ one ⟶
    inst2 f (var 1 * var 0) (Syn.shift (Syn.shift y)) ≐
      inst2 f (var 1) (Syn.shift (Syn.shift y)) * inst2 f (var 0) (Syn.shift (Syn.shift y))))

private theorem subst_multiplicative {k : ℕ} (σ : Fin n → PTm k) (f : PTm 2) (y : PTm n) :
    (multiplicative f y).subst σ = multiplicative f (Syn.subst σ y) := by
  ipra_ind_simp [multiplicative, Fm.subst_all, subst_inst2, subst_le, subst_ex2, subst_up_shift', Syn.up_one,
    Syn.up_zero, Syn.shift_var]; rfl

private theorem multiplicative_shift {f : PTm 2} {y : PTm n} (h : Γ ⊢[PRAAx] multiplicative f y) :
    Γ.map Fm.shift ⊢[PRAAx] multiplicative f (Syn.shift y) := by
  simpa only [Fm.shift, Syn.shift, subst_multiplicative] using h.shift

private theorem multiplicative_at {f : PTm 2} {m N y : PTm n}
    (hf : Γ ⊢[PRAAx] multiplicative f y)
    (hm : Γ ⊢[PRAAx] le one m) (hN : Γ ⊢[PRAAx] le one N) (hc : Γ ⊢[PRAAx] gcd m N ≐ one) :
    Γ ⊢[PRAAx] inst2 f (m * N) y ≐ inst2 f m y * inst2 f N y := by
  have h := Prf.allE m (Prf.andE₂ hf)
  simp only [Fm.subst_all, Fm.subst_imp, Fm.subst_eq, subst_le, subst_ex2, subst_up_shift',
    subst_inst2, PTm.subst_mul, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero,
    Syn.subst_inst_shift, Syn.subst_var, Syn.up_one, Syn.up_zero, Syn.inst_zero] at h
  have h' := Prf.allE N h
  simp only [Fm.subst_imp, Fm.subst_eq, subst_le, subst_ex2, subst_inst2, PTm.subst_mul,
    ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero,
    Syn.subst_inst_shift, Syn.subst_var, Syn.inst_zero] at h'
  exact .impE (.impE (.impE h' hm) hN) hc

private theorem product_law_of_multiplicative {f : PTm 2} {m N y : PTm n}
    (hf : Γ ⊢[PRAAx] multiplicative f y)
    (hm : Γ ⊢[PRAAx] m ≐ succ (pred m)) (hN : Γ ⊢[PRAAx] N ≐ succ (pred N))
    (hc : Γ ⊢[PRAAx] gcd m N ≐ one) :
    Γ ⊢[PRAAx] productLaw f m N y :=
  on_coprime_divisor_pairs hm hN hc fun ha hb hab =>
    multiplicative_at (multiplicative_shift (multiplicative_shift hf)).wk.wk ha hb hab

theorem conv_multiplicative (f g : PTm 2) {y : PTm n}
    (hf : Γ ⊢[PRAAx] multiplicative f y) (hg : Γ ⊢[PRAAx] multiplicative g y) :
    Γ ⊢[PRAAx] multiplicative (cvF f g) y := by
  unfold multiplicative
  refine .andI (by rw [inst2_cvF]; exact (conv_at_one f g y).eqTrans ((congrMul hf.andE₁ hg.andE₁).eqTrans (one_mul _)))
    (.allI (.allI (.impI (.impI (.impI ?_)))))
  simp only [inst2_cvF]
  have hm := pos_of_one_le (Γ := (gcd (var 1) (var 0) ≐ one) :: le one (var 0) :: le one (var 1) ::
    (Γ.map Fm.shift).map Fm.shift) hyp2
  have hN := pos_of_one_le (Γ := (gcd (var 1) (var 0) ≐ one) :: le one (var 0) :: le one (var 1) ::
    (Γ.map Fm.shift).map Fm.shift) Prf.hyp1
  exact conv_product f g hm hN Prf.hyp0
    (product_law_of_multiplicative (multiplicative_shift (multiplicative_shift hf)).wk.wk.wk hm hN Prf.hyp0)
    (product_law_of_multiplicative (multiplicative_shift (multiplicative_shift hg)).wk.wk.wk hm hN Prf.hyp0)

def preservationFormula (f g : PTm 2) : Fm PTm 1 :=
  multiplicative f (var 0) ⟶ multiplicative g (var 0) ⟶ multiplicative (cvF f g) (var 0)

/-- The original Dirichlet convolution of multiplicative bodies is multiplicative. -/
theorem conv_preserves_multiplicative_closed (f g : PTm 2) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 1 (preservationFormula f g) :=
  closeUniv 1 (.impI (.impI (conv_multiplicative f g Prf.hyp1 Prf.hyp0)))

end LeanProofs.IPRA.AnalyticNumberTheory.ConvolutionMultiplicative
