import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalKroneckerProduct
import IPRADerivations.Foundations.BoundedInductTactic
import IPRADerivations.Core.SumLemmas
import IPRADerivations.Core.MultiSums

/-!
# Finite Lift-Chain Exchange Induction and Determinant / Valuation Factorization

General rational linear algebra module (outside `GRH/`), formalizing the cleared
triangular lift-chain exchange machinery in primitive recursive arithmetic:

0. **Bounded `matEq` syntax, rational & matrix finite products, valuation sums, and metric helpers**:
   - `matEqSyntax` (`formula (matEqSyntax A B M N) = matEq A B M N`) and `binduct_matEq`,
     `binduct_upto_matEq`, `binduct_upto_all_matEq` for bounded induction over `matEq`.
   - Rectangular basis factorization (`rh_global.tex` §4.3): `metricGram_right_factor`,
     `determinant_metricGram_right_factor`, `val_determinant_metricGram_right_factor`.
   - Automatic metric-adjoint intertwining `rectMetricAdjoint_intertwine` and
     `squareAdjoint_of_operator_adj`.
   - Rational finite products `ratProd` (`ratProd_zero`, `ratProd_succ`, `ratProd_shift`,
     `ratProd_mul`, `ratProd_const`) and signed prime-valuation additivity `value_ratProd`.
   - Square matrix finite products `matProd` (`matProd_zero`, `matProd_succ`, `matProd_shift`,
     `determinant_matProd`, `val_determinant_matProd`, `matProd_intertwine_rect`).
1. **Lift-chain triangle (`LiftTriangle`)**:
   - Parameterized family of finite rational spaces with metrics `G(i, k)`, forward lifts `L(i, k)`,
     descents `D(i, k)`, adjoint partners `Ladj(i, k)`, base embeddings `J(i)`, stem maps `S(i)`,
     and cleared square scalars `λ(i, k), α(i, k), μ(i, k), κ(i, k)`.
   - Primitive-recursive chains `chainMat`, node Gram matrices `nodeGram`, row & triangle
     scalar products (`rowProd`, `triProd`), and composed stem products `stemProd`.
   - Bounded-universal validity predicate `LiftTriangleValid`.
2. **Inner `k`-step bounded inductions**:
   - `chainCommutes_ind`: `λ_row · X(i+1, k) D(i, 0) L(i, 0) = α_row · D(i, k) X(i, k+1)`.
   - `chainAdjoint_ind`: `μ_row · G(i, k+1) X(i, k+1) J(i) = κ_row · D(i, k)ᵀ G(i+1, k) X(i+1, k) J(i+1)`.
3. **Row-to-row Gram step, stem self-adjointness, and outer triangle exchange**:
   - `gram_chain_succ`: `(α_row μ_row) · M(i, k+1) = (λ_row κ_row) · S(i)ᵀ M(i+1, k)`.
   - `stem_metricGram_eq` and `stem_selfAdjoint_of_symmetric`.
   - `gram_triangle_exchange_at`, `gram_triangle_exchange_all`, and `gram_triangle_exchange`:
     `(α_tot μ_tot) · M(0, m) = (λ_tot κ_tot) · S_prod(0, m)ᵀ G₀`.
4. **Master determinant, single-lift volume, `p`-valuation, and good-subspace laws**:
   - `determinant_lift_chain_exchange`, `determinant_lift_chain_single_lifts`,
     `val_determinant_lift_chain_exchange`, `val_determinant_lift_chain_single_lifts`.
   - Invariant-subspace restrictions `good_subspace_lift_chain_exchange`,
     `determinant_good_subspace_lift_chain_exchange`, `val_determinant_good_subspace_lift_chain_exchange`.
5. **Weighted-chain specialization and Kronecker-product triangle transport**:
   - `weightedChain`, `metricGram_weightedChain`, `determinant_weightedChain_exchange`.
   - `kronTriangle`, `kronTriangle_valid`, `chainMat_kronTriangle`, `nodeGram_kronTriangle`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000

namespace LeanProofs.IPRA.Analysis.RationalLiftChainExchange

open_ipra
open LeanProofs.IPRA (one two inst2 subst_inst2 congrInst2 shiftBody inst2_shiftBody)
open LeanProofs.IPRA.AnalyticNumberTheory.PhiLower (prime_two)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula)
open LeanProofs.IPRA.Foundations.BoundedInductTactic (binduct_of_eq binduct_upto_of_eq)
open LeanProofs.IPRA.Foundations.BoundedFormulas (subst_up_shift')
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRowIndependence (transpose subst_transpose)
open RationalArithmetic (multiply subst_multiply)
open RationalAlgebra (multiply_commutative multiply_associative)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalDivision (rationalEq_of_eq rationalEq_refl rationalEq_symm rationalEq_trans
  rationalEq_recode rationalEq_multiply_congr multiply_zero_left multiply_zero_right
  multiply_one_left multiply_one_right)
open RationalGaussianEmbedding (scalarZero scalarOne subst_scalarZero subst_scalarOne)
open RationalIntegerNormalization (normalize_preserves_value)
open RationalSupMetric (numeratorOf denominatorOf)
open RationalDeterminantGramMatrix (determinant_transpose)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)
open RationalScalarPowerGaussianEmbedding (power subst_power power_zero power_succ)
open RationalPrimeValuation
  (nonzero subst_nonzero value subst_value value_of_representation value_multiply congr_value value_power)
open RationalPrimeValuationOrder (nonzero_of_rationalEq not_nonzero_of_rationalEq_zero)
open RationalSymmetricFactorization (symmetric subst_symmetric rationalEqSyntax)
open RationalLocalInversion
  (scaleMat subst_scaleMat scaleMat_congr_matEq scaleMat_mul_left scaleMat_mul_right
    scaleMat_scaleMat scaleMat_one determinant_scalarMat determinant_scaleMat)
open RationalLocalOptimalCarry (transpose_congr_matEq transpose_transpose transpose_matMul)
open RationalPositiveDefiniteInverse
  (ratInv subst_ratInv ratInv_mul_left ratInv_symmetric symmetric_to_matEq_transpose)
open RationalMatrixAlgebra
  (identityMat subst_identityMat matEq matEq_refl matEq_symm matEq_trans
    matEq_congr subst_matEq matMul subst_matMul matMul_congr_left matMul_congr_right matMul_assoc
    matMul_id_left matMul_id_right determinant_congr_matEq determinant_matMul determinant_identityMat)
open RationalMatrixTraceAndProjectors
  (transpose_scaleMat metricGram subst_metricGram)
open RationalMetricTraceInequalities
  (rectMetricAdjoint selfAdjoint subst_selfAdjoint)
open RationalKroneckerProduct
  (matKron subst_matKron matKron_congr_matEq transpose_matKron matKron_scale_left
    matKron_scale_right matKron_id matMul_matKron metricGram_matKron determinant_matKron)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Section 0: Helpers, Bounded `matEq` Induction, Products, and Valuations -/

private theorem subst_one' {l : ℕ} (σ : Fin n → PTm l) :
    Syn.subst σ (one : PTm n) = one := by
  simp only [one, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]

private theorem subst_two' {l : ℕ} (σ : Fin n → PTm l) :
    Syn.subst σ (two : PTm n) = two := by
  simp only [two, one, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]

private theorem subst_up_shift'' {l : ℕ} (σ : Fin n → PTm l) (t : PTm n) :
    Syn.subst (Syn.up σ) (Syn.shift t) = Syn.shift (Syn.subst σ t) :=
  subst_up_shift' σ t

private theorem subst_up2_shift2 {l : ℕ} (σ : Fin n → PTm l) (t : PTm n) :
    Syn.subst (Syn.up (Syn.up σ)) (Syn.shift (Syn.shift t)) =
      Syn.shift (Syn.shift (Syn.subst σ t)) := by
  rw [subst_up_shift', subst_up_shift']

private theorem up_var_zero {k l : ℕ} (σ : Fin k → PTm l) :
    Syn.up σ 0 = var 0 := by
  simp only [Syn.up_zero]

private theorem up_repl_var_one {k : ℕ} (t : PTm (k + 1)) :
    Syn.up (Syn.repl t) 1 = Syn.shift t := by
  have h1 : (1 : Fin (k + 2)) = Fin.succ 0 := Fin.ext (by simp [Nat.mod_eq_of_lt])
  rw [h1, Syn.up_succ, Syn.repl_zero]

private theorem up_inst_var_one {k : ℕ} (t : PTm k) :
    Syn.up (Syn.inst t) 1 = Syn.shift t := by
  have h1 : (1 : Fin (k + 2)) = Fin.succ 0 := Fin.ext (by simp [Nat.mod_eq_of_lt])
  rw [h1, Syn.up_succ, Syn.inst_zero]

private theorem shift_zero : Syn.shift (zero : PTm n) = zero := by
  simp only [Syn.shift, PTm.subst_zero]

private theorem shift_succ (t : PTm n) : Syn.shift (succ t) = succ (Syn.shift t) := by
  simp only [Syn.shift, PTm.subst_succ]

private theorem shift_monus (a b : PTm n) :
    Syn.shift (monus a b) = monus (Syn.shift a) (Syn.shift b) := by
  simp only [Syn.shift, PTm.subst_monus]

private theorem shift_var_zero : Syn.shift (var 0 : PTm (n + 1)) = var 1 := rfl

private theorem up2_var_one {k l : ℕ} (σ : Fin k → PTm l) :
    Syn.up (Syn.up σ) 1 = var 1 := by
  have h1 : (1 : Fin (k + 2)) = Fin.succ 0 := Fin.ext (by simp [Nat.mod_eq_of_lt])
  rw [h1, Syn.up_succ, Syn.up_zero, shift_var_zero]

/-- Unary term instantiation `body(x)`. -/
def inst1 (body : PTm 1) (x : PTm n) : PTm n := Syn.subst ![x] body

@[simp] theorem subst_inst1 {m : ℕ} (σ : Fin n → PTm m) (body : PTm 1) (x : PTm n) :
    Syn.subst σ (inst1 body x) = inst1 body (Syn.subst σ x) := by
  simp only [inst1, Syn.subst_subst, subst_vecCons, subst_vecEmpty]

theorem congrInst1 (body : PTm 1) {x x' : PTm n} (hx : Γ ⊢[PRAAx] x ≐ x') :
    Γ ⊢[PRAAx] inst1 body x ≐ inst1 body x' :=
  Prf.eqCongr body fun j => by fin_cases j; exact hx

private theorem rationalEq_multiply_comm (a b : PTm n) :
    Γ ⊢[PRAAx] rationalEq (multiply a b) (multiply b a) :=
  rationalEq_of_eq (multiply_commutative a b)

private theorem rationalEq_multiply_assoc (a b c : PTm n) :
    Γ ⊢[PRAAx] rationalEq (multiply (multiply a b) c) (multiply a (multiply b c)) :=
  rationalEq_of_eq (multiply_associative a b c)

private theorem rationalEq_multiply_one_left (a : PTm n) :
    Γ ⊢[PRAAx] rationalEq (multiply scalarOne a) a :=
  rationalEq_trans (rationalEq_of_eq (multiply_one_left a)) (rationalEq_recode a)

private theorem rationalEq_multiply_one_right (a : PTm n) :
    Γ ⊢[PRAAx] rationalEq (multiply a scalarOne) a :=
  rationalEq_trans (rationalEq_of_eq (multiply_one_right a)) (rationalEq_recode a)

private theorem zero_or_nonzero (a : PTm n) :
    Γ ⊢[PRAAx] rationalEq a scalarZero ⋎ nonzero a :=
  .orE (zero_or_succ (zabs (numeratorOf a)))
    (.orI₁ (RationalDivision.rationalEq_zero_of_zabs_eq_zero Prf.hyp0))
    (.orI₂ (Order.zero_lt_of_eq_succ Prf.hyp0))

theorem nonzero_right_of_multiply {a b : PTm n} (hab : Γ ⊢[PRAAx] nonzero (multiply a b)) :
    Γ ⊢[PRAAx] nonzero b := by
  refine .orE (zero_or_nonzero b) ?_ Prf.hyp0
  have hz : (rationalEq b scalarZero :: Γ) ⊢[PRAAx] rationalEq (multiply a b) scalarZero :=
    rationalEq_trans
      (rationalEq_multiply_congr (rationalEq_refl a) Prf.hyp0)
      (rationalEq_of_eq (multiply_zero_right a))
  exact not_nonzero_of_rationalEq_zero hz hab.wk

theorem nonzero_left_of_multiply {a b : PTm n} (hab : Γ ⊢[PRAAx] nonzero (multiply a b)) :
    Γ ⊢[PRAAx] nonzero a :=
  nonzero_right_of_multiply (nonzero_of_rationalEq hab (rationalEq_multiply_comm b a))

private theorem scalarOne_value (p : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] nonzero (scalarOne : PTm n) ⋏ ZT.eq (value p (scalarOne : PTm n)) (ZT.ofNat zero) := by
  have h := value_of_representation p (scalarOne : PTm n) one (ZT.ofNat one) hp
    (le_congr (.eqRefl _) (Foundations.GapDecision.zabs_ofNat one).eqSymm (le_refl one))
    (le_refl one) (normalize_preserves_value _ _ (le_refl one))
  have v := (AnalyticNumberTheory.ValuationMul.val_congr p (Foundations.GapDecision.zabs_ofNat one)).eqTrans
    (AnalyticNumberTheory.ValuationMul.val_one hp.andE₁)
  have e : Γ ⊢[PRAAx] ZT.eq
      (⟨AnalyticNumberTheory.Valuation.val p (zabs (ZT.ofNat one)),
        AnalyticNumberTheory.Valuation.val p one⟩ : ZT n) (ZT.ofNat zero) :=
    (congrAdd v (.eqRefl zero)).eqTrans
      (congrAdd (.eqRefl zero) (AnalyticNumberTheory.ValuationMul.val_one hp.andE₁).eqSymm)
  exact .andI h.andE₁ (ZT.derive ((ZT.toZ_eq h.andE₂).trans (ZT.toZ_eq e)))

private theorem value_of_code_eq {p x y : PTm n} (h : Γ ⊢[PRAAx] x ≐ y) :
    Γ ⊢[PRAAx] ZT.eq (value p x) (value p y) := by
  have v := Prf.eqSubst (Γ := Γ) (Ax := PRAAx)
    (ZT.eq (value (var 0) (var 1)) (value (var 0) (var 2)) : Fm PTm 3)
    ![p, x, x] ![p, x, y] (fun i => by fin_cases i <;> first | exact h | exact .eqRefl _)
    (by simpa only [ZT.subst_eq, subst_value, Syn.subst_var, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] using
      (ZT.derive (Γ := Γ) (rfl : ZT.toZ Γ (value p x) = ZT.toZ Γ (value p x))))
  simpa only [ZT.subst_eq, subst_value, Syn.subst_var, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] using v

private theorem nonzero_of_code_eq {x y : PTm n} (h : Γ ⊢[PRAAx] x ≐ y)
    (hy : Γ ⊢[PRAAx] nonzero y) : Γ ⊢[PRAAx] nonzero x := by
  simpa only [subst_nonzero, Syn.subst_var, Matrix.cons_val_zero] using
    Prf.eqSubst (nonzero (var 0) : Fm PTm 1) ![y] ![x] (fun i => by fin_cases i; exact h.eqSymm)
      (by simpa only [subst_nonzero, Syn.subst_var, Matrix.cons_val_zero] using hy)

/-! ### Bounded Syntax and Induction Helpers for `matEq` -/

/-- Bounded-syntax representation of `matEq A B M N`. -/
def matEqSyntax (A B M N : PTm n) : BFm n :=
  .all M (.all (Syn.shift N)
    (rationalEqSyntax (cell (Syn.shift (Syn.shift A)) (Syn.shift (var 0)) (var 0))
      (cell (Syn.shift (Syn.shift B)) (Syn.shift (var 0)) (var 0))))

theorem formula_matEqSyntax (A B M N : PTm n) :
    formula (matEqSyntax A B M N) = matEq A B M N := rfl

/-- Unbounded bounded-formula induction with a `matEq` invariant. -/
theorem binduct_matEq (N : PTm n) (A B M R : PTm (n + 1)) {target : Fm PTm n}
    (heq : (matEq A B M R).subst (Syn.inst N) = target)
    (base : Γ ⊢[PRAAx] (matEq A B M R).subst (Syn.inst zero))
    (step : (matEq A B M R :: Γ.map Fm.shift) ⊢[PRAAx]
      (matEq A B M R).subst (Syn.repl (succ (var 0)))) :
    Γ ⊢[PRAAx] target :=
  binduct_of_eq N (matEqSyntax A B M R) (matEq A B M R) (formula_matEqSyntax A B M R) heq base step

/-- Bounded induction up to `N` with a `matEq` invariant. -/
theorem binduct_upto_matEq (N : PTm n) (A B M R : PTm (n + 1)) {target : Fm PTm n}
    (heq : (matEq A B M R).subst (Syn.inst N) = target)
    (base : Γ ⊢[PRAAx] (matEq A B M R).subst (Syn.inst zero))
    (step : (lt (var 0) (Syn.shift N) :: matEq A B M R :: Γ.map Fm.shift) ⊢[PRAAx]
      (matEq A B M R).subst (Syn.repl (succ (var 0)))) :
    Γ ⊢[PRAAx] target :=
  binduct_upto_of_eq N (matEqSyntax A B M R) (matEq A B M R) (formula_matEqSyntax A B M R) heq base step

/-- Bounded induction up to `N` with a bounded-universal `matEq` invariant. -/
theorem binduct_upto_all_matEq (N : PTm n) (bd : PTm (n + 1)) (A B M R : PTm (n + 2))
    {target : Fm PTm n}
    (heq : (Fm.all (lt (var 0) (Syn.shift bd) ⟶ matEq A B M R)).subst (Syn.inst N) = target)
    (base : Γ ⊢[PRAAx] (Fm.all (lt (var 0) (Syn.shift bd) ⟶ matEq A B M R)).subst (Syn.inst zero))
    (step : (lt (var 0) (Syn.shift N) ::
        Fm.all (lt (var 0) (Syn.shift bd) ⟶ matEq A B M R) :: Γ.map Fm.shift) ⊢[PRAAx]
      (Fm.all (lt (var 0) (Syn.shift bd) ⟶ matEq A B M R)).subst (Syn.repl (succ (var 0)))) :
    Γ ⊢[PRAAx] target :=
  binduct_upto_of_eq N (.all bd (matEqSyntax A B M R))
    (Fm.all (lt (var 0) (Syn.shift bd) ⟶ matEq A B M R)) rfl heq base step

/-! ### Arithmetic / Order / Monus Helpers -/

private theorem le_add_of_le_monus {a b c : PTm n}
    (hb : Γ ⊢[PRAAx] le b c) (ha : Γ ⊢[PRAAx] le a (monus c b)) :
    Γ ⊢[PRAAx] le (a + b) c := by
  have hc := eq_add_of_le hb
  have hm := eq_add_of_le ha
  refine le_of_eq_add (d := monus (monus c b) a) ?_
  apply deriveNat
  have e1 := natEq hc
  have e2 := natEq hm
  simp only [Q.mk_add, map_add] at e1 e2 ⊢
  linear_combination e1 + e2

private theorem le_monus_of_add_le {a b c : PTm n}
    (h : Γ ⊢[PRAAx] le (a + b) c) : Γ ⊢[PRAAx] le a (monus c b) := by
  have hc := eq_add_of_le h
  have e : Γ ⊢[PRAAx] c ≐ (a + monus c (a + b)) + b := by
    apply deriveNat
    have e1 := natEq hc
    simp only [Q.mk_add, map_add] at e1 ⊢
    linear_combination e1
  have hm := (congrMonus e (.eqRefl b)).eqTrans (add_monus (a + monus c (a + b)) b)
  exact le_of_eq_add hm

private theorem monus_succ_succ_self (k r : PTm n) :
    Γ ⊢[PRAAx] monus (succ k) (succ (succ r)) ≐ monus k (succ r) :=
  succ_monus_succ k (succ r)

private theorem monus_succ_one (k : PTm n) :
    Γ ⊢[PRAAx] monus (succ k) one ≐ k :=
  (succ_monus_succ k zero).eqTrans (monus_zero k)

private theorem add_succ_eq_succ_add (a b : PTm n) :
    Γ ⊢[PRAAx] a + succ b ≐ succ a + b :=
  (add_succ a b).eqTrans (succ_add a b).eqSymm

/-! ### Matrix Algebra, Metric Gram Factorization, and Metric-Adjoint Intertwining -/

theorem matMul_congr_matEq {A A' B B' M K N : PTm n}
    (hA : Γ ⊢[PRAAx] matEq A A' M K) (hB : Γ ⊢[PRAAx] matEq B B' K N) :
    Γ ⊢[PRAAx] matEq (matMul A B M K N) (matMul A' B' M K N) M N :=
  matEq_trans (matMul_congr_left B M K N hA) (matMul_congr_right A' M K N hB)

theorem matEq_of_eq {A B M N : PTm n} (h : Γ ⊢[PRAAx] A ≐ B) :
    Γ ⊢[PRAAx] matEq A B M N :=
  matEq_congr (.eqRefl A) h (.eqRefl M) (.eqRefl N) (matEq_refl A M N)

private theorem congrMatMul {A A' B B' M M' K K' N N' : PTm n}
    (hA : Γ ⊢[PRAAx] A ≐ A') (hB : Γ ⊢[PRAAx] B ≐ B')
    (hM : Γ ⊢[PRAAx] M ≐ M') (hK : Γ ⊢[PRAAx] K ≐ K') (hN : Γ ⊢[PRAAx] N ≐ N') :
    Γ ⊢[PRAAx] matMul A B M K N ≐ matMul A' B' M' K' N' := by
  have hc := Prf.eqCongr (Γ := Γ) (Ax := PRAAx)
    (matMul (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    (σ := ![A, B, M, K, N]) (σ' := ![A', B', M', K', N'])
    (fun j => by
      fin_cases j
      · exact hA
      · exact hB
      · exact hM
      · exact hK
      · exact hN)
  simp only [subst_matMul, Syn.subst_var] at hc
  exact hc

private theorem congrScaleMat {s s' A A' M M' N N' : PTm n}
    (hs : Γ ⊢[PRAAx] s ≐ s') (hA : Γ ⊢[PRAAx] A ≐ A')
    (hM : Γ ⊢[PRAAx] M ≐ M') (hN : Γ ⊢[PRAAx] N ≐ N') :
    Γ ⊢[PRAAx] scaleMat s A M N ≐ scaleMat s' A' M' N' := by
  have hc := Prf.eqCongr (Γ := Γ) (Ax := PRAAx)
    (scaleMat (var 0) (var 1) (var 2) (var 3) : PTm 4)
    (σ := ![s, A, M, N]) (σ' := ![s', A', M', N'])
    (fun j => by
      fin_cases j
      · exact hs
      · exact hA
      · exact hM
      · exact hN)
  simp only [subst_scaleMat, Syn.subst_var] at hc
  exact hc

private theorem congrTranspose {A A' M M' N N' : PTm n}
    (hA : Γ ⊢[PRAAx] A ≐ A') (hM : Γ ⊢[PRAAx] M ≐ M') (hN : Γ ⊢[PRAAx] N ≐ N') :
    Γ ⊢[PRAAx] transpose A M N ≐ transpose A' M' N' := by
  have hc := Prf.eqCongr (Γ := Γ) (Ax := PRAAx)
    (transpose (var 0) (var 1) (var 2) : PTm 3)
    (σ := ![A, M, N]) (σ' := ![A', M', N'])
    (fun j => by
      fin_cases j
      · exact hA
      · exact hM
      · exact hN)
  simp only [subst_transpose, Syn.subst_var] at hc
  exact hc

private theorem congrMetricGram {G G' V V' m m' r r' : PTm n}
    (hG : Γ ⊢[PRAAx] G ≐ G') (hV : Γ ⊢[PRAAx] V ≐ V')
    (hm : Γ ⊢[PRAAx] m ≐ m') (hr : Γ ⊢[PRAAx] r ≐ r') :
    Γ ⊢[PRAAx] metricGram G V m r ≐ metricGram G' V' m' r' := by
  have hc := Prf.eqCongr (Γ := Γ) (Ax := PRAAx)
    (metricGram (var 0) (var 1) (var 2) (var 3) : PTm 4)
    (σ := ![G, V, m, r]) (σ' := ![G', V', m', r'])
    (fun j => by
      fin_cases j
      · exact hG
      · exact hV
      · exact hm
      · exact hr)
  simp only [subst_metricGram, Syn.subst_var] at hc
  exact hc

private theorem congrMatKron {A A' B B' m₁ m₁' n₁ n₁' m₂ m₂' n₂ n₂' : PTm n}
    (hA : Γ ⊢[PRAAx] A ≐ A') (hB : Γ ⊢[PRAAx] B ≐ B')
    (hm₁ : Γ ⊢[PRAAx] m₁ ≐ m₁') (hn₁ : Γ ⊢[PRAAx] n₁ ≐ n₁')
    (hm₂ : Γ ⊢[PRAAx] m₂ ≐ m₂') (hn₂ : Γ ⊢[PRAAx] n₂ ≐ n₂') :
    Γ ⊢[PRAAx] matKron A B m₁ n₁ m₂ n₂ ≐ matKron A' B' m₁' n₁' m₂' n₂' := by
  have hc := Prf.eqCongr (Γ := Γ) (Ax := PRAAx)
    (matKron (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
    (σ := ![A, B, m₁, n₁, m₂, n₂]) (σ' := ![A', B', m₁', n₁', m₂', n₂'])
    (fun j => by
      fin_cases j
      · exact hA
      · exact hB
      · exact hm₁
      · exact hn₁
      · exact hm₂
      · exact hn₂)
  simp only [subst_matKron, Syn.subst_var] at hc
  exact hc

theorem metricGram_congr_matEq {G G' V V' m r : PTm n}
    (hG : Γ ⊢[PRAAx] matEq G G' m m) (hV : Γ ⊢[PRAAx] matEq V V' m r) :
    Γ ⊢[PRAAx] matEq (metricGram G V m r) (metricGram G' V' m r) r r :=
  matMul_congr_matEq (matMul_congr_matEq (transpose_congr_matEq hV) hG) hV

theorem metricGram_split (G V m r : PTm n) :
    Γ ⊢[PRAAx] matEq (metricGram G V m r)
      (matMul (transpose V m r) (matMul G V m m r) r m r) r r :=
  matMul_assoc (transpose V m r) G V r m m r

theorem metricGram_scale_metric (s G V m r : PTm n) :
    Γ ⊢[PRAAx] matEq (metricGram (scaleMat s G m m) V m r)
      (scaleMat s (metricGram G V m r) r r) r r := by
  have p1 : Γ ⊢[PRAAx] _ := matMul_congr_left V r m r (scaleMat_mul_left s (transpose V m r) G r m m)
  exact matEq_trans p1 (scaleMat_mul_right s (matMul (transpose V m r) G r m m) V r m r)

theorem metricGram_scale_basis (G s V m r : PTm n) :
    Γ ⊢[PRAAx] matEq (metricGram G (scaleMat s V m r) m r)
      (scaleMat (multiply s s) (metricGram G V m r) r r) r r := by
  have t : Γ ⊢[PRAAx] _ := transpose_scaleMat s V m r
  have p1 : Γ ⊢[PRAAx] _ := matMul_congr_left (scaleMat s V m r) r m r
    (matEq_trans (matMul_congr_left G r m m t) (scaleMat_mul_right s (transpose V m r) G r m m))
  have p2 : Γ ⊢[PRAAx] _ := matEq_trans p1
    (scaleMat_mul_right s (matMul (transpose V m r) G r m m) (scaleMat s V m r) r m r)
  have p3 : Γ ⊢[PRAAx] _ := matEq_trans p2 (scaleMat_congr_matEq (rationalEq_refl s)
    (scaleMat_mul_left s (matMul (transpose V m r) G r m m) V r m r))
  exact matEq_trans p3 (scaleMat_scaleMat s s (metricGram G V m r) r r)

theorem metricGram_id_basis (G m : PTm n) :
    Γ ⊢[PRAAx] matEq (metricGram G (identityMat m) m m) G m m := by
  have p1 : Γ ⊢[PRAAx] _ := matMul_congr_left G m m m (RationalBlockTriangular.transpose_identityMat m)
  exact matEq_trans (matMul_congr_left (identityMat m) m m m
    (matEq_trans p1 (matMul_id_left G m m))) (matMul_id_right G m m)

/-- Rectangular basis change inside a metric Gram matrix (`rh_global.tex` §4.3):
`(M B)ᵀ G (M B) = Bᵀ (Mᵀ G M) B`. -/
theorem metricGram_right_factor (G M B m r s : PTm n) :
    Γ ⊢[PRAAx] matEq (metricGram G (matMul M B m r s) m s)
      (metricGram (metricGram G M m r) B r s) s s := by
  have t : Γ ⊢[PRAAx] _ := transpose_matMul M B m r s
  have p1 : Γ ⊢[PRAAx] matEq
      (matMul (matMul (transpose (matMul M B m r s) m s) G s m m) (matMul M B m r s) s m s)
      (matMul (matMul (matMul (transpose B r s) (transpose M m r) s r m) G s m m)
        (matMul M B m r s) s m s) s s :=
    matMul_congr_left (matMul M B m r s) s m s (matMul_congr_left G s m m t)
  have p2 : Γ ⊢[PRAAx] matEq
      (matMul (matMul (matMul (transpose B r s) (transpose M m r) s r m) G s m m)
        (matMul M B m r s) s m s)
      (matMul (matMul (transpose B r s) (matMul (transpose M m r) G r m m) s r m)
        (matMul M B m r s) s m s) s s :=
    matMul_congr_left (matMul M B m r s) s m s
      (matMul_assoc (transpose B r s) (transpose M m r) G s r m m)
  have p3 : Γ ⊢[PRAAx] matEq
      (matMul (matMul (transpose B r s) (matMul (transpose M m r) G r m m) s r m)
        (matMul M B m r s) s m s)
      (matMul (transpose B r s)
        (matMul (matMul (transpose M m r) G r m m) (matMul M B m r s) r m s) s r s) s s :=
    matMul_assoc (transpose B r s) (matMul (transpose M m r) G r m m)
      (matMul M B m r s) s r m s
  have p4 : Γ ⊢[PRAAx] matEq
      (matMul (matMul (transpose M m r) G r m m) (matMul M B m r s) r m s)
      (matMul (metricGram G M m r) B r r s) r s :=
    matEq_symm (matMul_assoc (matMul (transpose M m r) G r m m) M B r m r s)
  have p5 : Γ ⊢[PRAAx] matEq
      (matMul (transpose B r s) (matMul (metricGram G M m r) B r r s) s r s)
      (metricGram (metricGram G M m r) B r s) s s :=
    matEq_symm (matMul_assoc (transpose B r s) (metricGram G M m r) B s r r s)
  exact matEq_trans p1 (matEq_trans p2 (matEq_trans p3
    (matEq_trans (matMul_congr_right (transpose B r s) s r s p4) p5)))

/-- Determinant factorization under a square right basis change `B : r × r`. -/
theorem determinant_metricGram_right_factor (G M B m r : PTm n) :
    Γ ⊢[PRAAx] rationalEq (determinant (metricGram G (matMul M B m r r) m r) r)
      (multiply (multiply (determinant B r) (determinant B r))
        (determinant (metricGram G M m r) r)) := by
  have hM : Γ ⊢[PRAAx] _ := metricGram_right_factor G M B m r r
  have d1 := determinant_congr_matEq _ _ r hM
  have d2 := determinant_matMul (Γ := Γ) (matMul (transpose B r r) (metricGram G M m r) r r r) B r
  have d3 := determinant_matMul (Γ := Γ) (transpose B r r) (metricGram G M m r) r
  have dT := determinant_transpose (Γ := Γ) B r
  have d4 := rationalEq_multiply_congr
    (rationalEq_multiply_congr dT (rationalEq_refl (determinant (metricGram G M m r) r)))
    (rationalEq_refl (determinant B r))
  have d5 := rationalEq_trans (rationalEq_trans d1 d2)
    (rationalEq_multiply_congr d3 (rationalEq_refl (determinant B r)))
  have d6 := rationalEq_trans d5 d4
  have assoc1 := rationalEq_of_eq (Γ := Γ) (multiply_associative (determinant B r)
    (determinant (metricGram G M m r) r) (determinant B r))
  have comm := rationalEq_multiply_congr (rationalEq_refl (determinant B r))
    (rationalEq_multiply_comm (Γ := Γ) (determinant (metricGram G M m r) r) (determinant B r))
  have assoc2 := rationalEq_symm (rationalEq_of_eq (Γ := Γ) (multiply_associative (determinant B r)
    (determinant B r) (determinant (metricGram G M m r) r)))
  exact rationalEq_trans d6 (rationalEq_trans assoc1 (rationalEq_trans comm assoc2))

/-- Signed prime-valuation identity for `det((M B)ᵀ G (M B)) = (det B)² · det(Mᵀ G M)`. -/
theorem val_determinant_metricGram_right_factor (p G M B m r : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (hB : Γ ⊢[PRAAx] nonzero (determinant B r))
    (hGM : Γ ⊢[PRAAx] nonzero (determinant (metricGram G M m r) r)) :
    Γ ⊢[PRAAx] nonzero (determinant (metricGram G (matMul M B m r r) m r) r) ⋏
      ZT.eq (value p (determinant (metricGram G (matMul M B m r r) m r) r))
        (ZT.ofNat two * value p (determinant B r) + value p (determinant (metricGram G M m r) r)) := by
  have hBB := value_multiply p (determinant B r) (determinant B r) hp hB hB
  have hProd := value_multiply p (multiply (determinant B r) (determinant B r))
    (determinant (metricGram G M m r) r) hp hBB.andE₁ hGM
  have hc := congr_value p _ _ hp hProd.andE₁ (determinant_metricGram_right_factor G M B m r)
  refine .andI hc.andE₁ (ZT.derive ?_)
  rw [ZT.toZ_eq hc.andE₂, ZT.toZ_eq hProd.andE₂]
  simp only [ZT.toZ_add]
  rw [ZT.toZ_eq hBB.andE₂, ZT.toZ_add]
  simp only [two, one, ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_succ, Q.mk_zero, map_add, map_zero, map_one]
  ring

/-- The rectangular metric adjoint automatically satisfies `(A*)ᵀ · G₂ = G₁ · A`
whenever `G₁, G₂` are symmetric and `G₂` is nonsingular. -/
theorem rectMetricAdjoint_intertwine (G₁ G₂ A M N : PTm n)
    (hG₁sym : Γ ⊢[PRAAx] symmetric G₁ M)
    (hG₂sym : Γ ⊢[PRAAx] symmetric G₂ N)
    (hG₂nz : Γ ⊢[PRAAx] nonzero (determinant G₂ N)) :
    Γ ⊢[PRAAx] matEq (matMul (transpose (rectMetricAdjoint G₁ G₂ A M N) N M) G₂ M N N)
      (matMul G₁ A M M N) M N := by
  have hG₁T := symmetric_to_matEq_transpose hG₁sym
  have hG₂invT : Γ ⊢[PRAAx] matEq (transpose (ratInv G₂ N) N N) (ratInv G₂ N) N N :=
    symmetric_to_matEq_transpose (ratInv_symmetric G₂ N hG₂sym hG₂nz)
  have p1 : Γ ⊢[PRAAx] _ :=
    transpose_matMul (matMul (ratInv G₂ N) (transpose A M N) N N M) G₁ N M M
  have p2 : Γ ⊢[PRAAx] _ := matEq_trans (transpose_matMul (ratInv G₂ N) (transpose A M N) N N M)
    (matMul_congr_matEq (transpose_transpose A M N) hG₂invT)
  have hT := matEq_trans p1 (matMul_congr_matEq hG₁T p2)
  have m1 : Γ ⊢[PRAAx] _ := matMul_congr_left G₂ M N N hT
  have m2 : Γ ⊢[PRAAx] _ := matMul_assoc G₁ (matMul A (ratInv G₂ N) M N N) G₂ M M N N
  have m3 : Γ ⊢[PRAAx] _ := matMul_congr_right G₁ M M N
    (matEq_trans (matMul_assoc A (ratInv G₂ N) G₂ M N N N)
      (matEq_trans (matMul_congr_right A M N N (ratInv_mul_left G₂ N hG₂nz))
        (matMul_id_right A M N)))
  exact matEq_trans m1 (matEq_trans m2 m3)

/-- Operator-level square adjoint relation `μ · D · Ladj = κ · LadjNext · Dnext` together with
intertwining `Gcurr · Lnext = LadjNextᵀ · Gnext` yields the cleared metric Square Adjoint law
`μ · Ladjᵀ · Dᵀ · Gnext = κ · Dnextᵀ · Gcurr · Lnext`. -/
theorem squareAdjoint_of_operator_adj
    (Gnext Gcurr Lnext Dcurr Dnext Ladj LadjNext mu kappa d_ik1 d_ik2 d_i1k d_i1k1 : PTm n)
    (hInter : Γ ⊢[PRAAx] matEq (matMul Gcurr Lnext d_i1k1 d_i1k d_i1k)
      (matMul (transpose LadjNext d_i1k d_i1k1) Gnext d_i1k1 d_i1k d_i1k) d_i1k1 d_i1k)
    (hOp : Γ ⊢[PRAAx] matEq (scaleMat mu (matMul Dcurr Ladj d_i1k d_ik1 d_ik2) d_i1k d_ik2)
      (scaleMat kappa (matMul LadjNext Dnext d_i1k d_i1k1 d_ik2) d_i1k d_ik2) d_i1k d_ik2) :
    Γ ⊢[PRAAx] matEq
      (scaleMat mu (matMul (matMul (transpose Ladj d_ik1 d_ik2) (transpose Dcurr d_i1k d_ik1)
        d_ik2 d_ik1 d_i1k) Gnext d_ik2 d_i1k d_i1k) d_ik2 d_i1k)
      (scaleMat kappa (matMul (transpose Dnext d_i1k1 d_ik2)
        (matMul Gcurr Lnext d_i1k1 d_i1k d_i1k) d_ik2 d_i1k1 d_i1k) d_ik2 d_i1k) d_ik2 d_i1k := by
  have hT0 := transpose_congr_matEq hOp
  have hTL : Γ ⊢[PRAAx] _ := matEq_trans (transpose_scaleMat mu _ d_i1k d_ik2)
    (scaleMat_congr_matEq (rationalEq_refl mu) (transpose_matMul Dcurr Ladj d_i1k d_ik1 d_ik2))
  have hTR : Γ ⊢[PRAAx] _ := matEq_trans (transpose_scaleMat kappa _ d_i1k d_ik2)
    (scaleMat_congr_matEq (rationalEq_refl kappa) (transpose_matMul LadjNext Dnext d_i1k d_i1k1 d_ik2))
  have hTrans := matEq_trans (matEq_symm hTL) (matEq_trans hT0 hTR)
  have hMul := matMul_congr_left Gnext d_ik2 d_i1k d_i1k hTrans
  have hL : Γ ⊢[PRAAx] _ := scaleMat_mul_right mu (matMul (transpose Ladj d_ik1 d_ik2) (transpose Dcurr d_i1k d_ik1)
    d_ik2 d_ik1 d_i1k) Gnext d_ik2 d_i1k d_i1k
  have hR1 : Γ ⊢[PRAAx] _ := scaleMat_mul_right kappa (matMul (transpose Dnext d_i1k1 d_ik2)
    (transpose LadjNext d_i1k d_i1k1) d_ik2 d_i1k1 d_i1k) Gnext d_ik2 d_i1k d_i1k
  have hR2 : Γ ⊢[PRAAx] _ := scaleMat_congr_matEq (rationalEq_refl kappa)
    (matMul_assoc (transpose Dnext d_i1k1 d_ik2) (transpose LadjNext d_i1k d_i1k1) Gnext
      d_ik2 d_i1k1 d_i1k d_i1k)
  have hR3 : Γ ⊢[PRAAx] _ := scaleMat_congr_matEq (rationalEq_refl kappa)
    (matMul_congr_right (transpose Dnext d_i1k1 d_ik2) d_ik2 d_i1k1 d_i1k (matEq_symm hInter))
  exact matEq_trans (matEq_symm hL) (matEq_trans hMul (matEq_trans hR1 (matEq_trans hR2 hR3)))

/-! ### Rational Finite Products `ratProd` and Signed Valuation Sum `valSum` -/

/-- Primitive-recursive rational finite product `∏_{k < N} f(k, x)`.
In `rec2 (scalarOne) step`, `var 0 = k`, `var 1 = acc`, `var 2 = x`. -/
def ratProdF (f : PTm 2) : PR 2 :=
  rec2 (scalarOne : PTm 1) (multiply (var 1) (inst2 f (var 0) (var 2)))

def ratProd (f : PTm 2) (N x : PTm n) : PTm n :=
  ap2 (ratProdF f) N x

ipra_subst ratProd

theorem ratProd_zero (f : PTm 2) (x : PTm n) :
    Γ ⊢[PRAAx] ratProd f zero x ≐ scalarOne := by
  simpa only [ratProd, ratProdF, subst_scalarOne] using
    rec2_zero (Γ := Γ) (scalarOne : PTm 1) (multiply (var 1) (inst2 f (var 0) (var 2))) x

theorem ratProd_succ (f : PTm 2) (k x : PTm n) :
    Γ ⊢[PRAAx] ratProd f (succ k) x ≐ multiply (ratProd f k x) (inst2 f k x) := by
  simpa only [ratProd, ratProdF, subst_multiply, subst_inst2, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] using
    rec2_succ (Γ := Γ) (scalarOne : PTm 1) (multiply (var 1) (inst2 f (var 0) (var 2))) k x

theorem ratProd_congr {f : PTm 2} {N N' x x' : PTm n}
    (hN : Γ ⊢[PRAAx] N ≐ N') (hx : Γ ⊢[PRAAx] x ≐ x') :
    Γ ⊢[PRAAx] ratProd f N x ≐ ratProd f N' x' :=
  congrAp2 (ratProdF f) hN hx

theorem ratProd_congr_bounded (f g : PTm 2) (N x y : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      rationalEq (inst2 f (var 0) (Syn.shift x)) (inst2 g (var 0) (Syn.shift y)))) :
    Γ ⊢[PRAAx] rationalEq (ratProd f N x) (ratProd g N y) := by
  let P : Fm PTm (n + 1) :=
    rationalEq (ratProd f (var 0) (Syn.shift x)) (ratProd g (var 0) (Syn.shift y))
  have atN : Γ ⊢[PRAAx] P.subst (Syn.inst N) := by
    refine qfIndUpTo N trivial ?_ ?_
    · simpa only [P, subst_rationalEq, subst_ratProd, Syn.subst_var, Syn.inst_zero,
        Syn.subst_inst_shift] using
        rationalEq_trans (rationalEq_of_eq (ratProd_zero f x))
          (rationalEq_symm (rationalEq_of_eq (ratProd_zero g y)))
    · simp only [P, subst_rationalEq, subst_ratProd, Syn.subst_var, Syn.repl_zero, subst_repl_shift]
      refine .impI ?_
      let x₁ := Syn.shift x
      let y₁ := Syn.shift y
      let j : PTm (n + 1) := var 0
      let Δ := lt j (Syn.shift N) :: rationalEq (ratProd f j x₁) (ratProd g j y₁) :: Γ.map Fm.shift
      have hj : Δ ⊢[PRAAx] lt j (Syn.shift N) := Prf.hyp0
      have hih : Δ ⊢[PRAAx] rationalEq (ratProd f j x₁) (ratProd g j y₁) := Prf.hyp1
      have hf : Δ ⊢[PRAAx] rationalEq (inst2 f j x₁) (inst2 g j y₁) := by
        have ha : Δ ⊢[PRAAx] _ := h.shift.wk.wk.allE j
        simp only [Fm.shift, Fm.subst_all, Fm.subst_imp, subst_lt, subst_rationalEq,
          subst_inst2, Syn.subst_var, up_var_zero, subst_up_shift'', Syn.inst_zero,
          Syn.subst_inst_shift] at ha
        exact ha.impE hj
      have hL := rationalEq_of_eq (ratProd_succ (Γ := Δ) f j x₁)
      have hR := rationalEq_symm (rationalEq_of_eq (ratProd_succ (Γ := Δ) g j y₁))
      exact rationalEq_trans hL (rationalEq_trans (rationalEq_multiply_congr hih hf) hR)
  simpa only [P, subst_rationalEq, subst_ratProd, Syn.subst_var, Syn.inst_zero,
    Syn.subst_inst_shift] using atN

theorem ratProd_shift (f : PTm 2) (N x : PTm n) :
    Γ ⊢[PRAAx] rationalEq (ratProd f (succ N) x)
      (multiply (inst2 f zero x) (ratProd (shiftBody f) N x)) := by
  let P : Fm PTm (n + 1) :=
    rationalEq (ratProd f (succ (var 0)) (Syn.shift x))
      (multiply (inst2 f zero (Syn.shift x)) (ratProd (shiftBody f) (var 0) (Syn.shift x)))
  have hall : Γ ⊢[PRAAx] Fm.all P := by
    ipra_qfind (trivial) [P, subst_rationalEq, subst_ratProd, subst_multiply, subst_inst2,
      PTm.subst_succ, PTm.subst_zero]
    · have hL := rationalEq_of_eq (ratProd_succ (Γ := Γ) f zero x)
      have hL1 := rationalEq_multiply_congr (rationalEq_of_eq (ratProd_zero (Γ := Γ) f x))
        (rationalEq_refl (inst2 f zero x))
      have hL2 := rationalEq_multiply_one_left (Γ := Γ) (inst2 f zero x)
      have hR := rationalEq_multiply_congr (rationalEq_refl (inst2 f zero x))
        (rationalEq_of_eq (ratProd_zero (Γ := Γ) (shiftBody f) x))
      have hR1 := rationalEq_multiply_one_right (Γ := Γ) (inst2 f zero x)
      exact rationalEq_trans (rationalEq_trans (rationalEq_trans hL hL1) hL2)
        (rationalEq_symm (rationalEq_trans hR hR1))
    · let x₁ := Syn.shift x
      let j : PTm (n + 1) := var 0
      let Δ := P :: Γ.map Fm.shift
      have hih : Δ ⊢[PRAAx] rationalEq (ratProd f (succ j) x₁)
          (multiply (inst2 f zero x₁) (ratProd (shiftBody f) j x₁)) := Prf.hyp0
      have s1 := rationalEq_of_eq (ratProd_succ (Γ := Δ) f (succ j) x₁)
      have eq_f : Δ ⊢[PRAAx] rationalEq (inst2 f (succ j) x₁) (inst2 (shiftBody f) j x₁) := by
        rw [inst2_shiftBody]
        exact rationalEq_refl _
      have s2 := rationalEq_multiply_congr hih eq_f
      have s3 := rationalEq_multiply_assoc (Γ := Δ) (inst2 f zero x₁)
        (ratProd (shiftBody f) j x₁) (inst2 (shiftBody f) j x₁)
      have s4 := rationalEq_multiply_congr (rationalEq_refl (inst2 f zero x₁))
        (rationalEq_symm (rationalEq_of_eq (ratProd_succ (Γ := Δ) (shiftBody f) j x₁)))
      exact rationalEq_trans s1 (rationalEq_trans s2 (rationalEq_trans s3 s4))
  simpa only [P, subst_rationalEq, subst_ratProd, subst_multiply, subst_inst2,
    PTm.subst_succ, PTm.subst_zero, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using
    hall.allE N

def mulBody (f g : PTm 2) : PTm 2 := multiply f g

@[simp] theorem inst2_mulBody (f g : PTm 2) (k x : PTm n) :
    inst2 (mulBody f g) k x = multiply (inst2 f k x) (inst2 g k x) := by
  simp only [mulBody, inst2, subst_multiply]

theorem ratProd_mul (f g : PTm 2) (N x : PTm n) :
    Γ ⊢[PRAAx] rationalEq (ratProd (mulBody f g) N x)
      (multiply (ratProd f N x) (ratProd g N x)) := by
  let P : Fm PTm (n + 1) :=
    rationalEq (ratProd (mulBody f g) (var 0) (Syn.shift x))
      (multiply (ratProd f (var 0) (Syn.shift x)) (ratProd g (var 0) (Syn.shift x)))
  have hall : Γ ⊢[PRAAx] Fm.all P := by
    ipra_qfind (trivial) [P, subst_rationalEq, subst_ratProd, subst_multiply]
    · exact rationalEq_trans (rationalEq_of_eq (ratProd_zero (Γ := Γ) (mulBody f g) x))
        (rationalEq_symm (rationalEq_trans
          (rationalEq_multiply_congr (rationalEq_of_eq (ratProd_zero (Γ := Γ) f x))
            (rationalEq_of_eq (ratProd_zero (Γ := Γ) g x)))
          (rationalEq_multiply_one_left (Γ := Γ) scalarOne)))
    · let x₁ := Syn.shift x
      let j : PTm (n + 1) := var 0
      let Δ := P :: Γ.map Fm.shift
      have hih : Δ ⊢[PRAAx] rationalEq (ratProd (mulBody f g) j x₁)
          (multiply (ratProd f j x₁) (ratProd g j x₁)) := Prf.hyp0
      have e1 := rationalEq_of_eq (ratProd_succ (Γ := Δ) (mulBody f g) j x₁)
      have e2 : Δ ⊢[PRAAx] rationalEq
          (multiply (ratProd (mulBody f g) j x₁) (inst2 (mulBody f g) j x₁))
          (multiply (ratProd (mulBody f g) j x₁) (multiply (inst2 f j x₁) (inst2 g j x₁))) := by
        rw [inst2_mulBody]; exact rationalEq_refl _
      have e3 := rationalEq_multiply_congr hih
        (rationalEq_refl (multiply (inst2 f j x₁) (inst2 g j x₁)))
      have rearr : ∀ (A B a b : PTm (n + 1)),
          Δ ⊢[PRAAx] rationalEq (multiply (multiply A B) (multiply a b))
            (multiply (multiply A a) (multiply B b)) := fun A B a b => by
        have t1 := rationalEq_multiply_assoc (Γ := Δ) A B (multiply a b)
        have t2 := rationalEq_multiply_congr (rationalEq_refl A)
          (rationalEq_symm (rationalEq_multiply_assoc (Γ := Δ) B a b))
        have t3 := rationalEq_multiply_congr (rationalEq_refl A)
          (rationalEq_multiply_congr (rationalEq_multiply_comm (Γ := Δ) B a) (rationalEq_refl b))
        have t4 := rationalEq_multiply_congr (rationalEq_refl A)
          (rationalEq_multiply_assoc (Γ := Δ) a B b)
        have t5 := rationalEq_symm (rationalEq_multiply_assoc (Γ := Δ) A a (multiply B b))
        exact rationalEq_trans t1 (rationalEq_trans t2 (rationalEq_trans t3 (rationalEq_trans t4 t5)))
      have e4 := rationalEq_multiply_congr
        (rationalEq_symm (rationalEq_of_eq (ratProd_succ (Γ := Δ) f j x₁)))
        (rationalEq_symm (rationalEq_of_eq (ratProd_succ (Γ := Δ) g j x₁)))
      exact rationalEq_trans e1 (rationalEq_trans e2 (rationalEq_trans e3 (rationalEq_trans (rearr _ _ _ _) e4)))
  simpa only [P, subst_rationalEq, subst_ratProd, subst_multiply, Syn.subst_var,
    Syn.inst_zero, Syn.subst_inst_shift] using hall.allE N

def constBody (c : PTm 1) : PTm 2 := Syn.subst ![var 1] c

@[simp] theorem inst2_constBody (c : PTm 1) (k x : PTm n) :
    inst2 (constBody c) k x = inst1 c x := by
  simp only [inst2, constBody, inst1, Syn.subst_subst]
  congr 1; funext i; fin_cases i; rfl

theorem ratProd_const (c : PTm 1) (N x : PTm n) :
    Γ ⊢[PRAAx] rationalEq (ratProd (constBody c) N x) (power (inst1 c x) N) := by
  let P : Fm PTm (n + 1) :=
    rationalEq (ratProd (constBody c) (var 0) (Syn.shift x))
      (power (inst1 c (Syn.shift x)) (var 0))
  have hall : Γ ⊢[PRAAx] Fm.all P := by
    ipra_qfind (trivial) [P, subst_rationalEq, subst_ratProd, subst_power, subst_inst1]
    · exact rationalEq_trans (rationalEq_of_eq (ratProd_zero (Γ := Γ) (constBody c) x))
        (rationalEq_symm (rationalEq_of_eq (power_zero (Γ := Γ) (inst1 c x))))
    · let x₁ := Syn.shift x
      let j : PTm (n + 1) := var 0
      let Δ := P :: Γ.map Fm.shift
      have e1 := rationalEq_of_eq (ratProd_succ (Γ := Δ) (constBody c) j x₁)
      have e2 : Δ ⊢[PRAAx] rationalEq (multiply (ratProd (constBody c) j x₁) (inst2 (constBody c) j x₁))
          (multiply (power (inst1 c x₁) j) (inst1 c x₁)) := by
        rw [inst2_constBody]
        exact rationalEq_multiply_congr (Prf.hyp0 : Δ ⊢[PRAAx] _) (rationalEq_refl (inst1 c x₁))
      have e3 := rationalEq_symm (rationalEq_of_eq (power_succ (Γ := Δ) (inst1 c x₁) j))
      exact rationalEq_trans e1 (rationalEq_trans e2 e3)
  simpa only [P, subst_rationalEq, subst_ratProd, subst_power, subst_inst1, Syn.subst_var,
    Syn.inst_zero, Syn.subst_inst_shift] using hall.allE N

/-! ### Signed Prime Valuation Sum of a Rational Finite Product -/

private def valPosBody (f : PTm 2) : PTm 2 :=
  (value (fstT (var 1)) (inst2 f (var 0) (sndT (var 1)))).pos

private def valNegBody (f : PTm 2) : PTm 2 :=
  (value (fstT (var 1)) (inst2 f (var 0) (sndT (var 1)))).neg

private theorem inst2_valPosBody (f : PTm 2) (k p x : PTm n) :
    Γ ⊢[PRAAx] inst2 (valPosBody f) k (pairT p x) ≐ (value p (inst2 f k x)).pos := by
  have hsub : inst2 (valPosBody f) k (pairT p x) =
      (value (fstT (pairT p x)) (inst2 f k (sndT (pairT p x)))).pos := by
    change Syn.subst ![k, pairT p x]
      (value (fstT (var 1)) (inst2 f (var 0) (sndT (var 1)))).pos = _
    have hs := subst_value ![k, pairT p x] (fstT (var 1)) (inst2 f (var 0) (sndT (var 1)))
    have hp := congrArg ZT.pos hs
    simpa only [ZT.subst, subst_fstT, subst_inst2, subst_sndT, Syn.subst_var,
      Matrix.cons_val_zero, Matrix.cons_val_one] using hp
  rw [hsub]
  let t : PTm 2 := (value (var 0) (var 1)).pos
  have hc := Prf.eqCongr (Γ := Γ) t (σ := ![fstT (pairT p x), inst2 f k (sndT (pairT p x))])
    (σ' := ![p, inst2 f k x]) (fun j => by
      fin_cases j
      · exact fst_pair p x
      · exact congrInst2 f (.eqRefl k) (snd_pair p x))
  have hs1 : Syn.subst ![fstT (pairT p x), inst2 f k (sndT (pairT p x))] t =
      (value (fstT (pairT p x)) (inst2 f k (sndT (pairT p x)))).pos := by
    have hs := subst_value ![fstT (pairT p x), inst2 f k (sndT (pairT p x))] (var 0) (var 1)
    have hp := congrArg ZT.pos hs
    simpa only [ZT.subst, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one] using hp
  have hs2 : Syn.subst ![p, inst2 f k x] t = (value p (inst2 f k x)).pos := by
    have hs := subst_value ![p, inst2 f k x] (var 0) (var 1)
    have hp := congrArg ZT.pos hs
    simpa only [ZT.subst, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one] using hp
  rwa [hs1, hs2] at hc

private theorem inst2_valNegBody (f : PTm 2) (k p x : PTm n) :
    Γ ⊢[PRAAx] inst2 (valNegBody f) k (pairT p x) ≐ (value p (inst2 f k x)).neg := by
  have hsub : inst2 (valNegBody f) k (pairT p x) =
      (value (fstT (pairT p x)) (inst2 f k (sndT (pairT p x)))).neg := by
    change Syn.subst ![k, pairT p x]
      (value (fstT (var 1)) (inst2 f (var 0) (sndT (var 1)))).neg = _
    have hs := subst_value ![k, pairT p x] (fstT (var 1)) (inst2 f (var 0) (sndT (var 1)))
    have hn := congrArg ZT.neg hs
    simpa only [ZT.subst, subst_fstT, subst_inst2, subst_sndT, Syn.subst_var,
      Matrix.cons_val_zero, Matrix.cons_val_one] using hn
  rw [hsub]
  let t : PTm 2 := (value (var 0) (var 1)).neg
  have hc := Prf.eqCongr (Γ := Γ) t (σ := ![fstT (pairT p x), inst2 f k (sndT (pairT p x))])
    (σ' := ![p, inst2 f k x]) (fun j => by
      fin_cases j
      · exact fst_pair p x
      · exact congrInst2 f (.eqRefl k) (snd_pair p x))
  have hs1 : Syn.subst ![fstT (pairT p x), inst2 f k (sndT (pairT p x))] t =
      (value (fstT (pairT p x)) (inst2 f k (sndT (pairT p x)))).neg := by
    have hs := subst_value ![fstT (pairT p x), inst2 f k (sndT (pairT p x))] (var 0) (var 1)
    have hn := congrArg ZT.neg hs
    simpa only [ZT.subst, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one] using hn
  have hs2 : Syn.subst ![p, inst2 f k x] t = (value p (inst2 f k x)).neg := by
    have hs := subst_value ![p, inst2 f k x] (var 0) (var 1)
    have hn := congrArg ZT.neg hs
    simpa only [ZT.subst, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one] using hn
  rwa [hs1, hs2] at hc

/-- Signed finite sum `∑_{k < N} v_p(f(k, x))` represented as a `ZT n` pair of PRA finite sums. -/
def valSum (f : PTm 2) (p N x : PTm n) : ZT n :=
  ⟨ap2 (sumF (valPosBody f)) N (pairT p x), ap2 (sumF (valNegBody f)) N (pairT p x)⟩

@[simp] theorem subst_valSum {m : ℕ} (σ : Fin n → PTm m) (f : PTm 2) (p N x : PTm n) :
    ZT.subst σ (valSum f p N x) = valSum f (Syn.subst σ p) (Syn.subst σ N) (Syn.subst σ x) := by
  change (⟨Syn.subst σ (ap2 (sumF (valPosBody f)) N (pairT p x)),
    Syn.subst σ (ap2 (sumF (valNegBody f)) N (pairT p x))⟩ : ZT m) = _
  simp only [subst_ap2, subst_pairT]; rfl

theorem valSum_zero (f : PTm 2) (p x : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (valSum f p zero x) (ZT.ofNat zero) := by
  have hp0 := sum_zero (Γ := Γ) (valPosBody f) (pairT p x)
  have hn0 := sum_zero (Γ := Γ) (valNegBody f) (pairT p x)
  exact ZT.derive (by
    simp only [ZT.toZ, valSum, ZT.ofNat, natEq hp0, natEq hn0, Q.mk_zero, map_zero, sub_self])

theorem valSum_succ (f : PTm 2) (p k x : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (valSum f p (succ k) x) (valSum f p k x + value p (inst2 f k x)) := by
  have hp := (sum_succ' (Γ := Γ) (valPosBody f) k (pairT p x)).eqTrans
    (congrAdd (.eqRefl _) (inst2_valPosBody f k p x))
  have hn := (sum_succ' (Γ := Γ) (valNegBody f) k (pairT p x)).eqTrans
    (congrAdd (.eqRefl _) (inst2_valNegBody f k p x))
  exact ZT.derive (by
    rw [ZT.toZ_add]
    simp only [ZT.toZ, valSum, natEq hp, natEq hn, Q.mk_add, map_add]
    ring)

theorem valSum_congr_bounded (f g : PTm 2) (p N x y : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      ZT.eq (value (Syn.shift p) (inst2 f (var 0) (Syn.shift x)))
        (value (Syn.shift p) (inst2 g (var 0) (Syn.shift y))))) :
    Γ ⊢[PRAAx] ZT.eq (valSum f p N x) (valSum g p N y) := by
  let P : Fm PTm (n + 1) :=
    le (var 0) (Syn.shift N) ⟶ ZT.eq (valSum f (Syn.shift p) (var 0) (Syn.shift x))
      (valSum g (Syn.shift p) (var 0) (Syn.shift y))
  have hqf : P.QF := ⟨trivial, trivial⟩
  have hall : Γ ⊢[PRAAx] Fm.all P := by
    ipra_qfind (hqf) [P, Fm.subst_imp, subst_le, ZT.subst_eq, subst_valSum]
    · refine .impI ?_
      have z1 := ZT.toZ_eq (valSum_zero (Γ := le zero N :: Γ) f p x)
      have z2 := ZT.toZ_eq (valSum_zero (Γ := le zero N :: Γ) g p y)
      exact ZT.derive (z1.trans z2.symm)
    · refine .impI ?_
      let p₁ := Syn.shift p
      let N₁ := Syn.shift N
      let x₁ := Syn.shift x
      let y₁ := Syn.shift y
      let j : PTm (n + 1) := var 0
      let Δ := le (succ j) N₁ :: P :: Γ.map Fm.shift
      have hlt : Δ ⊢[PRAAx] lt j N₁ := Prf.hyp0
      have hih : Δ ⊢[PRAAx] ZT.eq (valSum f p₁ j x₁) (valSum g p₁ j y₁) :=
        Prf.impE (Prf.hyp1 : Δ ⊢[PRAAx] _) (le_of_lt hlt)
      have hstep : Δ ⊢[PRAAx] ZT.eq (value p₁ (inst2 f j x₁)) (value p₁ (inst2 g j y₁)) := by
        have ha : Δ ⊢[PRAAx] _ := h.shift.wk.wk.allE j
        simp only [Fm.shift, Fm.subst_all, Fm.subst_imp, subst_lt, ZT.subst_eq, subst_value,
          subst_inst2, Syn.subst_var, up_var_zero, subst_up_shift'', Syn.inst_zero,
          Syn.subst_inst_shift] at ha
        exact ha.impE hlt
      exact ZT.derive (by
        rw [ZT.toZ_eq (valSum_succ f p₁ j x₁), ZT.toZ_eq (valSum_succ g p₁ j y₁),
          ZT.toZ_add, ZT.toZ_add, ZT.toZ_eq hih, ZT.toZ_eq hstep])
  have hAt := hall.allE N
  simp only [P, Fm.subst_imp, subst_le, ZT.subst_eq, subst_valSum, Syn.subst_var,
    Syn.inst_zero, Syn.subst_inst_shift] at hAt
  exact hAt.impE (le_refl N)

/-- Exact prime-valuation additivity for a nonzero rational finite product `ratProd f N x`. -/
theorem value_ratProd (f : PTm 2) (p N x : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (hnz : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      nonzero (inst2 f (var 0) (Syn.shift x)))) :
    Γ ⊢[PRAAx] nonzero (ratProd f N x) ⋏ ZT.eq (value p (ratProd f N x)) (valSum f p N x) := by
  let P : Fm PTm (n + 1) :=
    le (var 0) (Syn.shift N) ⟶
      (nonzero (ratProd f (var 0) (Syn.shift x)) ⋏
        ZT.eq (value (Syn.shift p) (ratProd f (var 0) (Syn.shift x)))
          (valSum f (Syn.shift p) (var 0) (Syn.shift x)))
  have hqf : P.QF := ⟨trivial, ⟨trivial, trivial⟩⟩
  have hall : Γ ⊢[PRAAx] Fm.all P := by
    ipra_qfind (hqf) [P, Fm.subst_imp, Fm.subst_and, subst_le, subst_nonzero, subst_ratProd,
      ZT.subst_eq, subst_value, subst_valSum]
    · refine .impI ?_
      have h1 := scalarOne_value (Γ := le zero N :: Γ) p hp.wk
      have e := ratProd_zero (Γ := le zero N :: Γ) f x
      have hz := valSum_zero (Γ := le zero N :: Γ) f p x
      refine .andI (nonzero_of_code_eq e h1.andE₁) (ZT.derive ?_)
      rw [ZT.toZ_eq (value_of_code_eq (p := p) e), ZT.toZ_eq h1.andE₂, ← ZT.toZ_eq hz]
    · refine .impI ?_
      let p₁ := Syn.shift p
      let N₁ := Syn.shift N
      let x₁ := Syn.shift x
      let j : PTm (n + 1) := var 0
      let Δ := le (succ j) N₁ :: P :: Γ.map Fm.shift
      have hp₁ : Δ ⊢[PRAAx] prime p₁ := by
        simpa only [Δ, p₁, Fm.shift, subst_prime, Syn.shift] using hp.shift.wk.wk
      have hlt : Δ ⊢[PRAAx] lt j N₁ := Prf.hyp0
      have ih := Prf.impE (Prf.hyp1 : Δ ⊢[PRAAx] _) (le_of_lt hlt)
      have hfnz : Δ ⊢[PRAAx] nonzero (inst2 f j x₁) := by
        have ha : Δ ⊢[PRAAx] _ := hnz.shift.wk.wk.allE j
        simp only [Fm.shift, Fm.subst_all, Fm.subst_imp, subst_lt, subst_nonzero, subst_inst2,
          Syn.subst_var, up_var_zero, subst_up_shift'', Syn.inst_zero,
          Syn.subst_inst_shift] at ha
        exact ha.impE hlt
      have hm := value_multiply p₁ (ratProd f j x₁) (inst2 f j x₁) hp₁ ih.andE₁ hfnz
      have e := ratProd_succ (Γ := Δ) f j x₁
      refine .andI (nonzero_of_code_eq e hm.andE₁) (ZT.derive ?_)
      rw [ZT.toZ_eq (value_of_code_eq (p := p₁) e), ZT.toZ_eq hm.andE₂, ZT.toZ_add,
        ZT.toZ_eq ih.andE₂, ← ZT.toZ_add, ← ZT.toZ_eq (valSum_succ f p₁ j x₁)]
  have hAt := hall.allE N
  simp only [P, Fm.subst_imp, subst_le, Fm.subst_and, subst_nonzero, subst_ratProd, ZT.subst_eq,
    subst_value, subst_valSum, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] at hAt
  exact hAt.impE (le_refl N)

theorem nonzero_ratProd (f : PTm 2) (N x : PTm n)
    (hnz : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      nonzero (inst2 f (var 0) (Syn.shift x)))) :
    Γ ⊢[PRAAx] nonzero (ratProd f N x) :=
  (value_ratProd f two N x prime_two hnz).andE₁

/-! ### Square Matrix Finite Products `matProd` -/

/-- Primitive-recursive left-fold square matrix product `A(N-1, x) · ⋯ · A(0, x)` of size `d(x) × d(x)`. -/
def matProdF (A : PTm 2) (d : PTm 1) : PR 2 :=
  rec2 (identityMat d)
    (matMul (inst2 A (var 0) (var 2)) (var 1) (inst1 d (var 2)) (inst1 d (var 2)) (inst1 d (var 2)))

def matProd (A : PTm 2) (d : PTm 1) (N x : PTm n) : PTm n :=
  ap2 (matProdF A d) N x

ipra_subst matProd

theorem matProd_zero (A : PTm 2) (d : PTm 1) (x : PTm n) :
    Γ ⊢[PRAAx] matProd A d zero x ≐ identityMat (inst1 d x) := by
  simpa only [matProd, matProdF, subst_identityMat, inst1] using
    rec2_zero (Γ := Γ) (identityMat d)
      (matMul (inst2 A (var 0) (var 2)) (var 1) (inst1 d (var 2)) (inst1 d (var 2)) (inst1 d (var 2))) x

theorem matProd_succ (A : PTm 2) (d : PTm 1) (k x : PTm n) :
    Γ ⊢[PRAAx] matProd A d (succ k) x ≐
      matMul (inst2 A k x) (matProd A d k x) (inst1 d x) (inst1 d x) (inst1 d x) := by
  simpa only [matProd, matProdF, subst_matMul, subst_inst2, subst_inst1, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] using
    rec2_succ (Γ := Γ) (identityMat d)
      (matMul (inst2 A (var 0) (var 2)) (var 1) (inst1 d (var 2)) (inst1 d (var 2)) (inst1 d (var 2))) k x

theorem matProd_congr_bounded (A B : PTm 2) (d₁ d₂ : PTm 1) (N x y : PTm n)
    (hd : Γ ⊢[PRAAx] inst1 d₁ x ≐ inst1 d₂ y)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      matEq (inst2 A (var 0) (Syn.shift x)) (inst2 B (var 0) (Syn.shift y))
        (inst1 d₁ (Syn.shift x)) (inst1 d₁ (Syn.shift x)))) :
    Γ ⊢[PRAAx] matEq (matProd A d₁ N x) (matProd B d₂ N y) (inst1 d₁ x) (inst1 d₁ x) := by
  let x₁ := Syn.shift x
  let y₁ := Syn.shift y
  let A_t : PTm (n + 1) := matProd A d₁ (var 0) x₁
  let B_t : PTm (n + 1) := matProd B d₂ (var 0) y₁
  let M_t : PTm (n + 1) := inst1 d₁ x₁
  refine binduct_upto_matEq N A_t B_t M_t M_t ?_ ?_ ?_
  · simp only [A_t, B_t, M_t, x₁, y₁, subst_matEq, subst_matProd, subst_inst1, Syn.subst_var,
      Syn.inst_zero, Syn.subst_inst_shift]
  · simp only [A_t, B_t, M_t, x₁, y₁, subst_matEq, subst_matProd, subst_inst1, Syn.subst_var,
      Syn.inst_zero, Syn.subst_inst_shift]
    have eL := matProd_zero (Γ := Γ) A d₁ x
    have hid := Prf.eqCongr (Γ := Γ) (Ax := PRAAx) (identityMat (var 0) : PTm 1)
      (σ := ![inst1 d₁ x]) (σ' := ![inst1 d₂ y]) (fun j => by fin_cases j; exact hd)
    simp only [subst_identityMat, Syn.subst_var, Matrix.cons_val_zero] at hid
    exact matEq_of_eq (eL.eqTrans (hid.eqTrans (matProd_zero (Γ := Γ) B d₂ y).eqSymm))
  · simp only [A_t, B_t, M_t, x₁, y₁, subst_matEq, subst_matProd, subst_inst1, Syn.subst_var,
      Syn.repl_zero, subst_repl_shift]
    let j : PTm (n + 1) := var 0
    let Δ := lt j (Syn.shift N) ::
      matEq (matProd A d₁ j x₁) (matProd B d₂ j y₁) (inst1 d₁ x₁) (inst1 d₁ x₁) :: Γ.map Fm.shift
    have hj : Δ ⊢[PRAAx] lt j (Syn.shift N) := Prf.hyp0
    have hih : Δ ⊢[PRAAx] matEq (matProd A d₁ j x₁) (matProd B d₂ j y₁) (inst1 d₁ x₁) (inst1 d₁ x₁) := Prf.hyp1
    have hstep : Δ ⊢[PRAAx] matEq (inst2 A j x₁) (inst2 B j y₁) (inst1 d₁ x₁) (inst1 d₁ x₁) := by
      have ha : Δ ⊢[PRAAx] _ := h.shift.wk.wk.allE j
      simp only [Fm.shift, Fm.subst_all, Fm.subst_imp, subst_lt, subst_matEq, subst_inst2,
        subst_inst1, Syn.subst_var, up_var_zero, subst_up_shift'', Syn.inst_zero,
        Syn.subst_inst_shift] at ha
      exact ha.impE hj
    have hd₁ : Δ ⊢[PRAAx] inst1 d₁ x₁ ≐ inst1 d₂ y₁ := by
      simpa only [Δ, x₁, y₁, Fm.shift, Fm.subst_eq, subst_inst1, Syn.shift] using hd.shift.wk.wk
    have pL : Δ ⊢[PRAAx] _ := matEq_of_eq (matProd_succ (Γ := Δ) A d₁ j x₁) (M := inst1 d₁ x₁) (N := inst1 d₁ x₁)
    have pM := matMul_congr_matEq hstep hih
    have hm := congrMatMul (.eqRefl (inst2 B j y₁)) (.eqRefl (matProd B d₂ j y₁)) hd₁ hd₁ hd₁
    have pR : Δ ⊢[PRAAx] _ := matEq_trans (matEq_of_eq hm (M := inst1 d₁ x₁) (N := inst1 d₁ x₁))
      (matEq_of_eq (matProd_succ (Γ := Δ) B d₂ j y₁).eqSymm (M := inst1 d₁ x₁) (N := inst1 d₁ x₁))
    exact matEq_trans pL (matEq_trans pM pR)

theorem matProd_shift (A : PTm 2) (d : PTm 1) (N x : PTm n) :
    Γ ⊢[PRAAx] matEq (matProd A d (succ N) x)
      (matMul (matProd (shiftBody A) d N x) (inst2 A zero x) (inst1 d x) (inst1 d x) (inst1 d x))
      (inst1 d x) (inst1 d x) := by
  let x₁ := Syn.shift x
  let d₁ := inst1 d x₁
  let LHS : PTm (n + 1) := matProd A d (succ (var 0)) x₁
  let RHS : PTm (n + 1) := matMul (matProd (shiftBody A) d (var 0) x₁) (inst2 A zero x₁) d₁ d₁ d₁
  refine binduct_matEq N LHS RHS d₁ d₁ ?_ ?_ ?_
  · simp only [LHS, RHS, d₁, x₁, subst_matEq, subst_matProd, subst_matMul, subst_inst2, subst_inst1,
      PTm.subst_succ, PTm.subst_zero, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift]
  · simp only [LHS, RHS, d₁, x₁, subst_matEq, subst_matProd, subst_matMul, subst_inst2, subst_inst1,
      PTm.subst_succ, PTm.subst_zero, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift]
    have p1 : Γ ⊢[PRAAx] _ := matEq_of_eq (matProd_succ (Γ := Γ) A d zero x) (M := inst1 d x) (N := inst1 d x)
    have p2 : Γ ⊢[PRAAx] _ := matMul_congr_right (inst2 A zero x) (inst1 d x) (inst1 d x) (inst1 d x)
      (matEq_of_eq (matProd_zero (Γ := Γ) A d x))
    have p3 : Γ ⊢[PRAAx] _ := matMul_id_right (inst2 A zero x) (inst1 d x) (inst1 d x)
    have q1 : Γ ⊢[PRAAx] _ := matEq_symm (matMul_congr_left (inst2 A zero x) (inst1 d x) (inst1 d x) (inst1 d x)
      (matEq_of_eq (matProd_zero (Γ := Γ) (shiftBody A) d x)))
    have q2 : Γ ⊢[PRAAx] _ := matEq_symm (matMul_id_left (inst2 A zero x) (inst1 d x) (inst1 d x))
    exact matEq_trans p1 (matEq_trans p2 (matEq_trans p3 (matEq_trans q2 q1)))
  · simp only [LHS, RHS, d₁, x₁, subst_matEq, subst_matProd, subst_matMul, subst_inst2, subst_inst1,
      PTm.subst_succ, PTm.subst_zero, Syn.subst_var, Syn.repl_zero, subst_repl_shift]
    let j : PTm (n + 1) := var 0
    let dx : PTm (n + 1) := inst1 d x₁
    let Δ := matEq (matProd A d (succ j) x₁)
      (matMul (matProd (shiftBody A) d j x₁) (inst2 A zero x₁) dx dx dx) dx dx :: Γ.map Fm.shift
    have hih : Δ ⊢[PRAAx] matEq (matProd A d (succ j) x₁)
        (matMul (matProd (shiftBody A) d j x₁) (inst2 A zero x₁) dx dx dx) dx dx := Prf.hyp0
    have s1 : Δ ⊢[PRAAx] _ := matEq_of_eq (matProd_succ (Γ := Δ) A d (succ j) x₁) (M := dx) (N := dx)
    have eq_A : Δ ⊢[PRAAx] matEq (inst2 A (succ j) x₁) (inst2 (shiftBody A) j x₁) dx dx := by
      rw [inst2_shiftBody]
      exact matEq_refl _ dx dx
    have s2 : Δ ⊢[PRAAx] _ := matMul_congr_matEq eq_A hih
    have s3 : Δ ⊢[PRAAx] _ := matEq_symm (matMul_assoc (inst2 (shiftBody A) j x₁)
      (matProd (shiftBody A) d j x₁) (inst2 A zero x₁) dx dx dx dx)
    have s4 : Δ ⊢[PRAAx] _ := matMul_congr_left (inst2 A zero x₁) dx dx dx
      (matEq_symm (matEq_of_eq (matProd_succ (Γ := Δ) (shiftBody A) d j x₁) (M := dx) (N := dx)))
    exact matEq_trans s1 (matEq_trans s2 (matEq_trans s3 s4))

/-- Scalar body `(k, x) ↦ det(A(k, x), d(x))`. -/
def detBody (A : PTm 2) (d : PTm 1) : PTm 2 :=
  determinant A (inst1 d (var 1))

@[simp] theorem subst_detBody {m : ℕ} (σ : Fin 2 → PTm m) (A : PTm 2) (d : PTm 1) :
    Syn.subst σ (detBody A d) = determinant (Syn.subst σ A) (inst1 d (Syn.subst σ (var 1))) := by
  simp only [detBody, subst_determinant, subst_inst1]

theorem inst2_detBody (A : PTm 2) (d : PTm 1) (k x : PTm n) :
    inst2 (detBody A d) k x = determinant (inst2 A k x) (inst1 d x) := by
  simp only [inst2, subst_detBody, Syn.subst_var, Matrix.cons_val_one, Matrix.cons_val_zero]

theorem determinant_matProd (A : PTm 2) (d : PTm 1) (N x : PTm n) :
    Γ ⊢[PRAAx] rationalEq (determinant (matProd A d N x) (inst1 d x))
      (ratProd (detBody A d) N x) := by
  let P : Fm PTm (n + 1) :=
    rationalEq (determinant (matProd A d (var 0) (Syn.shift x)) (inst1 d (Syn.shift x)))
      (ratProd (detBody A d) (var 0) (Syn.shift x))
  have hall : Γ ⊢[PRAAx] Fm.all P := by
    ipra_qfind (trivial) [P, subst_rationalEq, subst_determinant, subst_matProd, subst_inst1, subst_ratProd]
    · have dL := determinant_congr_matEq _ _ (inst1 d x) (matEq_of_eq (matProd_zero (Γ := Γ) A d x))
      have dId := determinant_identityMat (Γ := Γ) (inst1 d x)
      have dR := rationalEq_symm (rationalEq_of_eq (ratProd_zero (Γ := Γ) (detBody A d) x))
      exact rationalEq_trans dL (rationalEq_trans dId dR)
    · let x₁ := Syn.shift x
      let j : PTm (n + 1) := var 0
      let Δ := P :: Γ.map Fm.shift
      have hih : Δ ⊢[PRAAx] rationalEq (determinant (matProd A d j x₁) (inst1 d x₁))
          (ratProd (detBody A d) j x₁) := Prf.hyp0
      have d1 := determinant_congr_matEq _ _ (inst1 d x₁)
        (matEq_of_eq (matProd_succ (Γ := Δ) A d j x₁))
      have d2 := determinant_matMul (Γ := Δ) (inst2 A j x₁) (matProd A d j x₁) (inst1 d x₁)
      have d3 := rationalEq_multiply_congr (rationalEq_refl (determinant (inst2 A j x₁) (inst1 d x₁))) hih
      have d4 := rationalEq_multiply_comm (Γ := Δ) (determinant (inst2 A j x₁) (inst1 d x₁))
        (ratProd (detBody A d) j x₁)
      have d5 : Δ ⊢[PRAAx] rationalEq
          (multiply (ratProd (detBody A d) j x₁) (determinant (inst2 A j x₁) (inst1 d x₁)))
          (multiply (ratProd (detBody A d) j x₁) (inst2 (detBody A d) j x₁)) := by
        rw [inst2_detBody]; exact rationalEq_refl _
      have d6 := rationalEq_symm (rationalEq_of_eq (ratProd_succ (Γ := Δ) (detBody A d) j x₁))
      exact rationalEq_trans d1 (rationalEq_trans d2 (rationalEq_trans d3 (rationalEq_trans d4 (rationalEq_trans d5 d6))))
  simpa only [P, subst_rationalEq, subst_determinant, subst_matProd, subst_inst1,
    subst_ratProd, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using hall.allE N

theorem val_determinant_matProd (A : PTm 2) (d : PTm 1) (p N x : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (hnz : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      nonzero (determinant (inst2 A (var 0) (Syn.shift x)) (inst1 d (Syn.shift x))))) :
    Γ ⊢[PRAAx] nonzero (determinant (matProd A d N x) (inst1 d x)) ⋏
      ZT.eq (value p (determinant (matProd A d N x) (inst1 d x)))
        (valSum (detBody A d) p N x) := by
  have hnz' : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      nonzero (inst2 (detBody A d) (var 0) (Syn.shift x))) := by
    refine .allI (.impI ?_)
    let Δ := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift
    have ha : Δ ⊢[PRAAx] _ := hnz.shift.wk.allE (var 0)
    simp only [Fm.shift, Fm.subst_all, Fm.subst_imp, subst_lt, subst_nonzero, subst_determinant,
      subst_inst2, subst_inst1, Syn.subst_var, up_var_zero, subst_up_shift'',
      Syn.inst_zero, Syn.subst_inst_shift] at ha
    simpa only [Δ, Syn.shift, inst2_detBody] using ha.impE Prf.hyp0
  have hvp := value_ratProd (detBody A d) p N x hp hnz'
  have hc := congr_value p (determinant (matProd A d N x) (inst1 d x))
    (ratProd (detBody A d) N x) hp hvp.andE₁ (determinant_matProd A d N x)
  exact .andI hc.andE₁ (ZT.derive ((ZT.toZ_eq hc.andE₂).trans (ZT.toZ_eq hvp.andE₂)))

/-- Intertwining a rectangular matrix `E : d₁ × d₂` through finite products of square operators:
if `A(t) E = E B(t)` for all `t < N`, then `(∏ A) E = E (∏ B)`. -/
theorem matProd_intertwine_rect (A B : PTm 2) (d₁ d₂ : PTm 1) (E N x : PTm n)
    (hstep : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      matEq (matMul (inst2 A (var 0) (Syn.shift x)) (Syn.shift E)
          (inst1 d₁ (Syn.shift x)) (inst1 d₁ (Syn.shift x)) (inst1 d₂ (Syn.shift x)))
        (matMul (Syn.shift E) (inst2 B (var 0) (Syn.shift x))
          (inst1 d₁ (Syn.shift x)) (inst1 d₂ (Syn.shift x)) (inst1 d₂ (Syn.shift x)))
        (inst1 d₁ (Syn.shift x)) (inst1 d₂ (Syn.shift x)))) :
    Γ ⊢[PRAAx] matEq
      (matMul (matProd A d₁ N x) E (inst1 d₁ x) (inst1 d₁ x) (inst1 d₂ x))
      (matMul E (matProd B d₂ N x) (inst1 d₁ x) (inst1 d₂ x) (inst1 d₂ x))
      (inst1 d₁ x) (inst1 d₂ x) := by
  let x₁ := Syn.shift x
  let E₁ := Syn.shift E
  let dx₁ := inst1 d₁ x₁
  let dx₂ := inst1 d₂ x₁
  let LHS : PTm (n + 1) := matMul (matProd A d₁ (var 0) x₁) E₁ dx₁ dx₁ dx₂
  let RHS : PTm (n + 1) := matMul E₁ (matProd B d₂ (var 0) x₁) dx₁ dx₂ dx₂
  refine binduct_upto_matEq N LHS RHS dx₁ dx₂ ?_ ?_ ?_
  · simp only [LHS, RHS, dx₁, dx₂, x₁, E₁, subst_matEq, subst_matMul, subst_matProd, subst_inst1,
      Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift]
  · simp only [LHS, RHS, dx₁, dx₂, x₁, E₁, subst_matEq, subst_matMul, subst_matProd, subst_inst1,
      Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift]
    have pL : Γ ⊢[PRAAx] _ := matEq_trans (matMul_congr_left E (inst1 d₁ x) (inst1 d₁ x) (inst1 d₂ x)
        (matEq_of_eq (matProd_zero (Γ := Γ) A d₁ x)))
      (matMul_id_left E (inst1 d₁ x) (inst1 d₂ x))
    have pR : Γ ⊢[PRAAx] _ := matEq_trans (matMul_congr_right E (inst1 d₁ x) (inst1 d₂ x) (inst1 d₂ x)
        (matEq_of_eq (matProd_zero (Γ := Γ) B d₂ x)))
      (matMul_id_right E (inst1 d₁ x) (inst1 d₂ x))
    exact matEq_trans pL (matEq_symm pR)
  · simp only [LHS, RHS, dx₁, dx₂, x₁, E₁, subst_matEq, subst_matMul, subst_matProd, subst_inst1,
      Syn.subst_var, Syn.repl_zero, subst_repl_shift]
    let j : PTm (n + 1) := var 0
    let Δ := lt j (Syn.shift N) :: matEq (matMul (matProd A d₁ j x₁) E₁ dx₁ dx₁ dx₂)
      (matMul E₁ (matProd B d₂ j x₁) dx₁ dx₂ dx₂) dx₁ dx₂ :: Γ.map Fm.shift
    have hj : Δ ⊢[PRAAx] lt j (Syn.shift N) := Prf.hyp0
    have hih : Δ ⊢[PRAAx] matEq (matMul (matProd A d₁ j x₁) E₁ dx₁ dx₁ dx₂)
        (matMul E₁ (matProd B d₂ j x₁) dx₁ dx₂ dx₂) dx₁ dx₂ := Prf.hyp1
    have hst : Δ ⊢[PRAAx] matEq (matMul (inst2 A j x₁) E₁ dx₁ dx₁ dx₂)
        (matMul E₁ (inst2 B j x₁) dx₁ dx₂ dx₂) dx₁ dx₂ := by
      have ha : Δ ⊢[PRAAx] _ := hstep.shift.wk.wk.allE j
      simp only [Fm.shift, Fm.subst_all, Fm.subst_imp, subst_lt, subst_matEq, subst_matMul,
        subst_inst2, subst_inst1, Syn.subst_var, up_var_zero, subst_up_shift'',
        Syn.inst_zero, Syn.subst_inst_shift] at ha
      exact ha.impE hj
    have s1 : Δ ⊢[PRAAx] _ := matMul_congr_left E₁ dx₁ dx₁ dx₂
      (matEq_of_eq (matProd_succ (Γ := Δ) A d₁ j x₁))
    have s2 : Δ ⊢[PRAAx] _ := matMul_assoc (inst2 A j x₁) (matProd A d₁ j x₁) E₁ dx₁ dx₁ dx₁ dx₂
    have s3 : Δ ⊢[PRAAx] _ := matMul_congr_right (inst2 A j x₁) dx₁ dx₁ dx₂ hih
    have s4 : Δ ⊢[PRAAx] _ := matEq_symm (matMul_assoc (inst2 A j x₁) E₁ (matProd B d₂ j x₁) dx₁ dx₁ dx₂ dx₂)
    have s5 : Δ ⊢[PRAAx] _ := matMul_congr_left (matProd B d₂ j x₁) dx₁ dx₂ dx₂ hst
    have s6 : Δ ⊢[PRAAx] _ := matMul_assoc E₁ (inst2 B j x₁) (matProd B d₂ j x₁) dx₁ dx₂ dx₂ dx₂
    have s7 : Δ ⊢[PRAAx] _ := matMul_congr_right E₁ dx₁ dx₂ dx₂
      (matEq_symm (matEq_of_eq (matProd_succ (Γ := Δ) B d₂ j x₁)))
    exact matEq_trans s1 (matEq_trans s2 (matEq_trans s3 (matEq_trans s4
      (matEq_trans s5 (matEq_trans s6 s7)))))

/-! ## Section 1: Lift-Chain Triangle Structure, Chains, Products, and Axioms -/

/-- A closed PR-term description of a triangular lift-chain system parameterized by row `i = var 0`,
column `k = var 1`, and ambient parameter `x = var 2` (or `(i, x)` / `(x)`). -/
structure LiftTriangle where
  dim   : PTm 3   -- d(i, k, x)  : dimension at node (i, k)
  G     : PTm 3   -- G(i, k, x)  : metric matrix d(i,k) × d(i,k)
  L     : PTm 3   -- L(i, k, x)  : lift matrix d(i,k+1) × d(i,k)
  D     : PTm 3   -- D(i, k, x)  : descent matrix d(i+1,k) × d(i,k+1)
  Ladj  : PTm 3   -- L*(i, k, x) : adjoint partner d(i,k) × d(i,k+1)
  J     : PTm 2   -- J(i, x)     : base embedding d(i,0) × d₀(x)
  S     : PTm 2   -- S(i, x)     : stem operator d₀(x) × d₀(x)
  d₀    : PTm 1   -- d₀(x)       : base space dimension
  G₀    : PTm 1   -- G₀(x)       : base metric d₀(x) × d₀(x)
  lam   : PTm 3   -- λ(i, k, x)  : LHS commutation clearing scalar
  alpha : PTm 3   -- α(i, k, x)  : RHS commutation clearing scalar
  mu    : PTm 3   -- μ(i, k, x)  : LHS adjoint clearing scalar
  kappa : PTm 3   -- κ(i, k, x)  : RHS adjoint clearing scalar

namespace LiftTriangle

def dimAt   (T : LiftTriangle) (i k x : PTm n) : PTm n := inst3 T.dim i k x
def GAt     (T : LiftTriangle) (i k x : PTm n) : PTm n := inst3 T.G i k x
def LAt     (T : LiftTriangle) (i k x : PTm n) : PTm n := inst3 T.L i k x
def DAt     (T : LiftTriangle) (i k x : PTm n) : PTm n := inst3 T.D i k x
def LadjAt  (T : LiftTriangle) (i k x : PTm n) : PTm n := inst3 T.Ladj i k x
def JAt     (T : LiftTriangle) (i x : PTm n)   : PTm n := inst2 T.J i x
def SAt     (T : LiftTriangle) (i x : PTm n)   : PTm n := inst2 T.S i x
def d₀At    (T : LiftTriangle) (x : PTm n)     : PTm n := inst1 T.d₀ x
def G₀At    (T : LiftTriangle) (x : PTm n)     : PTm n := inst1 T.G₀ x
def lamAt   (T : LiftTriangle) (i k x : PTm n) : PTm n := inst3 T.lam i k x
def alphaAt (T : LiftTriangle) (i k x : PTm n) : PTm n := inst3 T.alpha i k x
def muAt    (T : LiftTriangle) (i k x : PTm n) : PTm n := inst3 T.mu i k x
def kappaAt (T : LiftTriangle) (i k x : PTm n) : PTm n := inst3 T.kappa i k x

@[simp] theorem subst_dimAt {m : ℕ} (σ : Fin n → PTm m) (T : LiftTriangle) (i k x : PTm n) :
    Syn.subst σ (T.dimAt i k x) = T.dimAt (Syn.subst σ i) (Syn.subst σ k) (Syn.subst σ x) :=
  subst_inst3 σ T.dim i k x
@[simp] theorem subst_GAt {m : ℕ} (σ : Fin n → PTm m) (T : LiftTriangle) (i k x : PTm n) :
    Syn.subst σ (T.GAt i k x) = T.GAt (Syn.subst σ i) (Syn.subst σ k) (Syn.subst σ x) :=
  subst_inst3 σ T.G i k x
@[simp] theorem subst_LAt {m : ℕ} (σ : Fin n → PTm m) (T : LiftTriangle) (i k x : PTm n) :
    Syn.subst σ (T.LAt i k x) = T.LAt (Syn.subst σ i) (Syn.subst σ k) (Syn.subst σ x) :=
  subst_inst3 σ T.L i k x
@[simp] theorem subst_DAt {m : ℕ} (σ : Fin n → PTm m) (T : LiftTriangle) (i k x : PTm n) :
    Syn.subst σ (T.DAt i k x) = T.DAt (Syn.subst σ i) (Syn.subst σ k) (Syn.subst σ x) :=
  subst_inst3 σ T.D i k x
@[simp] theorem subst_LadjAt {m : ℕ} (σ : Fin n → PTm m) (T : LiftTriangle) (i k x : PTm n) :
    Syn.subst σ (T.LadjAt i k x) = T.LadjAt (Syn.subst σ i) (Syn.subst σ k) (Syn.subst σ x) :=
  subst_inst3 σ T.Ladj i k x
@[simp] theorem subst_JAt {m : ℕ} (σ : Fin n → PTm m) (T : LiftTriangle) (i x : PTm n) :
    Syn.subst σ (T.JAt i x) = T.JAt (Syn.subst σ i) (Syn.subst σ x) :=
  subst_inst2 σ T.J i x
@[simp] theorem subst_SAt {m : ℕ} (σ : Fin n → PTm m) (T : LiftTriangle) (i x : PTm n) :
    Syn.subst σ (T.SAt i x) = T.SAt (Syn.subst σ i) (Syn.subst σ x) :=
  subst_inst2 σ T.S i x
@[simp] theorem subst_d₀At {m : ℕ} (σ : Fin n → PTm m) (T : LiftTriangle) (x : PTm n) :
    Syn.subst σ (T.d₀At x) = T.d₀At (Syn.subst σ x) :=
  subst_inst1 σ T.d₀ x
@[simp] theorem subst_G₀At {m : ℕ} (σ : Fin n → PTm m) (T : LiftTriangle) (x : PTm n) :
    Syn.subst σ (T.G₀At x) = T.G₀At (Syn.subst σ x) :=
  subst_inst1 σ T.G₀ x
@[simp] theorem subst_lamAt {m : ℕ} (σ : Fin n → PTm m) (T : LiftTriangle) (i k x : PTm n) :
    Syn.subst σ (T.lamAt i k x) = T.lamAt (Syn.subst σ i) (Syn.subst σ k) (Syn.subst σ x) :=
  subst_inst3 σ T.lam i k x
@[simp] theorem subst_alphaAt {m : ℕ} (σ : Fin n → PTm m) (T : LiftTriangle) (i k x : PTm n) :
    Syn.subst σ (T.alphaAt i k x) = T.alphaAt (Syn.subst σ i) (Syn.subst σ k) (Syn.subst σ x) :=
  subst_inst3 σ T.alpha i k x
@[simp] theorem subst_muAt {m : ℕ} (σ : Fin n → PTm m) (T : LiftTriangle) (i k x : PTm n) :
    Syn.subst σ (T.muAt i k x) = T.muAt (Syn.subst σ i) (Syn.subst σ k) (Syn.subst σ x) :=
  subst_inst3 σ T.mu i k x
@[simp] theorem subst_kappaAt {m : ℕ} (σ : Fin n → PTm m) (T : LiftTriangle) (i k x : PTm n) :
    Syn.subst σ (T.kappaAt i k x) = T.kappaAt (Syn.subst σ i) (Syn.subst σ k) (Syn.subst σ x) :=
  subst_inst3 σ T.kappa i k x

end LiftTriangle

/-- Primitive-recursive chain matrix `X(i, k, x) = L(i, k-1) ⋯ L(i, 0) : d(i, k) × d(i, 0)`. -/
def chainMatF (T : LiftTriangle) : PR 2 :=
  rec2
    (identityMat (T.dimAt (fstT (var 0)) zero (sndT (var 0))))
    (matMul (T.LAt (fstT (var 2)) (var 0) (sndT (var 2))) (var 1)
      (T.dimAt (fstT (var 2)) (succ (var 0)) (sndT (var 2)))
      (T.dimAt (fstT (var 2)) (var 0) (sndT (var 2)))
      (T.dimAt (fstT (var 2)) zero (sndT (var 2))))

def chainMat (T : LiftTriangle) (i k x : PTm n) : PTm n :=
  ap2 (chainMatF T) k (pairT i x)

ipra_subst chainMat

theorem chainMat_zero (T : LiftTriangle) (i x : PTm n) :
    Γ ⊢[PRAAx] chainMat T i zero x ≐ identityMat (T.dimAt i zero x) := by
  have h := rec2_zero (Γ := Γ)
    (identityMat (T.dimAt (fstT (var 0)) zero (sndT (var 0))))
    (matMul (T.LAt (fstT (var 2)) (var 0) (sndT (var 2))) (var 1)
      (T.dimAt (fstT (var 2)) (succ (var 0)) (sndT (var 2)))
      (T.dimAt (fstT (var 2)) (var 0) (sndT (var 2)))
      (T.dimAt (fstT (var 2)) zero (sndT (var 2)))) (pairT i x)
  simp only [subst_identityMat, LiftTriangle.subst_dimAt, subst_fstT, subst_sndT,
    PTm.subst_zero, Syn.subst_var, Matrix.cons_val_zero] at h
  have hId := Prf.eqCongr (Γ := Γ) (identityMat (T.dimAt (var 0) zero (var 1)) : PTm 2)
    (σ := ![fstT (pairT i x), sndT (pairT i x)]) (σ' := ![i, x])
    (fun j => by fin_cases j; exact fst_pair i x; exact snd_pair i x)
  simp only [subst_identityMat, LiftTriangle.subst_dimAt, PTm.subst_zero, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one] at hId
  exact h.eqTrans hId

theorem chainMat_succ (T : LiftTriangle) (i k x : PTm n) :
    Γ ⊢[PRAAx] chainMat T i (succ k) x ≐
      matMul (T.LAt i k x) (chainMat T i k x)
        (T.dimAt i (succ k) x) (T.dimAt i k x) (T.dimAt i zero x) := by
  have h := rec2_succ (Γ := Γ)
    (identityMat (T.dimAt (fstT (var 0)) zero (sndT (var 0))))
    (matMul (T.LAt (fstT (var 2)) (var 0) (sndT (var 2))) (var 1)
      (T.dimAt (fstT (var 2)) (succ (var 0)) (sndT (var 2)))
      (T.dimAt (fstT (var 2)) (var 0) (sndT (var 2)))
      (T.dimAt (fstT (var 2)) zero (sndT (var 2)))) k (pairT i x)
  simp only [subst_matMul, LiftTriangle.subst_LAt, LiftTriangle.subst_dimAt, subst_fstT,
    subst_sndT, PTm.subst_succ, PTm.subst_zero, Syn.subst_var, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h
  let body : PTm 4 := matMul (T.LAt (var 0) (var 1) (var 2)) (var 3)
    (T.dimAt (var 0) (succ (var 1)) (var 2))
    (T.dimAt (var 0) (var 1) (var 2))
    (T.dimAt (var 0) zero (var 2))
  have hC := Prf.eqCongr (Γ := Γ) body
    (σ := ![fstT (pairT i x), k, sndT (pairT i x), chainMat T i k x])
    (σ' := ![i, k, x, chainMat T i k x])
    (fun j => by
      fin_cases j
      · exact fst_pair i x
      · exact .eqRefl k
      · exact snd_pair i x
      · exact .eqRefl (chainMat T i k x))
  simp only [body, subst_matMul, LiftTriangle.subst_LAt, LiftTriangle.subst_dimAt,
    PTm.subst_succ, PTm.subst_zero, Syn.subst_var, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hC
  exact h.eqTrans hC

theorem chainMat_congr {T : LiftTriangle} {i i' k k' x x' : PTm n}
    (hi : Γ ⊢[PRAAx] i ≐ i') (hk : Γ ⊢[PRAAx] k ≐ k') (hx : Γ ⊢[PRAAx] x ≐ x') :
    Γ ⊢[PRAAx] chainMat T i k x ≐ chainMat T i' k' x' :=
  congrAp2 (chainMatF T) hk (congrPairT hi hx)

/-- Basis vector matrix `X(i, k) J(i) : d(i, k) × d₀`. -/
def nodeBasis (T : LiftTriangle) (i k x : PTm n) : PTm n :=
  matMul (chainMat T i k x) (T.JAt i x) (T.dimAt i k x) (T.dimAt i zero x) (T.d₀At x)

/-- Node Gram matrix `M(i, k) := (X(i, k) J(i))ᵀ G(i, k) (X(i, k) J(i)) : d₀ × d₀`. -/
def nodeGram (T : LiftTriangle) (i k x : PTm n) : PTm n :=
  metricGram (T.GAt i k x) (nodeBasis T i k x) (T.dimAt i k x) (T.d₀At x)

/-- Single-lift Gram matrix `M₁(i) := (L(i, 0) J(i))ᵀ G(i, 1) (L(i, 0) J(i)) : d₀ × d₀`. -/
def singleLiftGram (T : LiftTriangle) (i x : PTm n) : PTm n :=
  metricGram (T.GAt i one x)
    (matMul (T.LAt i zero x) (T.JAt i x) (T.dimAt i one x) (T.dimAt i zero x) (T.d₀At x))
    (T.dimAt i one x) (T.d₀At x)

ipra_subst nodeBasis [subst_matMul, PTm.subst_zero]
ipra_subst nodeGram [subst_metricGram, subst_nodeBasis]
ipra_subst singleLiftGram [subst_metricGram, subst_matMul, subst_one', PTm.subst_zero]

theorem nodeBasis_zero (T : LiftTriangle) (i x : PTm n) :
    Γ ⊢[PRAAx] matEq (nodeBasis T i zero x) (T.JAt i x) (T.dimAt i zero x) (T.d₀At x) := by
  have p1 : Γ ⊢[PRAAx] _ := matMul_congr_left (T.JAt i x) (T.dimAt i zero x) (T.dimAt i zero x) (T.d₀At x)
    (matEq_of_eq (chainMat_zero (Γ := Γ) T i x))
  exact matEq_trans p1 (matMul_id_left (T.JAt i x) (T.dimAt i zero x) (T.d₀At x))

theorem nodeGram_one_eq_singleLiftGram (T : LiftTriangle) (i x : PTm n) :
    Γ ⊢[PRAAx] matEq (nodeGram T i one x) (singleLiftGram T i x) (T.d₀At x) (T.d₀At x) := by
  have p1 : Γ ⊢[PRAAx] matEq (chainMat T i one x) (T.LAt i zero x)
      (T.dimAt i one x) (T.dimAt i zero x) :=
    matEq_trans (matEq_of_eq (chainMat_succ (Γ := Γ) T i zero x))
      (matEq_trans (matMul_congr_right (T.LAt i zero x) (T.dimAt i one x) (T.dimAt i zero x)
        (T.dimAt i zero x) (matEq_of_eq (chainMat_zero (Γ := Γ) T i x)))
        (matMul_id_right (T.LAt i zero x) (T.dimAt i one x) (T.dimAt i zero x)))
  have p2 : Γ ⊢[PRAAx] _ := matMul_congr_left (T.JAt i x) (T.dimAt i one x) (T.dimAt i zero x) (T.d₀At x) p1
  exact metricGram_congr_matEq (matEq_refl (T.GAt i one x) (T.dimAt i one x) (T.dimAt i one x)) p2

/-! ### Row and Triangle Scalar Products -/

private def rowBody (s : PTm 3) : PTm 2 :=
  inst3 s (fstT (var 1)) (var 0) (sndT (var 1))

private theorem inst2_rowBody (s : PTm 3) (t i x : PTm n) :
    Γ ⊢[PRAAx] inst2 (rowBody s) t (pairT i x) ≐ inst3 s i t x := by
  have hsub : inst2 (rowBody s) t (pairT i x) =
      inst3 s (fstT (pairT i x)) t (sndT (pairT i x)) := by
    simp only [rowBody, inst2, subst_inst3, subst_fstT, subst_sndT, Syn.subst_var,
      Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hsub]
  exact congrInst3 s (fst_pair i x) (.eqRefl t) (snd_pair i x)

/-- Row product `∏_{t < k} s(i, t, x)`. -/
def rowProd (s : PTm 3) (i k x : PTm n) : PTm n :=
  ratProd (rowBody s) k (pairT i x)

@[simp] theorem subst_rowProd {m : ℕ} (σ : Fin n → PTm m) (s : PTm 3) (i k x : PTm n) :
    Syn.subst σ (rowProd s i k x) = rowProd s (Syn.subst σ i) (Syn.subst σ k) (Syn.subst σ x) := by
  simp only [rowProd, subst_ratProd, subst_pairT]

theorem rowProd_zero (s : PTm 3) (i x : PTm n) :
    Γ ⊢[PRAAx] rowProd s i zero x ≐ scalarOne :=
  ratProd_zero (rowBody s) (pairT i x)

theorem rowProd_succ (s : PTm 3) (i k x : PTm n) :
    Γ ⊢[PRAAx] rowProd s i (succ k) x ≐ multiply (rowProd s i k x) (inst3 s i k x) :=
  (ratProd_succ (rowBody s) k (pairT i x)).eqTrans
    (RationalAlgebra.multiply_congr (.eqRefl _) (inst2_rowBody s k i x))

theorem rowProd_congr (s : PTm 3) {i i' k k' x x' : PTm n}
    (hi : Γ ⊢[PRAAx] i ≐ i') (hk : Γ ⊢[PRAAx] k ≐ k') (hx : Γ ⊢[PRAAx] x ≐ x') :
    Γ ⊢[PRAAx] rowProd s i k x ≐ rowProd s i' k' x' :=
  ratProd_congr hk (congrPairT hi hx)

private def triBody (s : PTm 3) : PTm 2 :=
  rowProd s (fstT (var 1) + var 0) (monus (fstT (sndT (var 1))) (succ (var 0))) (sndT (sndT (var 1)))

private theorem inst2_triBody (s : PTm 3) (r i k x : PTm n) :
    Γ ⊢[PRAAx] inst2 (triBody s) r (pairT i (pairT k x)) ≐
      rowProd s (i + r) (monus k (succ r)) x := by
  have hsub : inst2 (triBody s) r (pairT i (pairT k x)) =
      rowProd s (fstT (pairT i (pairT k x)) + r)
        (monus (fstT (sndT (pairT i (pairT k x)))) (succ r))
        (sndT (sndT (pairT i (pairT k x)))) := by
    simp only [triBody, inst2, subst_rowProd, PTm.subst_add, PTm.subst_monus, PTm.subst_succ,
      subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hsub]
  exact rowProd_congr s
    (congrAdd (fst_pair i (pairT k x)) (.eqRefl r))
    (congrMonus ((congrFst (snd_pair i (pairT k x))).eqTrans (fst_pair k x)) (.eqRefl (succ r)))
    ((congrSnd (snd_pair i (pairT k x))).eqTrans (snd_pair k x))

/-- Full triangle product `∏_{r < k} rowProd s (i + r) (k ∸ (r + 1)) x`. -/
def triProd (s : PTm 3) (i k x : PTm n) : PTm n :=
  ratProd (triBody s) k (pairT i (pairT k x))

@[simp] theorem subst_triProd {m : ℕ} (σ : Fin n → PTm m) (s : PTm 3) (i k x : PTm n) :
    Syn.subst σ (triProd s i k x) = triProd s (Syn.subst σ i) (Syn.subst σ k) (Syn.subst σ x) := by
  simp only [triProd, subst_ratProd, subst_pairT]

theorem triProd_zero (s : PTm 3) (i x : PTm n) :
    Γ ⊢[PRAAx] triProd s i zero x ≐ scalarOne :=
  ratProd_zero (triBody s) (pairT i (pairT zero x))

theorem triProd_succ (s : PTm 3) (i k x : PTm n) :
    Γ ⊢[PRAAx] rationalEq (triProd s i (succ k) x)
      (multiply (rowProd s i k x) (triProd s (succ i) k x)) := by
  have hsh := ratProd_shift (Γ := Γ) (triBody s) k (pairT i (pairT (succ k) x))
  have h0 : Γ ⊢[PRAAx] inst2 (triBody s) zero (pairT i (pairT (succ k) x)) ≐ rowProd s i k x :=
    (inst2_triBody s zero i (succ k) x).eqTrans
      (rowProd_congr s (add_zero i) (monus_succ_one k) (.eqRefl x))
  have hTail : Γ ⊢[PRAAx] rationalEq
      (ratProd (shiftBody (triBody s)) k (pairT i (pairT (succ k) x)))
      (triProd s (succ i) k x) := by
    refine ratProd_congr_bounded (shiftBody (triBody s)) (triBody s) k
      (pairT i (pairT (succ k) x)) (pairT (succ i) (pairT k x)) (.allI (.impI ?_))
    let i₁ := Syn.shift i
    let k₁ := Syn.shift k
    let x₁ := Syn.shift x
    let r : PTm (n + 1) := var 0
    let Δ := lt r (Syn.shift k) :: Γ.map Fm.shift
    have s1 : Syn.shift (pairT i (pairT (succ k) x)) = pairT i₁ (pairT (succ k₁) x₁) := by
      simp only [i₁, k₁, x₁, Syn.shift, subst_pairT, PTm.subst_succ]
    have s2 : Syn.shift (pairT (succ i) (pairT k x)) = pairT (succ i₁) (pairT k₁ x₁) := by
      simp only [i₁, k₁, x₁, Syn.shift, subst_pairT, PTm.subst_succ]
    rw [s1, s2, inst2_shiftBody]
    have eL := inst2_triBody (Γ := Δ) s (succ r) i₁ (succ k₁) x₁
    have eM : Δ ⊢[PRAAx] _ := rowProd_congr (Γ := Δ) s (add_succ_eq_succ_add (Γ := Δ) i₁ r)
      (monus_succ_succ_self (Γ := Δ) k₁ r) (.eqRefl x₁)
    have eR := (inst2_triBody (Γ := Δ) s r (succ i₁) k₁ x₁).eqSymm
    exact rationalEq_of_eq (eL.eqTrans (eM.eqTrans eR))
  exact rationalEq_trans hsh (rationalEq_multiply_congr (rationalEq_of_eq h0) hTail)

def rowLam   (T : LiftTriangle) (i k x : PTm n) : PTm n := rowProd T.lam i k x
def rowAlpha (T : LiftTriangle) (i k x : PTm n) : PTm n := rowProd T.alpha i k x
def rowMu    (T : LiftTriangle) (i k x : PTm n) : PTm n := rowProd T.mu i k x
def rowKappa (T : LiftTriangle) (i k x : PTm n) : PTm n := rowProd T.kappa i k x

def triLam   (T : LiftTriangle) (i k x : PTm n) : PTm n := triProd T.lam i k x
def triAlpha (T : LiftTriangle) (i k x : PTm n) : PTm n := triProd T.alpha i k x
def triMu    (T : LiftTriangle) (i k x : PTm n) : PTm n := triProd T.mu i k x
def triKappa (T : LiftTriangle) (i k x : PTm n) : PTm n := triProd T.kappa i k x

ipra_subst rowLam
ipra_subst rowAlpha
ipra_subst rowMu
ipra_subst rowKappa
ipra_subst triLam
ipra_subst triAlpha
ipra_subst triMu
ipra_subst triKappa

theorem nonzero_rowProd (s : PTm 3) (i k x : PTm n)
    (hs : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift k) ⟶
      nonzero (inst3 s (Syn.shift i) (var 0) (Syn.shift x)))) :
    Γ ⊢[PRAAx] nonzero (rowProd s i k x) := by
  refine nonzero_ratProd (rowBody s) k (pairT i x) (.allI (.impI ?_))
  let i₁ := Syn.shift i
  let k₁ := Syn.shift k
  let x₁ := Syn.shift x
  let t : PTm (n + 1) := var 0
  let Δ := lt t k₁ :: Γ.map Fm.shift
  have hst : Δ ⊢[PRAAx] nonzero (inst3 s i₁ t x₁) := by
    have ha : Δ ⊢[PRAAx] _ := hs.shift.wk.allE t
    simp only [Fm.shift, Fm.subst_all, Fm.subst_imp, subst_lt, subst_nonzero, subst_inst3,
      Syn.subst_var, up_var_zero, subst_up_shift'', Syn.inst_zero,
      Syn.subst_inst_shift] at ha
    exact ha.impE Prf.hyp0
  have heq : Δ ⊢[PRAAx] inst2 (rowBody s) t (Syn.shift (pairT i x)) ≐ inst3 s i₁ t x₁ := by
    have hp : Syn.shift (pairT i x) = pairT i₁ x₁ := by simp only [i₁, x₁, Syn.shift, subst_pairT]
    rw [hp]; exact inst2_rowBody s t i₁ x₁
  exact nonzero_of_code_eq heq hst

theorem nonzero_triProd (s : PTm 3) (m x : PTm n)
    (hs : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      Fm.all (lt (var 0) (Syn.shift (Syn.shift m)) ⟶
        lt (succ (var 1 + var 0)) (Syn.shift (Syn.shift m)) ⟶
        nonzero (inst3 s (var 1) (var 0) (Syn.shift (Syn.shift x)))))) :
    Γ ⊢[PRAAx] nonzero (triProd s zero m x) := by
  refine nonzero_ratProd (triBody s) m (pairT zero (pairT m x)) (.allI (.impI ?_))
  let m₁ := Syn.shift m
  let x₁ := Syn.shift x
  let r : PTm (n + 1) := var 0
  let Δ := lt r m₁ :: Γ.map Fm.shift
  have hr : Δ ⊢[PRAAx] lt r m₁ := Prf.hyp0
  have heq : Δ ⊢[PRAAx] inst2 (triBody s) r (Syn.shift (pairT zero (pairT m x))) ≐
      rowProd s r (monus m₁ (succ r)) x₁ := by
    have hp : Syn.shift (pairT zero (pairT m x)) = pairT zero (pairT m₁ x₁) := by
      simp only [m₁, x₁, Syn.shift, subst_pairT, PTm.subst_zero]
    rw [hp]
    exact (inst2_triBody s r zero m₁ x₁).eqTrans
      (rowProd_congr s (zero_add r) (.eqRefl _) (.eqRefl x₁))
  refine nonzero_of_code_eq heq (nonzero_rowProd s r (monus m₁ (succ r)) x₁ (.allI (.impI ?_)))
  let r₂ := Syn.shift r
  let m₂ := Syn.shift m₁
  let x₂ := Syn.shift x₁
  let t : PTm (n + 2) := var 0
  let Δ₂ := lt t (Syn.shift (monus m₁ (succ r))) :: Δ.map Fm.shift
  have ht : Δ₂ ⊢[PRAAx] lt t (monus m₂ (succ r₂)) := by
    have h0 : Δ₂ ⊢[PRAAx] lt t (Syn.shift (monus m₁ (succ r))) := Prf.hyp0
    rw [shift_monus, shift_succ] at h0
    exact h0
  have hr₂ : Δ₂ ⊢[PRAAx] lt r₂ m₂ := (Order.shift_lt hr).wk
  have hsum : Δ₂ ⊢[PRAAx] le (succ t + succ r₂) m₂ :=
    le_add_of_le_monus (hr₂ : Δ₂ ⊢[PRAAx] le (succ r₂) m₂) ht
  have hik : Δ₂ ⊢[PRAAx] lt (succ (r₂ + t)) m₂ := by
    have e : Δ₂ ⊢[PRAAx] succ t + succ r₂ ≐ succ (succ (r₂ + t)) := by
      apply deriveNat; ipra_simps; ring
    exact le_congr e (.eqRefl m₂) hsum
  have htm : Δ₂ ⊢[PRAAx] lt t m₂ :=
    le_trans (le_add_right (succ t) (succ r₂)) hsum
  have ha1 : Δ₂ ⊢[PRAAx] _ := hs.shift.shift.wk.wk.allE r₂
  simp only [Fm.shift, Fm.subst_all, Fm.subst_imp,
    subst_lt, subst_nonzero, subst_inst3, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift,
    subst_up_shift'', subst_up2_shift2, up_var_zero, up2_var_one, up_inst_var_one,
    PTm.subst_succ, PTm.subst_add] at ha1
  have ha2 := (ha1.impE hr₂).allE t
  simp only [Fm.subst_imp, subst_lt, subst_nonzero, subst_inst3, Syn.subst_var,
    Syn.inst_zero, Syn.subst_inst_shift, up_inst_var_one, PTm.subst_succ,
    PTm.subst_add] at ha2
  exact (ha2.impE htm).impE hik

/-! ### Stem Products `stemProd` -/

private def stemBody (T : LiftTriangle) : PTm 2 :=
  inst2 T.S (fstT (var 1) + var 0) (sndT (var 1))

private def stemD0 (T : LiftTriangle) : PTm 1 :=
  inst1 T.d₀ (sndT (var 0))

/-- Finite composition of stem operators `S(i + k - 1) ⋯ S(i) : d₀ × d₀`. -/
def stemProd (T : LiftTriangle) (i k x : PTm n) : PTm n :=
  matProd (stemBody T) (stemD0 T) k (pairT i x)

@[simp] theorem subst_stemProd {m : ℕ} (σ : Fin n → PTm m) (T : LiftTriangle) (i k x : PTm n) :
    Syn.subst σ (stemProd T i k x) =
      stemProd T (Syn.subst σ i) (Syn.subst σ k) (Syn.subst σ x) := by
  simp only [stemProd, subst_matProd, subst_pairT]

private theorem inst1_stemD0 (T : LiftTriangle) (i x : PTm n) :
    Γ ⊢[PRAAx] inst1 (stemD0 T) (pairT i x) ≐ T.d₀At x := by
  have hsub : inst1 (stemD0 T) (pairT i x) = T.d₀At (sndT (pairT i x)) := by
    simp only [stemD0, LiftTriangle.d₀At, inst1, subst_sndT, Syn.subst_subst, subst_vecCons,
      subst_vecEmpty, Syn.subst_var, Matrix.cons_val_zero]
  rw [hsub]
  exact congrInst1 T.d₀ (snd_pair i x)

private theorem inst2_stemBody (T : LiftTriangle) (r i x : PTm n) :
    Γ ⊢[PRAAx] inst2 (stemBody T) r (pairT i x) ≐ T.SAt (i + r) x := by
  have hsub : inst2 (stemBody T) r (pairT i x) =
      T.SAt (fstT (pairT i x) + r) (sndT (pairT i x)) := by
    simp only [stemBody, LiftTriangle.SAt, inst2, Syn.subst_subst, subst_vecCons, subst_vecEmpty,
      PTm.subst_add, subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero,
      Matrix.cons_val_one]
  rw [hsub]
  exact congrInst2 T.S (congrAdd (fst_pair i x) (.eqRefl r)) (snd_pair i x)

theorem stemProd_zero (T : LiftTriangle) (i x : PTm n) :
    Γ ⊢[PRAAx] matEq (stemProd T i zero x) (identityMat (T.d₀At x)) (T.d₀At x) (T.d₀At x) := by
  have p1 := matProd_zero (Γ := Γ) (stemBody T) (stemD0 T) (pairT i x)
  have p2 := Prf.eqCongr (Γ := Γ) (Ax := PRAAx) (identityMat (var 0) : PTm 1)
    (σ := ![inst1 (stemD0 T) (pairT i x)]) (σ' := ![T.d₀At x])
    (fun j => by fin_cases j; exact inst1_stemD0 T i x)
  simp only [subst_identityMat, Syn.subst_var, Matrix.cons_val_zero] at p2
  exact matEq_of_eq (p1.eqTrans p2)

theorem stemProd_shift (T : LiftTriangle) (i k x : PTm n) :
    Γ ⊢[PRAAx] matEq (stemProd T i (succ k) x)
      (matMul (stemProd T (succ i) k x) (T.SAt i x) (T.d₀At x) (T.d₀At x) (T.d₀At x))
      (T.d₀At x) (T.d₀At x) := by
  have hd : Γ ⊢[PRAAx] inst1 (stemD0 T) (pairT i x) ≐ T.d₀At x := inst1_stemD0 T i x
  have hsh := matProd_shift (Γ := Γ) (stemBody T) (stemD0 T) k (pairT i x)
  have hsh' := matEq_congr (.eqRefl _) (.eqRefl _) hd hd hsh
  have h0 : Γ ⊢[PRAAx] inst2 (stemBody T) zero (pairT i x) ≐ T.SAt i x :=
    (inst2_stemBody T zero i x).eqTrans (congrInst2 T.S (add_zero i) (.eqRefl x))
  have hTail : Γ ⊢[PRAAx] matEq
      (matProd (shiftBody (stemBody T)) (stemD0 T) k (pairT i x))
      (stemProd T (succ i) k x) (T.d₀At x) (T.d₀At x) := by
    have hdPair : Γ ⊢[PRAAx] inst1 (stemD0 T) (pairT i x) ≐ inst1 (stemD0 T) (pairT (succ i) x) :=
      (inst1_stemD0 T i x).eqTrans (inst1_stemD0 T (succ i) x).eqSymm
    have hcb := matProd_congr_bounded (shiftBody (stemBody T)) (stemBody T) (stemD0 T) (stemD0 T) k
      (pairT i x) (pairT (succ i) x) hdPair (.allI (.impI ?_))
    · exact matEq_congr (.eqRefl _) (.eqRefl _) hd hd hcb
    · let i₁ := Syn.shift i
      let x₁ := Syn.shift x
      let r : PTm (n + 1) := var 0
      let Δ := lt r (Syn.shift k) :: Γ.map Fm.shift
      have sp1 : Syn.shift (pairT i x) = pairT i₁ x₁ := by simp only [i₁, x₁, Syn.shift, subst_pairT]
      have sp2 : Syn.shift (pairT (succ i) x) = pairT (succ i₁) x₁ := by
        simp only [i₁, x₁, Syn.shift, subst_pairT, PTm.subst_succ]
      rw [sp1, sp2, inst2_shiftBody]
      have eL := inst2_stemBody (Γ := Δ) T (succ r) i₁ x₁
      have eM := congrInst2 (Γ := Δ) T.S (add_succ_eq_succ_add (Γ := Δ) i₁ r) (.eqRefl x₁)
      have eR := (inst2_stemBody (Γ := Δ) T r (succ i₁) x₁).eqSymm
      exact matEq_of_eq (eL.eqTrans (eM.eqTrans eR))
  have hm := matMul_congr_matEq hTail (matEq_of_eq h0 (M := T.d₀At x) (N := T.d₀At x))
  have hrhs := congrMatMul
    (.eqRefl (matProd (shiftBody (stemBody T)) (stemD0 T) k (pairT i x)))
    (.eqRefl (inst2 (stemBody T) zero (pairT i x))) hd hd hd
  exact matEq_trans hsh' (matEq_trans (matEq_of_eq hrhs (M := T.d₀At x) (N := T.d₀At x)) hm)

theorem stemProd_zero_eq_matProd (T : LiftTriangle) (m x : PTm n) :
    Γ ⊢[PRAAx] matEq (stemProd T zero m x) (matProd T.S T.d₀ m x) (T.d₀At x) (T.d₀At x) := by
  have hd : Γ ⊢[PRAAx] inst1 (stemD0 T) (pairT zero x) ≐ inst1 T.d₀ x :=
    inst1_stemD0 T zero x
  have hMP := matProd_congr_bounded (stemBody T) T.S (stemD0 T) T.d₀ m (pairT zero x) x
    hd (.allI (.impI ?_))
  · exact matEq_congr (.eqRefl _) (.eqRefl _) hd hd hMP
  · let x₁ := Syn.shift x
    let r : PTm (n + 1) := var 0
    let Δ := lt r (Syn.shift m) :: Γ.map Fm.shift
    have sp1 : Syn.shift (pairT zero x) = pairT zero x₁ := by
      simp only [x₁, Syn.shift, subst_pairT, PTm.subst_zero]
    rw [sp1]
    have hcell : Δ ⊢[PRAAx] inst2 (stemBody T) r (pairT zero x₁) ≐ inst2 T.S r x₁ :=
      (inst2_stemBody (Γ := Δ) T r zero x₁).eqTrans (congrInst2 T.S (zero_add r) (.eqRefl x₁))
    exact matEq_of_eq hcell

/-- Scalar determinant body `(r, x) ↦ det(S(r, x), d₀(x))`. -/
def detStemBody (T : LiftTriangle) : PTm 2 := detBody T.S T.d₀

@[simp] theorem inst2_detStemBody (T : LiftTriangle) (r x : PTm n) :
    inst2 (detStemBody T) r x = determinant (T.SAt r x) (T.d₀At x) :=
  inst2_detBody T.S T.d₀ r x

theorem determinant_stemProd_zero (T : LiftTriangle) (m x : PTm n) :
    Γ ⊢[PRAAx] rationalEq (determinant (stemProd T zero m x) (T.d₀At x))
      (ratProd (detStemBody T) m x) :=
  rationalEq_trans
    (determinant_congr_matEq _ _ (T.d₀At x) (stemProd_zero_eq_matProd T m x))
    (determinant_matProd T.S T.d₀ m x)

/-- Single-lift Gram determinant body `(r, x) ↦ det(singleLiftGram T r x, d₀(x))`. -/
def detSingleLiftBody (T : LiftTriangle) : PTm 2 :=
  determinant (singleLiftGram T (var 0) (var 1)) (T.d₀At (var 1))

@[simp] theorem inst2_detSingleLiftBody (T : LiftTriangle) (r x : PTm n) :
    inst2 (detSingleLiftBody T) r x = determinant (singleLiftGram T r x) (T.d₀At x) := by
  simp only [detSingleLiftBody, inst2, subst_determinant, subst_singleLiftGram,
    LiftTriangle.subst_d₀At, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]

/-! ### Triangle Axiom Formulas -/

/-- `∀ i < succ m, J(i)ᵀ G(i, 0) J(i) = G₀`. -/
def BaseIsometry (T : LiftTriangle) (m x : PTm n) : Fm PTm n :=
  .all (lt (var 0) (succ (Syn.shift m)) ⟶
    matEq (metricGram (T.GAt (var 0) zero (Syn.shift x)) (T.JAt (var 0) (Syn.shift x))
        (T.dimAt (var 0) zero (Syn.shift x)) (T.d₀At (Syn.shift x)))
      (T.G₀At (Syn.shift x)) (T.d₀At (Syn.shift x)) (T.d₀At (Syn.shift x)))

/-- `∀ i < m, G(i, 1) L(i, 0) J(i) = D(i, 0)ᵀ G(i+1, 0) J(i+1)`. -/
def FirstAdjoint (T : LiftTriangle) (m x : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift m) ⟶
    matEq
      (matMul (T.GAt (var 0) one (Syn.shift x))
        (matMul (T.LAt (var 0) zero (Syn.shift x)) (T.JAt (var 0) (Syn.shift x))
          (T.dimAt (var 0) one (Syn.shift x)) (T.dimAt (var 0) zero (Syn.shift x)) (T.d₀At (Syn.shift x)))
        (T.dimAt (var 0) one (Syn.shift x)) (T.dimAt (var 0) one (Syn.shift x)) (T.d₀At (Syn.shift x)))
      (matMul (matMul (transpose (T.DAt (var 0) zero (Syn.shift x))
          (T.dimAt (succ (var 0)) zero (Syn.shift x)) (T.dimAt (var 0) one (Syn.shift x)))
          (T.GAt (succ (var 0)) zero (Syn.shift x))
          (T.dimAt (var 0) one (Syn.shift x)) (T.dimAt (succ (var 0)) zero (Syn.shift x))
          (T.dimAt (succ (var 0)) zero (Syn.shift x)))
        (T.JAt (succ (var 0)) (Syn.shift x))
        (T.dimAt (var 0) one (Syn.shift x)) (T.dimAt (succ (var 0)) zero (Syn.shift x)) (T.d₀At (Syn.shift x)))
      (T.dimAt (var 0) one (Syn.shift x)) (T.d₀At (Syn.shift x)))

/-- `∀ i < m, D(i, 0) L(i, 0) J(i) = J(i+1) S(i)`. -/
def StemIdentity (T : LiftTriangle) (m x : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift m) ⟶
    matEq
      (matMul (matMul (T.DAt (var 0) zero (Syn.shift x)) (T.LAt (var 0) zero (Syn.shift x))
          (T.dimAt (succ (var 0)) zero (Syn.shift x)) (T.dimAt (var 0) one (Syn.shift x))
          (T.dimAt (var 0) zero (Syn.shift x)))
        (T.JAt (var 0) (Syn.shift x))
        (T.dimAt (succ (var 0)) zero (Syn.shift x)) (T.dimAt (var 0) zero (Syn.shift x)) (T.d₀At (Syn.shift x)))
      (matMul (T.JAt (succ (var 0)) (Syn.shift x)) (T.SAt (var 0) (Syn.shift x))
        (T.dimAt (succ (var 0)) zero (Syn.shift x)) (T.d₀At (Syn.shift x)) (T.d₀At (Syn.shift x)))
      (T.dimAt (succ (var 0)) zero (Syn.shift x)) (T.d₀At (Syn.shift x)))

/-- `∀ i < m, ∀ k < m, succ (i + k) < m → λ(i,k) (L(i+1,k) D(i,k)) = α(i,k) (D(i,k+1) L(i,k+1))`. -/
def SquareCommutes (T : LiftTriangle) (m x : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift m) ⟶
    .all (lt (var 0) (Syn.shift (Syn.shift m)) ⟶
      lt (succ (var 1 + var 0)) (Syn.shift (Syn.shift m)) ⟶
      matEq
        (scaleMat (T.lamAt (var 1) (var 0) (Syn.shift (Syn.shift x)))
          (matMul (T.LAt (succ (var 1)) (var 0) (Syn.shift (Syn.shift x)))
            (T.DAt (var 1) (var 0) (Syn.shift (Syn.shift x)))
            (T.dimAt (succ (var 1)) (succ (var 0)) (Syn.shift (Syn.shift x)))
            (T.dimAt (succ (var 1)) (var 0) (Syn.shift (Syn.shift x)))
            (T.dimAt (var 1) (succ (var 0)) (Syn.shift (Syn.shift x))))
          (T.dimAt (succ (var 1)) (succ (var 0)) (Syn.shift (Syn.shift x)))
          (T.dimAt (var 1) (succ (var 0)) (Syn.shift (Syn.shift x))))
        (scaleMat (T.alphaAt (var 1) (var 0) (Syn.shift (Syn.shift x)))
          (matMul (T.DAt (var 1) (succ (var 0)) (Syn.shift (Syn.shift x)))
            (T.LAt (var 1) (succ (var 0)) (Syn.shift (Syn.shift x)))
            (T.dimAt (succ (var 1)) (succ (var 0)) (Syn.shift (Syn.shift x)))
            (T.dimAt (var 1) (succ (succ (var 0))) (Syn.shift (Syn.shift x)))
            (T.dimAt (var 1) (succ (var 0)) (Syn.shift (Syn.shift x))))
          (T.dimAt (succ (var 1)) (succ (var 0)) (Syn.shift (Syn.shift x)))
          (T.dimAt (var 1) (succ (var 0)) (Syn.shift (Syn.shift x))))
        (T.dimAt (succ (var 1)) (succ (var 0)) (Syn.shift (Syn.shift x)))
        (T.dimAt (var 1) (succ (var 0)) (Syn.shift (Syn.shift x)))))

/-- `∀ i < m, ∀ k < m, succ (i + k) < m → G(i, k+2) L(i, k+1) = L*(i, k+1)ᵀ G(i, k+1)`. -/
def AdjointIntertwines (T : LiftTriangle) (m x : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift m) ⟶
    .all (lt (var 0) (Syn.shift (Syn.shift m)) ⟶
      lt (succ (var 1 + var 0)) (Syn.shift (Syn.shift m)) ⟶
      matEq
        (matMul (T.GAt (var 1) (succ (succ (var 0))) (Syn.shift (Syn.shift x)))
          (T.LAt (var 1) (succ (var 0)) (Syn.shift (Syn.shift x)))
          (T.dimAt (var 1) (succ (succ (var 0))) (Syn.shift (Syn.shift x)))
          (T.dimAt (var 1) (succ (succ (var 0))) (Syn.shift (Syn.shift x)))
          (T.dimAt (var 1) (succ (var 0)) (Syn.shift (Syn.shift x))))
        (matMul (transpose (T.LadjAt (var 1) (succ (var 0)) (Syn.shift (Syn.shift x)))
            (T.dimAt (var 1) (succ (var 0)) (Syn.shift (Syn.shift x)))
            (T.dimAt (var 1) (succ (succ (var 0))) (Syn.shift (Syn.shift x))))
          (T.GAt (var 1) (succ (var 0)) (Syn.shift (Syn.shift x)))
          (T.dimAt (var 1) (succ (succ (var 0))) (Syn.shift (Syn.shift x)))
          (T.dimAt (var 1) (succ (var 0)) (Syn.shift (Syn.shift x)))
          (T.dimAt (var 1) (succ (var 0)) (Syn.shift (Syn.shift x))))
        (T.dimAt (var 1) (succ (succ (var 0))) (Syn.shift (Syn.shift x)))
        (T.dimAt (var 1) (succ (var 0)) (Syn.shift (Syn.shift x)))))

/-- `∀ i < m, ∀ k < m, succ (i + k) < m → μ(i,k) (L*(i,k+1)ᵀ D(i,k)ᵀ G(i+1,k)) = κ(i,k) (D(i,k+1)ᵀ G(i+1,k+1) L(i+1,k))`. -/
def SquareAdjoint (T : LiftTriangle) (m x : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift m) ⟶
    .all (lt (var 0) (Syn.shift (Syn.shift m)) ⟶
      lt (succ (var 1 + var 0)) (Syn.shift (Syn.shift m)) ⟶
      matEq
        (scaleMat (T.muAt (var 1) (var 0) (Syn.shift (Syn.shift x)))
          (matMul (matMul (transpose (T.LadjAt (var 1) (succ (var 0)) (Syn.shift (Syn.shift x)))
              (T.dimAt (var 1) (succ (var 0)) (Syn.shift (Syn.shift x)))
              (T.dimAt (var 1) (succ (succ (var 0))) (Syn.shift (Syn.shift x))))
            (transpose (T.DAt (var 1) (var 0) (Syn.shift (Syn.shift x)))
              (T.dimAt (succ (var 1)) (var 0) (Syn.shift (Syn.shift x)))
              (T.dimAt (var 1) (succ (var 0)) (Syn.shift (Syn.shift x))))
            (T.dimAt (var 1) (succ (succ (var 0))) (Syn.shift (Syn.shift x)))
            (T.dimAt (var 1) (succ (var 0)) (Syn.shift (Syn.shift x)))
            (T.dimAt (succ (var 1)) (var 0) (Syn.shift (Syn.shift x))))
            (T.GAt (succ (var 1)) (var 0) (Syn.shift (Syn.shift x)))
            (T.dimAt (var 1) (succ (succ (var 0))) (Syn.shift (Syn.shift x)))
            (T.dimAt (succ (var 1)) (var 0) (Syn.shift (Syn.shift x)))
            (T.dimAt (succ (var 1)) (var 0) (Syn.shift (Syn.shift x))))
          (T.dimAt (var 1) (succ (succ (var 0))) (Syn.shift (Syn.shift x)))
          (T.dimAt (succ (var 1)) (var 0) (Syn.shift (Syn.shift x))))
        (scaleMat (T.kappaAt (var 1) (var 0) (Syn.shift (Syn.shift x)))
          (matMul (transpose (T.DAt (var 1) (succ (var 0)) (Syn.shift (Syn.shift x)))
              (T.dimAt (succ (var 1)) (succ (var 0)) (Syn.shift (Syn.shift x)))
              (T.dimAt (var 1) (succ (succ (var 0))) (Syn.shift (Syn.shift x))))
            (matMul (T.GAt (succ (var 1)) (succ (var 0)) (Syn.shift (Syn.shift x)))
              (T.LAt (succ (var 1)) (var 0) (Syn.shift (Syn.shift x)))
              (T.dimAt (succ (var 1)) (succ (var 0)) (Syn.shift (Syn.shift x)))
              (T.dimAt (succ (var 1)) (succ (var 0)) (Syn.shift (Syn.shift x)))
              (T.dimAt (succ (var 1)) (var 0) (Syn.shift (Syn.shift x))))
            (T.dimAt (var 1) (succ (succ (var 0))) (Syn.shift (Syn.shift x)))
            (T.dimAt (succ (var 1)) (succ (var 0)) (Syn.shift (Syn.shift x)))
            (T.dimAt (succ (var 1)) (var 0) (Syn.shift (Syn.shift x))))
          (T.dimAt (var 1) (succ (succ (var 0))) (Syn.shift (Syn.shift x)))
          (T.dimAt (succ (var 1)) (var 0) (Syn.shift (Syn.shift x))))
        (T.dimAt (var 1) (succ (succ (var 0))) (Syn.shift (Syn.shift x)))
        (T.dimAt (succ (var 1)) (var 0) (Syn.shift (Syn.shift x)))))

/-- Bundled validity condition for a `LiftTriangle` of height `m` at parameter `x`. -/
def LiftTriangleValid (T : LiftTriangle) (m x : PTm n) : Fm PTm n :=
  BaseIsometry T m x ⋏ FirstAdjoint T m x ⋏ StemIdentity T m x ⋏
    SquareCommutes T m x ⋏ AdjointIntertwines T m x ⋏ SquareAdjoint T m x

ipra_subst BaseIsometry [subst_up_shift'', PTm.subst_succ, PTm.subst_zero]
ipra_subst FirstAdjoint [subst_up_shift'', PTm.subst_succ, PTm.subst_zero, subst_one']
ipra_subst StemIdentity [subst_up_shift'', PTm.subst_succ, PTm.subst_zero, subst_one']
ipra_subst SquareCommutes [subst_up_shift'', subst_up2_shift2, PTm.subst_succ, PTm.subst_add]
ipra_subst AdjointIntertwines [subst_up_shift'', subst_up2_shift2, PTm.subst_succ, PTm.subst_add]
ipra_subst SquareAdjoint [subst_up_shift'', subst_up2_shift2, PTm.subst_succ, PTm.subst_add]
ipra_subst LiftTriangleValid

theorem baseIsometry_at {T : LiftTriangle} {m x i : PTm n}
    (h : Γ ⊢[PRAAx] BaseIsometry T m x) (hi : Γ ⊢[PRAAx] lt i (succ m)) :
    Γ ⊢[PRAAx] matEq (metricGram (T.GAt i zero x) (T.JAt i x) (T.dimAt i zero x) (T.d₀At x))
      (T.G₀At x) (T.d₀At x) (T.d₀At x) := by
  have ha := h.allE i
  simp only [BaseIsometry, Fm.subst_imp, subst_lt, subst_matEq, subst_metricGram,
    LiftTriangle.subst_GAt, LiftTriangle.subst_JAt, LiftTriangle.subst_dimAt,
    LiftTriangle.subst_d₀At, LiftTriangle.subst_G₀At, PTm.subst_succ, PTm.subst_zero,
    Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] at ha
  exact ha.impE hi

theorem firstAdjoint_at {T : LiftTriangle} {m x i : PTm n}
    (h : Γ ⊢[PRAAx] FirstAdjoint T m x) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] matEq
      (matMul (T.GAt i one x)
        (matMul (T.LAt i zero x) (T.JAt i x) (T.dimAt i one x) (T.dimAt i zero x) (T.d₀At x))
        (T.dimAt i one x) (T.dimAt i one x) (T.d₀At x))
      (matMul (matMul (transpose (T.DAt i zero x) (T.dimAt (succ i) zero x) (T.dimAt i one x))
          (T.GAt (succ i) zero x) (T.dimAt i one x) (T.dimAt (succ i) zero x) (T.dimAt (succ i) zero x))
        (T.JAt (succ i) x) (T.dimAt i one x) (T.dimAt (succ i) zero x) (T.d₀At x))
      (T.dimAt i one x) (T.d₀At x) := by
  have ha := h.allE i
  simp only [FirstAdjoint, Fm.subst_imp, subst_lt, subst_matEq, subst_matMul, subst_transpose,
    LiftTriangle.subst_GAt, LiftTriangle.subst_LAt, LiftTriangle.subst_JAt, LiftTriangle.subst_DAt,
    LiftTriangle.subst_dimAt, LiftTriangle.subst_d₀At, PTm.subst_succ, PTm.subst_zero, subst_one',
    Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] at ha
  exact ha.impE hi

theorem stemIdentity_at {T : LiftTriangle} {m x i : PTm n}
    (h : Γ ⊢[PRAAx] StemIdentity T m x) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] matEq
      (matMul (matMul (T.DAt i zero x) (T.LAt i zero x) (T.dimAt (succ i) zero x) (T.dimAt i one x)
          (T.dimAt i zero x))
        (T.JAt i x) (T.dimAt (succ i) zero x) (T.dimAt i zero x) (T.d₀At x))
      (matMul (T.JAt (succ i) x) (T.SAt i x) (T.dimAt (succ i) zero x) (T.d₀At x) (T.d₀At x))
      (T.dimAt (succ i) zero x) (T.d₀At x) := by
  have ha := h.allE i
  simp only [StemIdentity, Fm.subst_imp, subst_lt, subst_matEq, subst_matMul,
    LiftTriangle.subst_DAt, LiftTriangle.subst_LAt, LiftTriangle.subst_JAt, LiftTriangle.subst_SAt,
    LiftTriangle.subst_dimAt, LiftTriangle.subst_d₀At, PTm.subst_succ, PTm.subst_zero, subst_one',
    Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] at ha
  exact ha.impE hi

theorem squareCommutes_at {T : LiftTriangle} {m x i k : PTm n}
    (h : Γ ⊢[PRAAx] SquareCommutes T m x)
    (hi : Γ ⊢[PRAAx] lt i m) (hk : Γ ⊢[PRAAx] lt k m) (hik : Γ ⊢[PRAAx] lt (succ (i + k)) m) :
    Γ ⊢[PRAAx] matEq
      (scaleMat (T.lamAt i k x)
        (matMul (T.LAt (succ i) k x) (T.DAt i k x)
          (T.dimAt (succ i) (succ k) x) (T.dimAt (succ i) k x) (T.dimAt i (succ k) x))
        (T.dimAt (succ i) (succ k) x) (T.dimAt i (succ k) x))
      (scaleMat (T.alphaAt i k x)
        (matMul (T.DAt i (succ k) x) (T.LAt i (succ k) x)
          (T.dimAt (succ i) (succ k) x) (T.dimAt i (succ (succ k)) x) (T.dimAt i (succ k) x))
        (T.dimAt (succ i) (succ k) x) (T.dimAt i (succ k) x))
      (T.dimAt (succ i) (succ k) x) (T.dimAt i (succ k) x) := by
  have ha1 := h.allE i
  simp only [SquareCommutes, Fm.subst_imp, Fm.subst_all, subst_lt, subst_matEq, subst_scaleMat,
    subst_matMul, LiftTriangle.subst_lamAt, LiftTriangle.subst_alphaAt, LiftTriangle.subst_LAt,
    LiftTriangle.subst_DAt, LiftTriangle.subst_dimAt, PTm.subst_succ, PTm.subst_add,
    Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift, subst_up_shift'',
    up_var_zero, up_inst_var_one] at ha1
  have ha2 := (ha1.impE hi).allE k
  simp only [Fm.subst_imp, subst_lt, subst_matEq, subst_scaleMat, subst_matMul,
    LiftTriangle.subst_lamAt, LiftTriangle.subst_alphaAt, LiftTriangle.subst_LAt,
    LiftTriangle.subst_DAt, LiftTriangle.subst_dimAt, PTm.subst_succ, PTm.subst_add,
    Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] at ha2
  exact (ha2.impE hk).impE hik

theorem adjointIntertwines_at {T : LiftTriangle} {m x i k : PTm n}
    (h : Γ ⊢[PRAAx] AdjointIntertwines T m x)
    (hi : Γ ⊢[PRAAx] lt i m) (hk : Γ ⊢[PRAAx] lt k m) (hik : Γ ⊢[PRAAx] lt (succ (i + k)) m) :
    Γ ⊢[PRAAx] matEq
      (matMul (T.GAt i (succ (succ k)) x) (T.LAt i (succ k) x)
        (T.dimAt i (succ (succ k)) x) (T.dimAt i (succ (succ k)) x) (T.dimAt i (succ k) x))
      (matMul (transpose (T.LadjAt i (succ k) x) (T.dimAt i (succ k) x) (T.dimAt i (succ (succ k)) x))
        (T.GAt i (succ k) x)
        (T.dimAt i (succ (succ k)) x) (T.dimAt i (succ k) x) (T.dimAt i (succ k) x))
      (T.dimAt i (succ (succ k)) x) (T.dimAt i (succ k) x) := by
  have ha1 := h.allE i
  simp only [AdjointIntertwines, Fm.subst_imp, Fm.subst_all, subst_lt, subst_matEq, subst_matMul,
    subst_transpose, LiftTriangle.subst_GAt, LiftTriangle.subst_LAt, LiftTriangle.subst_LadjAt,
    LiftTriangle.subst_dimAt, PTm.subst_succ, PTm.subst_add,
    Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift, subst_up_shift'',
    up_var_zero, up_inst_var_one] at ha1
  have ha2 := (ha1.impE hi).allE k
  simp only [Fm.subst_imp, subst_lt, subst_matEq, subst_matMul, subst_transpose,
    LiftTriangle.subst_GAt, LiftTriangle.subst_LAt, LiftTriangle.subst_LadjAt,
    LiftTriangle.subst_dimAt, PTm.subst_succ, PTm.subst_add,
    Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] at ha2
  exact (ha2.impE hk).impE hik

theorem squareAdjoint_at {T : LiftTriangle} {m x i k : PTm n}
    (h : Γ ⊢[PRAAx] SquareAdjoint T m x)
    (hi : Γ ⊢[PRAAx] lt i m) (hk : Γ ⊢[PRAAx] lt k m) (hik : Γ ⊢[PRAAx] lt (succ (i + k)) m) :
    Γ ⊢[PRAAx] matEq
      (scaleMat (T.muAt i k x)
        (matMul (matMul (transpose (T.LadjAt i (succ k) x)
            (T.dimAt i (succ k) x) (T.dimAt i (succ (succ k)) x))
          (transpose (T.DAt i k x) (T.dimAt (succ i) k x) (T.dimAt i (succ k) x))
          (T.dimAt i (succ (succ k)) x) (T.dimAt i (succ k) x) (T.dimAt (succ i) k x))
          (T.GAt (succ i) k x)
          (T.dimAt i (succ (succ k)) x) (T.dimAt (succ i) k x) (T.dimAt (succ i) k x))
        (T.dimAt i (succ (succ k)) x) (T.dimAt (succ i) k x))
      (scaleMat (T.kappaAt i k x)
        (matMul (transpose (T.DAt i (succ k) x)
            (T.dimAt (succ i) (succ k) x) (T.dimAt i (succ (succ k)) x))
          (matMul (T.GAt (succ i) (succ k) x) (T.LAt (succ i) k x)
            (T.dimAt (succ i) (succ k) x) (T.dimAt (succ i) (succ k) x) (T.dimAt (succ i) k x))
          (T.dimAt i (succ (succ k)) x) (T.dimAt (succ i) (succ k) x) (T.dimAt (succ i) k x))
        (T.dimAt i (succ (succ k)) x) (T.dimAt (succ i) k x))
      (T.dimAt i (succ (succ k)) x) (T.dimAt (succ i) k x) := by
  have ha1 := h.allE i
  simp only [SquareAdjoint, Fm.subst_imp, Fm.subst_all, subst_lt, subst_matEq, subst_scaleMat,
    subst_matMul, subst_transpose, LiftTriangle.subst_muAt, LiftTriangle.subst_kappaAt,
    LiftTriangle.subst_LadjAt, LiftTriangle.subst_DAt, LiftTriangle.subst_GAt,
    LiftTriangle.subst_LAt, LiftTriangle.subst_dimAt, PTm.subst_succ, PTm.subst_add,
    Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift, subst_up_shift'',
    up_var_zero, up_inst_var_one] at ha1
  have ha2 := (ha1.impE hi).allE k
  simp only [Fm.subst_imp, subst_lt, subst_matEq, subst_scaleMat, subst_matMul, subst_transpose,
    LiftTriangle.subst_muAt, LiftTriangle.subst_kappaAt, LiftTriangle.subst_LadjAt,
    LiftTriangle.subst_DAt, LiftTriangle.subst_GAt, LiftTriangle.subst_LAt,
    LiftTriangle.subst_dimAt, PTm.subst_succ, PTm.subst_add,
    Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] at ha2
  exact (ha2.impE hk).impE hik

/-! ## Section 2: Inner `k`-Step Bounded Inductions -/

/-- Cleared chain commutation along row `i`:
`rowLam(i, k) · X(i+1, k) · D(i, 0) · L(i, 0) = rowAlpha(i, k) · D(i, k) · X(i, k+1)`. -/
theorem chainCommutes_ind (T : LiftTriangle) (m x i k : PTm n)
    (hComm : Γ ⊢[PRAAx] SquareCommutes T m x)
    (hik : Γ ⊢[PRAAx] lt (i + k) m) :
    Γ ⊢[PRAAx] matEq
      (scaleMat (rowLam T i k x)
        (matMul (chainMat T (succ i) k x)
          (matMul (T.DAt i zero x) (T.LAt i zero x)
            (T.dimAt (succ i) zero x) (T.dimAt i one x) (T.dimAt i zero x))
          (T.dimAt (succ i) k x) (T.dimAt (succ i) zero x) (T.dimAt i zero x))
        (T.dimAt (succ i) k x) (T.dimAt i zero x))
      (scaleMat (rowAlpha T i k x)
        (matMul (T.DAt i k x) (chainMat T i (succ k) x)
          (T.dimAt (succ i) k x) (T.dimAt i (succ k) x) (T.dimAt i zero x))
        (T.dimAt (succ i) k x) (T.dimAt i zero x))
      (T.dimAt (succ i) k x) (T.dimAt i zero x) := by
  let i₁ := Syn.shift i
  let x₁ := Syn.shift x
  let LHS : PTm (n + 1) := scaleMat (rowLam T i₁ (var 0) x₁)
    (matMul (chainMat T (succ i₁) (var 0) x₁)
      (matMul (T.DAt i₁ zero x₁) (T.LAt i₁ zero x₁)
        (T.dimAt (succ i₁) zero x₁) (T.dimAt i₁ one x₁) (T.dimAt i₁ zero x₁))
      (T.dimAt (succ i₁) (var 0) x₁) (T.dimAt (succ i₁) zero x₁) (T.dimAt i₁ zero x₁))
    (T.dimAt (succ i₁) (var 0) x₁) (T.dimAt i₁ zero x₁)
  let RHS : PTm (n + 1) := scaleMat (rowAlpha T i₁ (var 0) x₁)
    (matMul (T.DAt i₁ (var 0) x₁) (chainMat T i₁ (succ (var 0)) x₁)
      (T.dimAt (succ i₁) (var 0) x₁) (T.dimAt i₁ (succ (var 0)) x₁) (T.dimAt i₁ zero x₁))
    (T.dimAt (succ i₁) (var 0) x₁) (T.dimAt i₁ zero x₁)
  let M : PTm (n + 1) := T.dimAt (succ i₁) (var 0) x₁
  let N : PTm (n + 1) := T.dimAt i₁ zero x₁
  refine binduct_upto_matEq k LHS RHS M N ?_ ?_ ?_
  · simp only [LHS, RHS, M, N, i₁, x₁, subst_matEq, subst_scaleMat, subst_rowLam, subst_rowAlpha,
      subst_matMul, subst_chainMat, LiftTriangle.subst_DAt, LiftTriangle.subst_LAt,
      LiftTriangle.subst_dimAt, PTm.subst_succ, PTm.subst_zero, subst_one',
      Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift]
  · simp only [LHS, RHS, M, N, i₁, x₁, subst_matEq, subst_scaleMat, subst_rowLam, subst_rowAlpha,
      subst_matMul, subst_chainMat, LiftTriangle.subst_DAt, LiftTriangle.subst_LAt,
      LiftTriangle.subst_dimAt, PTm.subst_succ, PTm.subst_zero, subst_one',
      Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift]
    let DL₀ := matMul (T.DAt i zero x) (T.LAt i zero x)
      (T.dimAt (succ i) zero x) (T.dimAt i one x) (T.dimAt i zero x)
    have sL : Γ ⊢[PRAAx] rationalEq (rowLam T i zero x) scalarOne :=
      rationalEq_of_eq (rowProd_zero (Γ := Γ) T.lam i x)
    have sR : Γ ⊢[PRAAx] rationalEq (rowAlpha T i zero x) scalarOne :=
      rationalEq_of_eq (rowProd_zero (Γ := Γ) T.alpha i x)
    have mL : Γ ⊢[PRAAx] _ := matEq_trans (matMul_congr_left DL₀ (T.dimAt (succ i) zero x)
        (T.dimAt (succ i) zero x) (T.dimAt i zero x)
        (matEq_of_eq (chainMat_zero (Γ := Γ) T (succ i) x)))
      (matMul_id_left DL₀ (T.dimAt (succ i) zero x) (T.dimAt i zero x))
    have hX1 : Γ ⊢[PRAAx] matEq (chainMat T i one x) (T.LAt i zero x)
        (T.dimAt i one x) (T.dimAt i zero x) :=
      matEq_trans (matEq_of_eq (chainMat_succ (Γ := Γ) T i zero x))
        (matEq_trans (matMul_congr_right (T.LAt i zero x) (T.dimAt i one x) (T.dimAt i zero x)
          (T.dimAt i zero x) (matEq_of_eq (chainMat_zero (Γ := Γ) T i x)))
          (matMul_id_right (T.LAt i zero x) (T.dimAt i one x) (T.dimAt i zero x)))
    have mR : Γ ⊢[PRAAx] _ := matMul_congr_right (T.DAt i zero x) (T.dimAt (succ i) zero x)
      (T.dimAt i one x) (T.dimAt i zero x) hX1
    have eqL := matEq_trans (scaleMat_congr_matEq sL mL)
      (scaleMat_one DL₀ (T.dimAt (succ i) zero x) (T.dimAt i zero x))
    have eqR := matEq_trans (scaleMat_congr_matEq sR mR)
      (scaleMat_one DL₀ (T.dimAt (succ i) zero x) (T.dimAt i zero x))
    exact matEq_trans eqL (matEq_symm eqR)
  · simp only [LHS, RHS, M, N, i₁, x₁, subst_matEq, subst_scaleMat, subst_rowLam, subst_rowAlpha,
      subst_matMul, subst_chainMat, LiftTriangle.subst_DAt, LiftTriangle.subst_LAt,
      LiftTriangle.subst_dimAt, PTm.subst_succ, PTm.subst_zero, subst_one',
      Syn.subst_var, Syn.repl_zero, subst_repl_shift]
    let t : PTm (n + 1) := var 0
    let k₁ := Syn.shift k
    let m₁ := Syn.shift m
    let Δ₀ := lt t k₁ :: matEq
      (scaleMat (rowLam T i₁ t x₁)
        (matMul (chainMat T (succ i₁) t x₁)
          (matMul (T.DAt i₁ zero x₁) (T.LAt i₁ zero x₁)
            (T.dimAt (succ i₁) zero x₁) (T.dimAt i₁ one x₁) (T.dimAt i₁ zero x₁))
          (T.dimAt (succ i₁) t x₁) (T.dimAt (succ i₁) zero x₁) (T.dimAt i₁ zero x₁))
        (T.dimAt (succ i₁) t x₁) (T.dimAt i₁ zero x₁))
      (scaleMat (rowAlpha T i₁ t x₁)
        (matMul (T.DAt i₁ t x₁) (chainMat T i₁ (succ t) x₁)
          (T.dimAt (succ i₁) t x₁) (T.dimAt i₁ (succ t) x₁) (T.dimAt i₁ zero x₁))
        (T.dimAt (succ i₁) t x₁) (T.dimAt i₁ zero x₁))
      (T.dimAt (succ i₁) t x₁) (T.dimAt i₁ zero x₁) :: Γ.map Fm.shift
    have ht : Δ₀ ⊢[PRAAx] lt t k₁ := Prf.hyp0
    have hih : Δ₀ ⊢[PRAAx] matEq
        (scaleMat (rowLam T i₁ t x₁)
          (matMul (chainMat T (succ i₁) t x₁)
            (matMul (T.DAt i₁ zero x₁) (T.LAt i₁ zero x₁)
              (T.dimAt (succ i₁) zero x₁) (T.dimAt i₁ one x₁) (T.dimAt i₁ zero x₁))
            (T.dimAt (succ i₁) t x₁) (T.dimAt (succ i₁) zero x₁) (T.dimAt i₁ zero x₁))
          (T.dimAt (succ i₁) t x₁) (T.dimAt i₁ zero x₁))
        (scaleMat (rowAlpha T i₁ t x₁)
          (matMul (T.DAt i₁ t x₁) (chainMat T i₁ (succ t) x₁)
            (T.dimAt (succ i₁) t x₁) (T.dimAt i₁ (succ t) x₁) (T.dimAt i₁ zero x₁))
          (T.dimAt (succ i₁) t x₁) (T.dimAt i₁ zero x₁))
        (T.dimAt (succ i₁) t x₁) (T.dimAt i₁ zero x₁) := Prf.hyp1
    have hComm₁ : Δ₀ ⊢[PRAAx] SquareCommutes T m₁ x₁ := by
      simpa only [Δ₀, m₁, x₁, Fm.shift, subst_SquareCommutes, Syn.shift] using hComm.shift.wk.wk
    have hBound : Δ₀ ⊢[PRAAx] lt (i₁ + k₁) m₁ := by
      simpa only [Δ₀, i₁, k₁, m₁, Fm.shift, subst_lt, PTm.subst_add, Syn.shift] using hik.shift.wk.wk
    have hsucc_ik : Δ₀ ⊢[PRAAx] lt (succ (i₁ + t)) m₁ := by
      have h1 := add_le_add_left i₁ ht
      have h2 := le_congr (add_succ i₁ t) (.eqRefl (i₁ + k₁)) h1
      exact le_trans (Order.succ_le_succ h2) hBound
    have ht_m : Δ₀ ⊢[PRAAx] lt t m₁ :=
      le_trans (Order.succ_le_succ (le_add_left t i₁)) (le_of_lt hsucc_ik)
    have hi_m : Δ₀ ⊢[PRAAx] lt i₁ m₁ :=
      le_trans (le_add_right (succ i₁) t) (le_congr (succ_add i₁ t).eqSymm (.eqRefl m₁) (le_of_lt hsucc_ik))
    have hSq := squareCommutes_at hComm₁ hi_m ht_m hsucc_ik
    have hLamS : Δ₀ ⊢[PRAAx] rationalEq (rowLam T i₁ (succ t) x₁)
        (multiply (T.lamAt i₁ t x₁) (rowLam T i₁ t x₁)) :=
      rationalEq_trans (rationalEq_of_eq (rowProd_succ (Γ := Δ₀) T.lam i₁ t x₁))
        (rationalEq_multiply_comm (Γ := Δ₀) (rowLam T i₁ t x₁) (T.lamAt i₁ t x₁))
    let DL₀ := matMul (T.DAt i₁ zero x₁) (T.LAt i₁ zero x₁)
      (T.dimAt (succ i₁) zero x₁) (T.dimAt i₁ one x₁) (T.dimAt i₁ zero x₁)
    let DX := matMul (T.DAt i₁ t x₁) (chainMat T i₁ (succ t) x₁)
      (T.dimAt (succ i₁) t x₁) (T.dimAt i₁ (succ t) x₁) (T.dimAt i₁ zero x₁)
    let DLX := matMul (T.DAt i₁ (succ t) x₁)
      (matMul (T.LAt i₁ (succ t) x₁) (chainMat T i₁ (succ t) x₁)
        (T.dimAt i₁ (succ (succ t)) x₁) (T.dimAt i₁ (succ t) x₁) (T.dimAt i₁ zero x₁))
      (T.dimAt (succ i₁) (succ t) x₁) (T.dimAt i₁ (succ (succ t)) x₁) (T.dimAt i₁ zero x₁)
    have L1 : Δ₀ ⊢[PRAAx] _ := scaleMat_congr_matEq hLamS
      (matMul_congr_left DL₀ (T.dimAt (succ i₁) (succ t) x₁) (T.dimAt (succ i₁) zero x₁)
        (T.dimAt i₁ zero x₁) (matEq_of_eq (chainMat_succ (Γ := Δ₀) T (succ i₁) t x₁)))
    have L2 : Δ₀ ⊢[PRAAx] _ := scaleMat_congr_matEq (rationalEq_refl (multiply (T.lamAt i₁ t x₁) (rowLam T i₁ t x₁)))
      (matMul_assoc (T.LAt (succ i₁) t x₁) (chainMat T (succ i₁) t x₁) DL₀
        (T.dimAt (succ i₁) (succ t) x₁) (T.dimAt (succ i₁) t x₁)
        (T.dimAt (succ i₁) zero x₁) (T.dimAt i₁ zero x₁))
    have L3 : Δ₀ ⊢[PRAAx] _ := matEq_symm (scaleMat_scaleMat (T.lamAt i₁ t x₁) (rowLam T i₁ t x₁)
      (matMul (T.LAt (succ i₁) t x₁) (matMul (chainMat T (succ i₁) t x₁) DL₀
          (T.dimAt (succ i₁) t x₁) (T.dimAt (succ i₁) zero x₁) (T.dimAt i₁ zero x₁))
        (T.dimAt (succ i₁) (succ t) x₁) (T.dimAt (succ i₁) t x₁) (T.dimAt i₁ zero x₁))
      (T.dimAt (succ i₁) (succ t) x₁) (T.dimAt i₁ zero x₁))
    have L4 : Δ₀ ⊢[PRAAx] _ := scaleMat_congr_matEq (rationalEq_refl (T.lamAt i₁ t x₁))
      (matEq_symm (scaleMat_mul_left (rowLam T i₁ t x₁) (T.LAt (succ i₁) t x₁)
        (matMul (chainMat T (succ i₁) t x₁) DL₀
          (T.dimAt (succ i₁) t x₁) (T.dimAt (succ i₁) zero x₁) (T.dimAt i₁ zero x₁))
        (T.dimAt (succ i₁) (succ t) x₁) (T.dimAt (succ i₁) t x₁) (T.dimAt i₁ zero x₁)))
    have L5 : Δ₀ ⊢[PRAAx] _ := scaleMat_congr_matEq (rationalEq_refl (T.lamAt i₁ t x₁))
      (matMul_congr_right (T.LAt (succ i₁) t x₁)
        (T.dimAt (succ i₁) (succ t) x₁) (T.dimAt (succ i₁) t x₁) (T.dimAt i₁ zero x₁) hih)
    have L6 : Δ₀ ⊢[PRAAx] _ := scaleMat_congr_matEq (rationalEq_refl (T.lamAt i₁ t x₁))
      (scaleMat_mul_left (rowAlpha T i₁ t x₁) (T.LAt (succ i₁) t x₁) DX
        (T.dimAt (succ i₁) (succ t) x₁) (T.dimAt (succ i₁) t x₁) (T.dimAt i₁ zero x₁))
    let LDX := matMul (T.LAt (succ i₁) t x₁) DX
      (T.dimAt (succ i₁) (succ t) x₁) (T.dimAt (succ i₁) t x₁) (T.dimAt i₁ zero x₁)
    have L7 : Δ₀ ⊢[PRAAx] _ := matEq_trans (scaleMat_scaleMat (T.lamAt i₁ t x₁) (rowAlpha T i₁ t x₁) LDX
        (T.dimAt (succ i₁) (succ t) x₁) (T.dimAt i₁ zero x₁))
      (matEq_trans (scaleMat_congr_matEq (rationalEq_multiply_comm (Γ := Δ₀) (T.lamAt i₁ t x₁) (rowAlpha T i₁ t x₁))
          (matEq_refl LDX (T.dimAt (succ i₁) (succ t) x₁) (T.dimAt i₁ zero x₁)))
        (matEq_symm (scaleMat_scaleMat (rowAlpha T i₁ t x₁) (T.lamAt i₁ t x₁) LDX
          (T.dimAt (succ i₁) (succ t) x₁) (T.dimAt i₁ zero x₁))))
    have L8 : Δ₀ ⊢[PRAAx] _ := scaleMat_congr_matEq (rationalEq_refl (rowAlpha T i₁ t x₁))
      (scaleMat_congr_matEq (rationalEq_refl (T.lamAt i₁ t x₁))
        (matEq_symm (matMul_assoc (T.LAt (succ i₁) t x₁) (T.DAt i₁ t x₁) (chainMat T i₁ (succ t) x₁)
          (T.dimAt (succ i₁) (succ t) x₁) (T.dimAt (succ i₁) t x₁)
          (T.dimAt i₁ (succ t) x₁) (T.dimAt i₁ zero x₁))))
    have L9 : Δ₀ ⊢[PRAAx] _ := scaleMat_congr_matEq (rationalEq_refl (rowAlpha T i₁ t x₁))
      (matEq_trans
        (matEq_symm (scaleMat_mul_right (T.lamAt i₁ t x₁)
          (matMul (T.LAt (succ i₁) t x₁) (T.DAt i₁ t x₁)
            (T.dimAt (succ i₁) (succ t) x₁) (T.dimAt (succ i₁) t x₁) (T.dimAt i₁ (succ t) x₁))
          (chainMat T i₁ (succ t) x₁)
          (T.dimAt (succ i₁) (succ t) x₁) (T.dimAt i₁ (succ t) x₁) (T.dimAt i₁ zero x₁)))
        (matMul_congr_left (chainMat T i₁ (succ t) x₁)
          (T.dimAt (succ i₁) (succ t) x₁) (T.dimAt i₁ (succ t) x₁) (T.dimAt i₁ zero x₁) hSq))
    have L10 : Δ₀ ⊢[PRAAx] _ := scaleMat_congr_matEq (rationalEq_refl (rowAlpha T i₁ t x₁))
      (matEq_trans
        (scaleMat_mul_right (T.alphaAt i₁ t x₁)
          (matMul (T.DAt i₁ (succ t) x₁) (T.LAt i₁ (succ t) x₁)
            (T.dimAt (succ i₁) (succ t) x₁) (T.dimAt i₁ (succ (succ t)) x₁) (T.dimAt i₁ (succ t) x₁))
          (chainMat T i₁ (succ t) x₁)
          (T.dimAt (succ i₁) (succ t) x₁) (T.dimAt i₁ (succ t) x₁) (T.dimAt i₁ zero x₁))
        (scaleMat_congr_matEq (rationalEq_refl (T.alphaAt i₁ t x₁))
          (matEq_trans
            (matMul_assoc (T.DAt i₁ (succ t) x₁) (T.LAt i₁ (succ t) x₁) (chainMat T i₁ (succ t) x₁)
              (T.dimAt (succ i₁) (succ t) x₁) (T.dimAt i₁ (succ (succ t)) x₁)
              (T.dimAt i₁ (succ t) x₁) (T.dimAt i₁ zero x₁))
            (matMul_congr_right (T.DAt i₁ (succ t) x₁)
              (T.dimAt (succ i₁) (succ t) x₁) (T.dimAt i₁ (succ (succ t)) x₁) (T.dimAt i₁ zero x₁)
              (matEq_symm (matEq_of_eq (chainMat_succ (Γ := Δ₀) T i₁ (succ t) x₁)))))))
    let DXsucc := matMul (T.DAt i₁ (succ t) x₁) (chainMat T i₁ (succ (succ t)) x₁)
      (T.dimAt (succ i₁) (succ t) x₁) (T.dimAt i₁ (succ (succ t)) x₁) (T.dimAt i₁ zero x₁)
    have L11 : Δ₀ ⊢[PRAAx] _ := matEq_trans
      (scaleMat_scaleMat (rowAlpha T i₁ t x₁) (T.alphaAt i₁ t x₁) DXsucc
        (T.dimAt (succ i₁) (succ t) x₁) (T.dimAt i₁ zero x₁))
      (scaleMat_congr_matEq
        (rationalEq_symm (rationalEq_of_eq (rowProd_succ (Γ := Δ₀) T.alpha i₁ t x₁)))
        (matEq_refl DXsucc (T.dimAt (succ i₁) (succ t) x₁) (T.dimAt i₁ zero x₁)))
    exact matEq_trans L1 (matEq_trans L2 (matEq_trans L3 (matEq_trans L4
      (matEq_trans L5 (matEq_trans L6 (matEq_trans L7 (matEq_trans L8
        (matEq_trans L9 (matEq_trans L10 L11)))))))))

/-- Cleared chain adjointness along row `i`:
`rowMu(i, k) · G(i, k+1) · X(i, k+1) · J(i) = rowKappa(i, k) · D(i, k)ᵀ · G(i+1, k) · X(i+1, k) · J(i+1)`. -/
theorem chainAdjoint_ind (T : LiftTriangle) (m x i k : PTm n)
    (hFirst : Γ ⊢[PRAAx] FirstAdjoint T m x)
    (hInter : Γ ⊢[PRAAx] AdjointIntertwines T m x)
    (hSqAdj : Γ ⊢[PRAAx] SquareAdjoint T m x)
    (hik : Γ ⊢[PRAAx] lt (i + k) m) :
    Γ ⊢[PRAAx] matEq
      (scaleMat (rowMu T i k x)
        (matMul (T.GAt i (succ k) x) (nodeBasis T i (succ k) x)
          (T.dimAt i (succ k) x) (T.dimAt i (succ k) x) (T.d₀At x))
        (T.dimAt i (succ k) x) (T.d₀At x))
      (scaleMat (rowKappa T i k x)
        (matMul (transpose (T.DAt i k x) (T.dimAt (succ i) k x) (T.dimAt i (succ k) x))
          (matMul (T.GAt (succ i) k x) (nodeBasis T (succ i) k x)
            (T.dimAt (succ i) k x) (T.dimAt (succ i) k x) (T.d₀At x))
          (T.dimAt i (succ k) x) (T.dimAt (succ i) k x) (T.d₀At x))
        (T.dimAt i (succ k) x) (T.d₀At x))
      (T.dimAt i (succ k) x) (T.d₀At x) := by
  let i₁ := Syn.shift i
  let x₁ := Syn.shift x
  let LHS : PTm (n + 1) := scaleMat (rowMu T i₁ (var 0) x₁)
    (matMul (T.GAt i₁ (succ (var 0)) x₁) (nodeBasis T i₁ (succ (var 0)) x₁)
      (T.dimAt i₁ (succ (var 0)) x₁) (T.dimAt i₁ (succ (var 0)) x₁) (T.d₀At x₁))
    (T.dimAt i₁ (succ (var 0)) x₁) (T.d₀At x₁)
  let RHS : PTm (n + 1) := scaleMat (rowKappa T i₁ (var 0) x₁)
    (matMul (transpose (T.DAt i₁ (var 0) x₁)
        (T.dimAt (succ i₁) (var 0) x₁) (T.dimAt i₁ (succ (var 0)) x₁))
      (matMul (T.GAt (succ i₁) (var 0) x₁) (nodeBasis T (succ i₁) (var 0) x₁)
        (T.dimAt (succ i₁) (var 0) x₁) (T.dimAt (succ i₁) (var 0) x₁) (T.d₀At x₁))
      (T.dimAt i₁ (succ (var 0)) x₁) (T.dimAt (succ i₁) (var 0) x₁) (T.d₀At x₁))
    (T.dimAt i₁ (succ (var 0)) x₁) (T.d₀At x₁)
  let M : PTm (n + 1) := T.dimAt i₁ (succ (var 0)) x₁
  let N : PTm (n + 1) := T.d₀At x₁
  refine binduct_upto_matEq k LHS RHS M N ?_ ?_ ?_
  · simp only [LHS, RHS, M, N, i₁, x₁, subst_matEq, subst_scaleMat, subst_rowMu, subst_rowKappa,
      subst_matMul, subst_transpose, subst_nodeBasis, LiftTriangle.subst_GAt, LiftTriangle.subst_DAt,
      LiftTriangle.subst_dimAt, LiftTriangle.subst_d₀At, PTm.subst_succ,
      Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift]
  · simp only [LHS, RHS, M, N, i₁, x₁, subst_matEq, subst_scaleMat, subst_rowMu, subst_rowKappa,
      subst_matMul, subst_transpose, subst_nodeBasis, LiftTriangle.subst_GAt, LiftTriangle.subst_DAt,
      LiftTriangle.subst_dimAt, LiftTriangle.subst_d₀At, PTm.subst_succ, PTm.subst_zero,
      Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift]
    have hi_m : Γ ⊢[PRAAx] lt i m :=
      le_trans (le_add_right (succ i) k) (le_congr (succ_add i k).eqSymm (.eqRefl m) hik)
    have hF := firstAdjoint_at hFirst hi_m
    have hX1 : Γ ⊢[PRAAx] matEq (nodeBasis T i one x)
        (matMul (T.LAt i zero x) (T.JAt i x) (T.dimAt i one x) (T.dimAt i zero x) (T.d₀At x))
        (T.dimAt i one x) (T.d₀At x) :=
      matMul_congr_left (T.JAt i x) (T.dimAt i one x) (T.dimAt i zero x) (T.d₀At x)
        (matEq_trans (matEq_of_eq (chainMat_succ (Γ := Γ) T i zero x))
          (matEq_trans (matMul_congr_right (T.LAt i zero x) (T.dimAt i one x)
            (T.dimAt i zero x) (T.dimAt i zero x) (matEq_of_eq (chainMat_zero (Γ := Γ) T i x)))
            (matMul_id_right (T.LAt i zero x) (T.dimAt i one x) (T.dimAt i zero x))))
    have hGL : Γ ⊢[PRAAx] _ := matMul_congr_right (T.GAt i one x)
      (T.dimAt i one x) (T.dimAt i one x) (T.d₀At x) hX1
    have hRHS : Γ ⊢[PRAAx] _ := matMul_congr_right
      (transpose (T.DAt i zero x) (T.dimAt (succ i) zero x) (T.dimAt i one x))
      (T.dimAt i one x) (T.dimAt (succ i) zero x) (T.d₀At x)
      (matMul_congr_right (T.GAt (succ i) zero x) (T.dimAt (succ i) zero x)
        (T.dimAt (succ i) zero x) (T.d₀At x) (nodeBasis_zero T (succ i) x))
    have hRA : Γ ⊢[PRAAx] _ := matEq_trans hRHS
      (matEq_symm (matMul_assoc (transpose (T.DAt i zero x) (T.dimAt (succ i) zero x) (T.dimAt i one x))
        (T.GAt (succ i) zero x) (T.JAt (succ i) x)
        (T.dimAt i one x) (T.dimAt (succ i) zero x) (T.dimAt (succ i) zero x) (T.d₀At x)))
    have hBody := matEq_trans hGL (matEq_trans hF (matEq_symm hRA))
    have eL := matEq_trans (scaleMat_congr_matEq (rationalEq_of_eq (rowProd_zero (Γ := Γ) T.mu i x)) hBody)
      (scaleMat_one _ (T.dimAt i one x) (T.d₀At x))
    have eR := scaleMat_one (Γ := Γ) (matMul (transpose (T.DAt i zero x) (T.dimAt (succ i) zero x) (T.dimAt i one x))
        (matMul (T.GAt (succ i) zero x) (nodeBasis T (succ i) zero x)
          (T.dimAt (succ i) zero x) (T.dimAt (succ i) zero x) (T.d₀At x))
        (T.dimAt i one x) (T.dimAt (succ i) zero x) (T.d₀At x)) (T.dimAt i one x) (T.d₀At x)
    have eR' := matEq_trans (scaleMat_congr_matEq (rationalEq_of_eq (rowProd_zero (Γ := Γ) T.kappa i x))
        (matEq_refl _ (T.dimAt i one x) (T.d₀At x))) eR
    exact matEq_trans eL (matEq_symm eR')
  · simp only [LHS, RHS, M, N, i₁, x₁, subst_matEq, subst_scaleMat, subst_rowMu, subst_rowKappa,
      subst_matMul, subst_transpose, subst_nodeBasis, LiftTriangle.subst_GAt, LiftTriangle.subst_DAt,
      LiftTriangle.subst_dimAt, LiftTriangle.subst_d₀At, PTm.subst_succ, PTm.subst_zero,
      Syn.subst_var, Syn.repl_zero, subst_repl_shift]
    let t : PTm (n + 1) := var 0
    let k₁ := Syn.shift k
    let m₁ := Syn.shift m
    let Δ₀ := lt t k₁ :: matEq
      (scaleMat (rowMu T i₁ t x₁)
        (matMul (T.GAt i₁ (succ t) x₁) (nodeBasis T i₁ (succ t) x₁)
          (T.dimAt i₁ (succ t) x₁) (T.dimAt i₁ (succ t) x₁) (T.d₀At x₁))
        (T.dimAt i₁ (succ t) x₁) (T.d₀At x₁))
      (scaleMat (rowKappa T i₁ t x₁)
        (matMul (transpose (T.DAt i₁ t x₁) (T.dimAt (succ i₁) t x₁) (T.dimAt i₁ (succ t) x₁))
          (matMul (T.GAt (succ i₁) t x₁) (nodeBasis T (succ i₁) t x₁)
            (T.dimAt (succ i₁) t x₁) (T.dimAt (succ i₁) t x₁) (T.d₀At x₁))
          (T.dimAt i₁ (succ t) x₁) (T.dimAt (succ i₁) t x₁) (T.d₀At x₁))
        (T.dimAt i₁ (succ t) x₁) (T.d₀At x₁))
      (T.dimAt i₁ (succ t) x₁) (T.d₀At x₁) :: Γ.map Fm.shift
    have ht : Δ₀ ⊢[PRAAx] lt t k₁ := Prf.hyp0
    have hih : Δ₀ ⊢[PRAAx] matEq
        (scaleMat (rowMu T i₁ t x₁)
          (matMul (T.GAt i₁ (succ t) x₁) (nodeBasis T i₁ (succ t) x₁)
            (T.dimAt i₁ (succ t) x₁) (T.dimAt i₁ (succ t) x₁) (T.d₀At x₁))
          (T.dimAt i₁ (succ t) x₁) (T.d₀At x₁))
        (scaleMat (rowKappa T i₁ t x₁)
          (matMul (transpose (T.DAt i₁ t x₁) (T.dimAt (succ i₁) t x₁) (T.dimAt i₁ (succ t) x₁))
            (matMul (T.GAt (succ i₁) t x₁) (nodeBasis T (succ i₁) t x₁)
              (T.dimAt (succ i₁) t x₁) (T.dimAt (succ i₁) t x₁) (T.d₀At x₁))
            (T.dimAt i₁ (succ t) x₁) (T.dimAt (succ i₁) t x₁) (T.d₀At x₁))
          (T.dimAt i₁ (succ t) x₁) (T.d₀At x₁))
        (T.dimAt i₁ (succ t) x₁) (T.d₀At x₁) := Prf.hyp1
    have hInter₁ : Δ₀ ⊢[PRAAx] AdjointIntertwines T m₁ x₁ := by
      simpa only [Δ₀, m₁, x₁, Fm.shift, subst_AdjointIntertwines, Syn.shift] using hInter.shift.wk.wk
    have hSqAdj₁ : Δ₀ ⊢[PRAAx] SquareAdjoint T m₁ x₁ := by
      simpa only [Δ₀, m₁, x₁, Fm.shift, subst_SquareAdjoint, Syn.shift] using hSqAdj.shift.wk.wk
    have hBound : Δ₀ ⊢[PRAAx] lt (i₁ + k₁) m₁ := by
      simpa only [Δ₀, i₁, k₁, m₁, Fm.shift, subst_lt, PTm.subst_add, Syn.shift] using hik.shift.wk.wk
    have hsucc_ik : Δ₀ ⊢[PRAAx] lt (succ (i₁ + t)) m₁ := by
      have h1 := add_le_add_left i₁ ht
      exact le_trans (Order.succ_le_succ (le_congr (add_succ i₁ t) (.eqRefl (i₁ + k₁)) h1)) hBound
    have ht_m : Δ₀ ⊢[PRAAx] lt t m₁ :=
      le_trans (Order.succ_le_succ (le_add_left t i₁)) (le_of_lt hsucc_ik)
    have hi_m : Δ₀ ⊢[PRAAx] lt i₁ m₁ :=
      le_trans (le_add_right (succ i₁) t) (le_congr (succ_add i₁ t).eqSymm (.eqRefl m₁) (le_of_lt hsucc_ik))
    have hIn := adjointIntertwines_at hInter₁ hi_m ht_m hsucc_ik
    have hSA := squareAdjoint_at hSqAdj₁ hi_m ht_m hsucc_ik
    have hMuS : Δ₀ ⊢[PRAAx] rationalEq (rowMu T i₁ (succ t) x₁)
        (multiply (T.muAt i₁ t x₁) (rowMu T i₁ t x₁)) :=
      rationalEq_trans (rationalEq_of_eq (rowProd_succ (Γ := Δ₀) T.mu i₁ t x₁))
        (rationalEq_multiply_comm (Γ := Δ₀) (rowMu T i₁ t x₁) (T.muAt i₁ t x₁))
    have hNB_i : Δ₀ ⊢[PRAAx] matEq (nodeBasis T i₁ (succ (succ t)) x₁)
        (matMul (T.LAt i₁ (succ t) x₁) (nodeBasis T i₁ (succ t) x₁)
          (T.dimAt i₁ (succ (succ t)) x₁) (T.dimAt i₁ (succ t) x₁) (T.d₀At x₁))
        (T.dimAt i₁ (succ (succ t)) x₁) (T.d₀At x₁) :=
      matEq_trans
        (matMul_congr_left (T.JAt i₁ x₁) (T.dimAt i₁ (succ (succ t)) x₁) (T.dimAt i₁ zero x₁) (T.d₀At x₁)
          (matEq_of_eq (chainMat_succ (Γ := Δ₀) T i₁ (succ t) x₁)))
        (matMul_assoc (T.LAt i₁ (succ t) x₁) (chainMat T i₁ (succ t) x₁) (T.JAt i₁ x₁)
          (T.dimAt i₁ (succ (succ t)) x₁) (T.dimAt i₁ (succ t) x₁) (T.dimAt i₁ zero x₁) (T.d₀At x₁))
    have hNB_si : Δ₀ ⊢[PRAAx] matEq (nodeBasis T (succ i₁) (succ t) x₁)
        (matMul (T.LAt (succ i₁) t x₁) (nodeBasis T (succ i₁) t x₁)
          (T.dimAt (succ i₁) (succ t) x₁) (T.dimAt (succ i₁) t x₁) (T.d₀At x₁))
        (T.dimAt (succ i₁) (succ t) x₁) (T.d₀At x₁) :=
      matEq_trans
        (matMul_congr_left (T.JAt (succ i₁) x₁) (T.dimAt (succ i₁) (succ t) x₁)
          (T.dimAt (succ i₁) zero x₁) (T.d₀At x₁) (matEq_of_eq (chainMat_succ (Γ := Δ₀) T (succ i₁) t x₁)))
        (matMul_assoc (T.LAt (succ i₁) t x₁) (chainMat T (succ i₁) t x₁) (T.JAt (succ i₁) x₁)
          (T.dimAt (succ i₁) (succ t) x₁) (T.dimAt (succ i₁) t x₁) (T.dimAt (succ i₁) zero x₁) (T.d₀At x₁))
    let LadjT := transpose (T.LadjAt i₁ (succ t) x₁) (T.dimAt i₁ (succ t) x₁) (T.dimAt i₁ (succ (succ t)) x₁)
    let GX_i := matMul (T.GAt i₁ (succ t) x₁) (nodeBasis T i₁ (succ t) x₁)
      (T.dimAt i₁ (succ t) x₁) (T.dimAt i₁ (succ t) x₁) (T.d₀At x₁)
    let GX_si := matMul (T.GAt (succ i₁) t x₁) (nodeBasis T (succ i₁) t x₁)
      (T.dimAt (succ i₁) t x₁) (T.dimAt (succ i₁) t x₁) (T.d₀At x₁)
    let Ladj_DT_G := matMul
      (matMul LadjT (transpose (T.DAt i₁ t x₁) (T.dimAt (succ i₁) t x₁) (T.dimAt i₁ (succ t) x₁))
        (T.dimAt i₁ (succ (succ t)) x₁) (T.dimAt i₁ (succ t) x₁) (T.dimAt (succ i₁) t x₁))
      (T.GAt (succ i₁) t x₁)
      (T.dimAt i₁ (succ (succ t)) x₁) (T.dimAt (succ i₁) t x₁) (T.dimAt (succ i₁) t x₁)
    let Ladj_DT_GX := matMul LadjT
      (matMul (transpose (T.DAt i₁ t x₁) (T.dimAt (succ i₁) t x₁) (T.dimAt i₁ (succ t) x₁))
        GX_si (T.dimAt i₁ (succ t) x₁) (T.dimAt (succ i₁) t x₁) (T.d₀At x₁))
      (T.dimAt i₁ (succ (succ t)) x₁) (T.dimAt i₁ (succ t) x₁) (T.d₀At x₁)
    let DT_G_L_X := matMul
      (transpose (T.DAt i₁ (succ t) x₁) (T.dimAt (succ i₁) (succ t) x₁) (T.dimAt i₁ (succ (succ t)) x₁))
      (matMul (T.GAt (succ i₁) (succ t) x₁) (nodeBasis T (succ i₁) (succ t) x₁)
        (T.dimAt (succ i₁) (succ t) x₁) (T.dimAt (succ i₁) (succ t) x₁) (T.d₀At x₁))
      (T.dimAt i₁ (succ (succ t)) x₁) (T.dimAt (succ i₁) (succ t) x₁) (T.d₀At x₁)
    have L1 : Δ₀ ⊢[PRAAx] _ := scaleMat_congr_matEq hMuS
      (matMul_congr_right (T.GAt i₁ (succ (succ t)) x₁)
        (T.dimAt i₁ (succ (succ t)) x₁) (T.dimAt i₁ (succ (succ t)) x₁) (T.d₀At x₁) hNB_i)
    have L2 : Δ₀ ⊢[PRAAx] _ := scaleMat_congr_matEq (rationalEq_refl (multiply (T.muAt i₁ t x₁) (rowMu T i₁ t x₁)))
      (matEq_symm (matMul_assoc (T.GAt i₁ (succ (succ t)) x₁) (T.LAt i₁ (succ t) x₁)
        (nodeBasis T i₁ (succ t) x₁)
        (T.dimAt i₁ (succ (succ t)) x₁) (T.dimAt i₁ (succ (succ t)) x₁)
        (T.dimAt i₁ (succ t) x₁) (T.d₀At x₁)))
    have L3 : Δ₀ ⊢[PRAAx] _ := scaleMat_congr_matEq (rationalEq_refl (multiply (T.muAt i₁ t x₁) (rowMu T i₁ t x₁)))
      (matMul_congr_left (nodeBasis T i₁ (succ t) x₁)
        (T.dimAt i₁ (succ (succ t)) x₁) (T.dimAt i₁ (succ t) x₁) (T.d₀At x₁) hIn)
    have L4 : Δ₀ ⊢[PRAAx] _ := scaleMat_congr_matEq (rationalEq_refl (multiply (T.muAt i₁ t x₁) (rowMu T i₁ t x₁)))
      (matMul_assoc LadjT (T.GAt i₁ (succ t) x₁) (nodeBasis T i₁ (succ t) x₁)
        (T.dimAt i₁ (succ (succ t)) x₁) (T.dimAt i₁ (succ t) x₁)
        (T.dimAt i₁ (succ t) x₁) (T.d₀At x₁))
    have L5 : Δ₀ ⊢[PRAAx] _ := matEq_symm (scaleMat_scaleMat (T.muAt i₁ t x₁) (rowMu T i₁ t x₁)
      (matMul LadjT GX_i (T.dimAt i₁ (succ (succ t)) x₁) (T.dimAt i₁ (succ t) x₁) (T.d₀At x₁))
      (T.dimAt i₁ (succ (succ t)) x₁) (T.d₀At x₁))
    have L6 : Δ₀ ⊢[PRAAx] _ := scaleMat_congr_matEq (rationalEq_refl (T.muAt i₁ t x₁))
      (matEq_symm (scaleMat_mul_left (rowMu T i₁ t x₁) LadjT GX_i
        (T.dimAt i₁ (succ (succ t)) x₁) (T.dimAt i₁ (succ t) x₁) (T.d₀At x₁)))
    have L7 : Δ₀ ⊢[PRAAx] _ := scaleMat_congr_matEq (rationalEq_refl (T.muAt i₁ t x₁))
      (matMul_congr_right LadjT (T.dimAt i₁ (succ (succ t)) x₁) (T.dimAt i₁ (succ t) x₁) (T.d₀At x₁) hih)
    have L8 : Δ₀ ⊢[PRAAx] _ := scaleMat_congr_matEq (rationalEq_refl (T.muAt i₁ t x₁))
      (scaleMat_mul_left (rowKappa T i₁ t x₁) LadjT
        (matMul (transpose (T.DAt i₁ t x₁) (T.dimAt (succ i₁) t x₁) (T.dimAt i₁ (succ t) x₁))
          GX_si (T.dimAt i₁ (succ t) x₁) (T.dimAt (succ i₁) t x₁) (T.d₀At x₁))
        (T.dimAt i₁ (succ (succ t)) x₁) (T.dimAt i₁ (succ t) x₁) (T.d₀At x₁))
    have L9 : Δ₀ ⊢[PRAAx] _ := matEq_trans
      (scaleMat_scaleMat (T.muAt i₁ t x₁) (rowKappa T i₁ t x₁) Ladj_DT_GX
        (T.dimAt i₁ (succ (succ t)) x₁) (T.d₀At x₁))
      (matEq_trans
        (scaleMat_congr_matEq (rationalEq_multiply_comm (Γ := Δ₀) (T.muAt i₁ t x₁) (rowKappa T i₁ t x₁))
          (matEq_refl Ladj_DT_GX (T.dimAt i₁ (succ (succ t)) x₁) (T.d₀At x₁)))
        (matEq_symm (scaleMat_scaleMat (rowKappa T i₁ t x₁) (T.muAt i₁ t x₁) Ladj_DT_GX
          (T.dimAt i₁ (succ (succ t)) x₁) (T.d₀At x₁))))
    have L10 : Δ₀ ⊢[PRAAx] _ := scaleMat_congr_matEq (rationalEq_refl (rowKappa T i₁ t x₁))
      (scaleMat_congr_matEq (rationalEq_refl (T.muAt i₁ t x₁))
        (matEq_trans
          (matEq_symm (matMul_assoc LadjT
            (transpose (T.DAt i₁ t x₁) (T.dimAt (succ i₁) t x₁) (T.dimAt i₁ (succ t) x₁))
            GX_si (T.dimAt i₁ (succ (succ t)) x₁) (T.dimAt i₁ (succ t) x₁)
            (T.dimAt (succ i₁) t x₁) (T.d₀At x₁)))
          (matEq_symm (matMul_assoc
            (matMul LadjT
              (transpose (T.DAt i₁ t x₁) (T.dimAt (succ i₁) t x₁) (T.dimAt i₁ (succ t) x₁))
              (T.dimAt i₁ (succ (succ t)) x₁) (T.dimAt i₁ (succ t) x₁) (T.dimAt (succ i₁) t x₁))
            (T.GAt (succ i₁) t x₁) (nodeBasis T (succ i₁) t x₁)
            (T.dimAt i₁ (succ (succ t)) x₁) (T.dimAt (succ i₁) t x₁) (T.dimAt (succ i₁) t x₁) (T.d₀At x₁)))))
    have L11 : Δ₀ ⊢[PRAAx] _ := scaleMat_congr_matEq (rationalEq_refl (rowKappa T i₁ t x₁))
      (matEq_trans
        (matEq_symm (scaleMat_mul_right (T.muAt i₁ t x₁) Ladj_DT_G (nodeBasis T (succ i₁) t x₁)
          (T.dimAt i₁ (succ (succ t)) x₁) (T.dimAt (succ i₁) t x₁) (T.d₀At x₁)))
        (matMul_congr_left (nodeBasis T (succ i₁) t x₁)
          (T.dimAt i₁ (succ (succ t)) x₁) (T.dimAt (succ i₁) t x₁) (T.d₀At x₁) hSA))
    have L12 : Δ₀ ⊢[PRAAx] _ := scaleMat_congr_matEq (rationalEq_refl (rowKappa T i₁ t x₁))
      (scaleMat_mul_right (T.kappaAt i₁ t x₁)
        (matMul (transpose (T.DAt i₁ (succ t) x₁)
            (T.dimAt (succ i₁) (succ t) x₁) (T.dimAt i₁ (succ (succ t)) x₁))
          (matMul (T.GAt (succ i₁) (succ t) x₁) (T.LAt (succ i₁) t x₁)
            (T.dimAt (succ i₁) (succ t) x₁) (T.dimAt (succ i₁) (succ t) x₁) (T.dimAt (succ i₁) t x₁))
          (T.dimAt i₁ (succ (succ t)) x₁) (T.dimAt (succ i₁) (succ t) x₁) (T.dimAt (succ i₁) t x₁))
        (nodeBasis T (succ i₁) t x₁)
        (T.dimAt i₁ (succ (succ t)) x₁) (T.dimAt (succ i₁) t x₁) (T.d₀At x₁))
    have L13 : Δ₀ ⊢[PRAAx] _ := scaleMat_congr_matEq (rationalEq_refl (rowKappa T i₁ t x₁))
      (scaleMat_congr_matEq (rationalEq_refl (T.kappaAt i₁ t x₁))
        (matEq_trans
          (matMul_assoc
            (transpose (T.DAt i₁ (succ t) x₁) (T.dimAt (succ i₁) (succ t) x₁) (T.dimAt i₁ (succ (succ t)) x₁))
            (matMul (T.GAt (succ i₁) (succ t) x₁) (T.LAt (succ i₁) t x₁)
              (T.dimAt (succ i₁) (succ t) x₁) (T.dimAt (succ i₁) (succ t) x₁) (T.dimAt (succ i₁) t x₁))
            (nodeBasis T (succ i₁) t x₁)
            (T.dimAt i₁ (succ (succ t)) x₁) (T.dimAt (succ i₁) (succ t) x₁)
            (T.dimAt (succ i₁) t x₁) (T.d₀At x₁))
          (matMul_congr_right
            (transpose (T.DAt i₁ (succ t) x₁) (T.dimAt (succ i₁) (succ t) x₁) (T.dimAt i₁ (succ (succ t)) x₁))
            (T.dimAt i₁ (succ (succ t)) x₁) (T.dimAt (succ i₁) (succ t) x₁) (T.d₀At x₁)
            (matEq_trans
              (matMul_assoc (T.GAt (succ i₁) (succ t) x₁) (T.LAt (succ i₁) t x₁)
                (nodeBasis T (succ i₁) t x₁)
                (T.dimAt (succ i₁) (succ t) x₁) (T.dimAt (succ i₁) (succ t) x₁)
                (T.dimAt (succ i₁) t x₁) (T.d₀At x₁))
              (matMul_congr_right (T.GAt (succ i₁) (succ t) x₁)
                (T.dimAt (succ i₁) (succ t) x₁) (T.dimAt (succ i₁) (succ t) x₁) (T.d₀At x₁)
                (matEq_symm hNB_si))))))
    have L14 : Δ₀ ⊢[PRAAx] _ := matEq_trans
      (scaleMat_scaleMat (rowKappa T i₁ t x₁) (T.kappaAt i₁ t x₁) DT_G_L_X
        (T.dimAt i₁ (succ (succ t)) x₁) (T.d₀At x₁))
      (scaleMat_congr_matEq
        (rationalEq_symm (rationalEq_of_eq (rowProd_succ (Γ := Δ₀) T.kappa i₁ t x₁)))
        (matEq_refl DT_G_L_X (T.dimAt i₁ (succ (succ t)) x₁) (T.d₀At x₁)))
    exact matEq_trans L1 (matEq_trans L2 (matEq_trans L3 (matEq_trans L4
      (matEq_trans L5 (matEq_trans L6 (matEq_trans L7 (matEq_trans L8
        (matEq_trans L9 (matEq_trans L10 (matEq_trans L11 (matEq_trans L12
          (matEq_trans L13 L14))))))))))))

/-! ## Section 3: Row-to-Row Gram Step, Stem Self-Adjointness, and Triangle Exchange -/

/-- Row-to-row Gram step:
`(rowAlpha(i, k) · rowMu(i, k)) · M(i, k+1) = (rowLam(i, k) · rowKappa(i, k)) · S(i)ᵀ · M(i+1, k)`. -/
theorem gram_chain_succ (T : LiftTriangle) (m x i k : PTm n)
    (hFirst : Γ ⊢[PRAAx] FirstAdjoint T m x)
    (hStem : Γ ⊢[PRAAx] StemIdentity T m x)
    (hComm : Γ ⊢[PRAAx] SquareCommutes T m x)
    (hInter : Γ ⊢[PRAAx] AdjointIntertwines T m x)
    (hSqAdj : Γ ⊢[PRAAx] SquareAdjoint T m x)
    (hik : Γ ⊢[PRAAx] lt (i + k) m) :
    Γ ⊢[PRAAx] matEq
      (scaleMat (multiply (rowAlpha T i k x) (rowMu T i k x))
        (nodeGram T i (succ k) x) (T.d₀At x) (T.d₀At x))
      (scaleMat (multiply (rowLam T i k x) (rowKappa T i k x))
        (matMul (transpose (T.SAt i x) (T.d₀At x) (T.d₀At x))
          (nodeGram T (succ i) k x) (T.d₀At x) (T.d₀At x) (T.d₀At x))
        (T.d₀At x) (T.d₀At x))
      (T.d₀At x) (T.d₀At x) := by
  have hi_m : Γ ⊢[PRAAx] lt i m :=
    le_trans (le_add_right (succ i) k) (le_congr (succ_add i k).eqSymm (.eqRefl m) hik)
  have hCC := chainCommutes_ind T m x i k hComm hik
  have hCA := chainAdjoint_ind T m x i k hFirst hInter hSqAdj hik
  have hSt := stemIdentity_at hStem hi_m
  let B_i := nodeBasis T i (succ k) x
  let B_si := nodeBasis T (succ i) k x
  let G_si := T.GAt (succ i) k x
  let d_k1 := T.dimAt i (succ k) x
  let d_sik := T.dimAt (succ i) k x
  let d0 := T.d₀At x
  let BT_DT_G_B := matMul
    (matMul (transpose B_i d_k1 d0) (transpose (T.DAt i k x) d_sik d_k1) d0 d_k1 d_sik)
    (matMul G_si B_si d_sik d_sik d0) d0 d_sik d0
  let BT_DT_G_B_mid := matMul (transpose B_i d_k1 d0)
    (matMul (transpose (T.DAt i k x) d_sik d_k1) (matMul G_si B_si d_sik d_sik d0) d_k1 d_sik d0)
    d0 d_k1 d0
  let ST_BT_G_B := matMul
    (matMul (transpose (T.SAt i x) d0 d0) (transpose B_si d_sik d0) d0 d0 d_sik)
    (matMul G_si B_si d_sik d_sik d0) d0 d_sik d0
  have s1 : Γ ⊢[PRAAx] _ := scaleMat_congr_matEq
    (rationalEq_refl (multiply (rowAlpha T i k x) (rowMu T i k x)))
    (metricGram_split (T.GAt i (succ k) x) B_i d_k1 d0)
  have s2 : Γ ⊢[PRAAx] _ := matEq_symm (scaleMat_scaleMat (rowAlpha T i k x) (rowMu T i k x)
    (matMul (transpose B_i d_k1 d0) (matMul (T.GAt i (succ k) x) B_i d_k1 d_k1 d0) d0 d_k1 d0) d0 d0)
  have s3 : Γ ⊢[PRAAx] _ := scaleMat_congr_matEq (rationalEq_refl (rowAlpha T i k x))
    (matEq_symm (scaleMat_mul_left (rowMu T i k x) (transpose B_i d_k1 d0)
      (matMul (T.GAt i (succ k) x) B_i d_k1 d_k1 d0) d0 d_k1 d0))
  have s4 : Γ ⊢[PRAAx] _ := scaleMat_congr_matEq (rationalEq_refl (rowAlpha T i k x))
    (matMul_congr_right (transpose B_i d_k1 d0) d0 d_k1 d0 hCA)
  have s5 : Γ ⊢[PRAAx] _ := scaleMat_congr_matEq (rationalEq_refl (rowAlpha T i k x))
    (scaleMat_mul_left (rowKappa T i k x) (transpose B_i d_k1 d0)
      (matMul (transpose (T.DAt i k x) d_sik d_k1) (matMul G_si B_si d_sik d_sik d0) d_k1 d_sik d0)
      d0 d_k1 d0)
  have s6 : Γ ⊢[PRAAx] _ := matEq_trans (scaleMat_scaleMat (rowAlpha T i k x) (rowKappa T i k x) BT_DT_G_B_mid d0 d0)
    (matEq_trans (scaleMat_congr_matEq (rationalEq_multiply_comm (Γ := Γ) (rowAlpha T i k x) (rowKappa T i k x))
        (matEq_refl BT_DT_G_B_mid d0 d0))
      (matEq_symm (scaleMat_scaleMat (rowKappa T i k x) (rowAlpha T i k x) BT_DT_G_B_mid d0 d0)))
  have s7 : Γ ⊢[PRAAx] _ := scaleMat_congr_matEq (rationalEq_refl (rowKappa T i k x))
    (scaleMat_congr_matEq (rationalEq_refl (rowAlpha T i k x))
      (matEq_symm (matMul_assoc (transpose B_i d_k1 d0) (transpose (T.DAt i k x) d_sik d_k1)
        (matMul G_si B_si d_sik d_sik d0) d0 d_k1 d_sik d0)))
  have hDB : Γ ⊢[PRAAx] matEq
      (scaleMat (rowAlpha T i k x) (matMul (T.DAt i k x) B_i d_sik d_k1 d0) d_sik d0)
      (scaleMat (rowLam T i k x) (matMul B_si (T.SAt i x) d_sik d0 d0) d_sik d0) d_sik d0 := by
    have a1 : Γ ⊢[PRAAx] _ := scaleMat_congr_matEq (rationalEq_refl (rowAlpha T i k x))
      (matEq_symm (matMul_assoc (T.DAt i k x) (chainMat T i (succ k) x) (T.JAt i x)
        d_sik d_k1 (T.dimAt i zero x) d0))
    have a2 : Γ ⊢[PRAAx] _ := matEq_trans
      (matEq_symm (scaleMat_mul_right (rowAlpha T i k x)
        (matMul (T.DAt i k x) (chainMat T i (succ k) x) d_sik d_k1 (T.dimAt i zero x))
        (T.JAt i x) d_sik (T.dimAt i zero x) d0))
      (matMul_congr_left (T.JAt i x) d_sik (T.dimAt i zero x) d0 (matEq_symm hCC))
    have a3 : Γ ⊢[PRAAx] _ := matEq_trans
      (scaleMat_mul_right (rowLam T i k x)
        (matMul (chainMat T (succ i) k x)
          (matMul (T.DAt i zero x) (T.LAt i zero x) (T.dimAt (succ i) zero x) (T.dimAt i one x) (T.dimAt i zero x))
          d_sik (T.dimAt (succ i) zero x) (T.dimAt i zero x))
        (T.JAt i x) d_sik (T.dimAt i zero x) d0)
      (scaleMat_congr_matEq (rationalEq_refl (rowLam T i k x))
        (matMul_assoc (chainMat T (succ i) k x)
          (matMul (T.DAt i zero x) (T.LAt i zero x) (T.dimAt (succ i) zero x) (T.dimAt i one x) (T.dimAt i zero x))
          (T.JAt i x) d_sik (T.dimAt (succ i) zero x) (T.dimAt i zero x) d0))
    have a4 : Γ ⊢[PRAAx] _ := scaleMat_congr_matEq (rationalEq_refl (rowLam T i k x))
      (matMul_congr_right (chainMat T (succ i) k x) d_sik (T.dimAt (succ i) zero x) d0 hSt)
    have a5 : Γ ⊢[PRAAx] _ := scaleMat_congr_matEq (rationalEq_refl (rowLam T i k x))
      (matEq_symm (matMul_assoc (chainMat T (succ i) k x) (T.JAt (succ i) x) (T.SAt i x)
        d_sik (T.dimAt (succ i) zero x) d0 d0))
    exact matEq_trans a1 (matEq_trans a2 (matEq_trans a3 (matEq_trans a4 a5)))
  have hT_DB : Γ ⊢[PRAAx] matEq
      (scaleMat (rowAlpha T i k x)
        (matMul (transpose B_i d_k1 d0) (transpose (T.DAt i k x) d_sik d_k1) d0 d_k1 d_sik) d0 d_sik)
      (scaleMat (rowLam T i k x)
        (matMul (transpose (T.SAt i x) d0 d0) (transpose B_si d_sik d0) d0 d0 d_sik) d0 d_sik)
      d0 d_sik := by
    have t1 : Γ ⊢[PRAAx] _ := matEq_trans (transpose_scaleMat (rowAlpha T i k x)
        (matMul (T.DAt i k x) B_i d_sik d_k1 d0) d_sik d0)
      (scaleMat_congr_matEq (rationalEq_refl (rowAlpha T i k x))
        (transpose_matMul (T.DAt i k x) B_i d_sik d_k1 d0))
    have t2 : Γ ⊢[PRAAx] _ := matEq_trans (transpose_scaleMat (rowLam T i k x)
        (matMul B_si (T.SAt i x) d_sik d0 d0) d_sik d0)
      (scaleMat_congr_matEq (rationalEq_refl (rowLam T i k x))
        (transpose_matMul B_si (T.SAt i x) d_sik d0 d0))
    exact matEq_trans (matEq_symm t1) (matEq_trans (transpose_congr_matEq hDB) t2)
  have s8 : Γ ⊢[PRAAx] _ := scaleMat_congr_matEq (rationalEq_refl (rowKappa T i k x))
    (matEq_trans (matEq_symm (scaleMat_mul_right (rowAlpha T i k x)
        (matMul (transpose B_i d_k1 d0) (transpose (T.DAt i k x) d_sik d_k1) d0 d_k1 d_sik)
        (matMul G_si B_si d_sik d_sik d0) d0 d_sik d0))
      (matMul_congr_left (matMul G_si B_si d_sik d_sik d0) d0 d_sik d0 hT_DB))
  have s9 : Γ ⊢[PRAAx] _ := scaleMat_congr_matEq (rationalEq_refl (rowKappa T i k x))
    (scaleMat_mul_right (rowLam T i k x)
      (matMul (transpose (T.SAt i x) d0 d0) (transpose B_si d_sik d0) d0 d0 d_sik)
      (matMul G_si B_si d_sik d_sik d0) d0 d_sik d0)
  have s10 : Γ ⊢[PRAAx] _ := matEq_trans (scaleMat_scaleMat (rowKappa T i k x) (rowLam T i k x) ST_BT_G_B d0 d0)
    (scaleMat_congr_matEq (rationalEq_multiply_comm (Γ := Γ) (rowKappa T i k x) (rowLam T i k x))
      (matEq_refl ST_BT_G_B d0 d0))
  have s11 : Γ ⊢[PRAAx] _ := scaleMat_congr_matEq (rationalEq_refl (multiply (rowLam T i k x) (rowKappa T i k x)))
    (matEq_trans (matMul_assoc (transpose (T.SAt i x) d0 d0) (transpose B_si d_sik d0)
        (matMul G_si B_si d_sik d_sik d0) d0 d0 d_sik d0)
      (matMul_congr_right (transpose (T.SAt i x) d0 d0) d0 d0 d0
        (matEq_symm (metricGram_split G_si B_si d_sik d0))))
  exact matEq_trans s1 (matEq_trans s2 (matEq_trans s3 (matEq_trans s4
    (matEq_trans s5 (matEq_trans s6 (matEq_trans s7 (matEq_trans s8
      (matEq_trans s9 (matEq_trans s10 s11)))))))))

/-- Single-lift Gram matrix equals `S(i)ᵀ G₀` at step `i < m`. -/
theorem stem_metricGram_eq (T : LiftTriangle) (m x i : PTm n)
    (hBase : Γ ⊢[PRAAx] BaseIsometry T m x)
    (hFirst : Γ ⊢[PRAAx] FirstAdjoint T m x)
    (hStem : Γ ⊢[PRAAx] StemIdentity T m x)
    (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] matEq (singleLiftGram T i x)
      (matMul (transpose (T.SAt i x) (T.d₀At x) (T.d₀At x)) (T.G₀At x)
        (T.d₀At x) (T.d₀At x) (T.d₀At x))
      (T.d₀At x) (T.d₀At x) := by
  have hi_succ : Γ ⊢[PRAAx] lt (succ i) (succ m) := Order.succ_le_succ hi
  have hB := baseIsometry_at hBase hi_succ
  have hF := firstAdjoint_at hFirst hi
  have hSt := stemIdentity_at hStem hi
  let LJ := matMul (T.LAt i zero x) (T.JAt i x) (T.dimAt i one x) (T.dimAt i zero x) (T.d₀At x)
  let D_i := T.DAt i zero x
  let d1 := T.dimAt i one x
  let d0_i1 := T.dimAt (succ i) zero x
  let d0 := T.d₀At x
  have p1 : Γ ⊢[PRAAx] _ := metricGram_split (T.GAt i one x) LJ d1 d0
  have p2 : Γ ⊢[PRAAx] _ := matMul_congr_right (transpose LJ d1 d0) d0 d1 d0 hF
  have p3 : Γ ⊢[PRAAx] _ := matEq_symm (matMul_assoc (transpose LJ d1 d0)
    (matMul (transpose D_i d0_i1 d1) (T.GAt (succ i) zero x) d1 d0_i1 d0_i1)
    (T.JAt (succ i) x) d0 d1 d0_i1 d0)
  have p4 : Γ ⊢[PRAAx] _ := matMul_congr_left (T.JAt (succ i) x) d0 d0_i1 d0
    (matEq_symm (matMul_assoc (transpose LJ d1 d0) (transpose D_i d0_i1 d1)
      (T.GAt (succ i) zero x) d0 d1 d0_i1 d0_i1))
  have hT_DLJ : Γ ⊢[PRAAx] matEq
      (matMul (transpose LJ d1 d0) (transpose D_i d0_i1 d1) d0 d1 d0_i1)
      (matMul (transpose (T.SAt i x) d0 d0) (transpose (T.JAt (succ i) x) d0_i1 d0) d0 d0 d0_i1)
      d0 d0_i1 := by
    have t1 : Γ ⊢[PRAAx] _ := matEq_trans (matEq_symm (transpose_matMul D_i LJ d0_i1 d1 d0))
      (transpose_congr_matEq (matEq_trans (matEq_symm (matMul_assoc D_i (T.LAt i zero x) (T.JAt i x)
        d0_i1 d1 (T.dimAt i zero x) d0)) hSt))
    exact matEq_trans t1 (transpose_matMul (T.JAt (succ i) x) (T.SAt i x) d0_i1 d0 d0)
  have p5 : Γ ⊢[PRAAx] _ := matMul_congr_left (T.JAt (succ i) x) d0 d0_i1 d0
    (matMul_congr_left (T.GAt (succ i) zero x) d0 d0_i1 d0_i1 hT_DLJ)
  have p6 : Γ ⊢[PRAAx] _ := matMul_congr_left (T.JAt (succ i) x) d0 d0_i1 d0
    (matMul_assoc (transpose (T.SAt i x) d0 d0) (transpose (T.JAt (succ i) x) d0_i1 d0)
      (T.GAt (succ i) zero x) d0 d0 d0_i1 d0_i1)
  have p7 : Γ ⊢[PRAAx] _ := matMul_assoc (transpose (T.SAt i x) d0 d0)
    (matMul (transpose (T.JAt (succ i) x) d0_i1 d0) (T.GAt (succ i) zero x) d0 d0_i1 d0_i1)
    (T.JAt (succ i) x) d0 d0 d0_i1 d0
  have p8 : Γ ⊢[PRAAx] _ := matMul_congr_right (transpose (T.SAt i x) d0 d0) d0 d0 d0 hB
  exact matEq_trans p1 (matEq_trans p2 (matEq_trans p3 (matEq_trans p4
    (matEq_trans p5 (matEq_trans p6 (matEq_trans p7 p8))))))

/-- Self-adjointness of `S(i)` with respect to `G₀`: `G₀ · S(i) = S(i)ᵀ · G₀`. -/
theorem stem_selfAdjoint_of_symmetric (T : LiftTriangle) (m x i : PTm n)
    (hBase : Γ ⊢[PRAAx] BaseIsometry T m x)
    (hFirst : Γ ⊢[PRAAx] FirstAdjoint T m x)
    (hStem : Γ ⊢[PRAAx] StemIdentity T m x)
    (hi : Γ ⊢[PRAAx] lt i m)
    (hG₁sym : Γ ⊢[PRAAx] symmetric (T.GAt i one x) (T.dimAt i one x))
    (hG₀sym : Γ ⊢[PRAAx] symmetric (T.G₀At x) (T.d₀At x)) :
    Γ ⊢[PRAAx] selfAdjoint (T.G₀At x) (T.SAt i x) (T.d₀At x) := by
  have hEq := stem_metricGram_eq T m x i hBase hFirst hStem hi
  have hMsym := RationalMatrixTraceAndProjectors.metricGram_symmetric (T.GAt i one x)
    (matMul (T.LAt i zero x) (T.JAt i x) (T.dimAt i one x) (T.dimAt i zero x) (T.d₀At x))
    (T.dimAt i one x) (T.d₀At x) hG₁sym
  have hMT := symmetric_to_matEq_transpose hMsym
  have hG₀T := symmetric_to_matEq_transpose hG₀sym
  have hRT : Γ ⊢[PRAAx] matEq
      (transpose (matMul (transpose (T.SAt i x) (T.d₀At x) (T.d₀At x)) (T.G₀At x)
        (T.d₀At x) (T.d₀At x) (T.d₀At x)) (T.d₀At x) (T.d₀At x))
      (matMul (T.G₀At x) (T.SAt i x) (T.d₀At x) (T.d₀At x) (T.d₀At x))
      (T.d₀At x) (T.d₀At x) :=
    matEq_trans (transpose_matMul (transpose (T.SAt i x) (T.d₀At x) (T.d₀At x))
        (T.G₀At x) (T.d₀At x) (T.d₀At x) (T.d₀At x))
      (matMul_congr_matEq hG₀T (transpose_transpose (T.SAt i x) (T.d₀At x) (T.d₀At x)))
  exact matEq_trans (matEq_symm hRT)
    (matEq_trans (transpose_congr_matEq (matEq_symm hEq)) (matEq_trans hMT hEq))

/-- Outer triangle exchange induction for any fixed `k₀ ≤ m` and all `i ≤ m - k₀`:
`(triAlpha(i, k₀) · triMu(i, k₀)) · M(i, k₀) = (triLam(i, k₀) · triKappa(i, k₀)) · stemProd(i, k₀)ᵀ · G₀`. -/
theorem gram_triangle_exchange_at (T : LiftTriangle) (m x k₀ : PTm n)
    (hValid : Γ ⊢[PRAAx] LiftTriangleValid T m x)
    (hk₀ : Γ ⊢[PRAAx] le k₀ m) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (succ (monus (Syn.shift m) (Syn.shift k₀))) ⟶
      matEq
        (scaleMat (multiply (triAlpha T (var 0) (Syn.shift k₀) (Syn.shift x))
            (triMu T (var 0) (Syn.shift k₀) (Syn.shift x)))
          (nodeGram T (var 0) (Syn.shift k₀) (Syn.shift x))
          (T.d₀At (Syn.shift x)) (T.d₀At (Syn.shift x)))
        (scaleMat (multiply (triLam T (var 0) (Syn.shift k₀) (Syn.shift x))
            (triKappa T (var 0) (Syn.shift k₀) (Syn.shift x)))
          (matMul (transpose (stemProd T (var 0) (Syn.shift k₀) (Syn.shift x))
              (T.d₀At (Syn.shift x)) (T.d₀At (Syn.shift x)))
            (T.G₀At (Syn.shift x))
            (T.d₀At (Syn.shift x)) (T.d₀At (Syn.shift x)) (T.d₀At (Syn.shift x)))
          (T.d₀At (Syn.shift x)) (T.d₀At (Syn.shift x)))
        (T.d₀At (Syn.shift x)) (T.d₀At (Syn.shift x))) := by
  let kVar : PTm (n + 2) := var 1
  let iVar : PTm (n + 2) := var 0
  let m₂ : PTm (n + 2) := Syn.shift (Syn.shift m)
  let x₂ : PTm (n + 2) := Syn.shift (Syn.shift x)
  let d0_2 : PTm (n + 2) := T.d₀At x₂
  let bd : PTm (n + 1) := succ (monus (Syn.shift m) (var 0))
  let A_t : PTm (n + 2) := scaleMat (multiply (triAlpha T iVar kVar x₂) (triMu T iVar kVar x₂))
    (nodeGram T iVar kVar x₂) d0_2 d0_2
  let B_t : PTm (n + 2) := scaleMat (multiply (triLam T iVar kVar x₂) (triKappa T iVar kVar x₂))
    (matMul (transpose (stemProd T iVar kVar x₂) d0_2 d0_2) (T.G₀At x₂) d0_2 d0_2 d0_2) d0_2 d0_2
  refine binduct_upto_all_matEq k₀ bd A_t B_t d0_2 d0_2 ?_ ?_ ?_
  · simp only [bd, A_t, B_t, d0_2, iVar, kVar, m₂, x₂, Fm.subst_all, Fm.subst_imp, subst_lt,
      subst_matEq, subst_scaleMat, subst_multiply, subst_triAlpha, subst_triMu, subst_triLam,
      subst_triKappa, subst_nodeGram, subst_matMul, subst_transpose, subst_stemProd,
      LiftTriangle.subst_G₀At, LiftTriangle.subst_d₀At, PTm.subst_succ, PTm.subst_monus,
      Syn.subst_var, up_var_zero, subst_up_shift'', up_inst_var_one, Syn.subst_inst_shift,
      Syn.inst_zero, shift_succ, shift_monus]
  · simp only [bd, A_t, B_t, d0_2, iVar, kVar, m₂, x₂, Fm.subst_all, Fm.subst_imp, subst_lt,
      subst_matEq, subst_scaleMat, subst_multiply, subst_triAlpha, subst_triMu, subst_triLam,
      subst_triKappa, subst_nodeGram, subst_matMul, subst_transpose, subst_stemProd,
      LiftTriangle.subst_G₀At, LiftTriangle.subst_d₀At, PTm.subst_succ, PTm.subst_monus,
      PTm.subst_zero, Syn.subst_var, up_var_zero, subst_up_shift'', up_inst_var_one,
      Syn.subst_inst_shift, Syn.inst_zero, shift_succ, shift_monus, shift_zero]
    refine .allI (.impI ?_)
    let i : PTm (n + 1) := var 0
    let m₁ := Syn.shift m
    let x₁ := Syn.shift x
    let Δ := lt i (succ (monus m₁ zero)) :: Γ.map Fm.shift
    have hi : Δ ⊢[PRAAx] lt i (succ m₁) :=
      le_congr (.eqRefl (succ i)) (congrSucc (monus_zero m₁)) Prf.hyp0
    have hBase₁ : Δ ⊢[PRAAx] BaseIsometry T m₁ x₁ := by
      simpa only [Δ, m₁, x₁, Fm.shift, subst_BaseIsometry, Syn.shift] using hValid.andE₁.shift.wk
    have hB := baseIsometry_at hBase₁ hi
    have hNB : Δ ⊢[PRAAx] matEq (nodeGram T i zero x₁) (T.G₀At x₁) (T.d₀At x₁) (T.d₀At x₁) :=
      matEq_trans (metricGram_congr_matEq (matEq_refl (T.GAt i zero x₁)
          (T.dimAt i zero x₁) (T.dimAt i zero x₁)) (nodeBasis_zero T i x₁)) hB
    have hSP : Δ ⊢[PRAAx] _ := matMul_congr_left (T.G₀At x₁) (T.d₀At x₁) (T.d₀At x₁) (T.d₀At x₁)
      (matEq_trans (transpose_congr_matEq (stemProd_zero T i x₁))
        (RationalBlockTriangular.transpose_identityMat (T.d₀At x₁)))
    have hSR : Δ ⊢[PRAAx] _ := matEq_trans hSP (matMul_id_left (T.G₀At x₁) (T.d₀At x₁) (T.d₀At x₁))
    have hAL := rationalEq_trans (rationalEq_multiply_congr
        (rationalEq_of_eq (triProd_zero (Γ := Δ) T.alpha i x₁))
        (rationalEq_of_eq (triProd_zero (Γ := Δ) T.mu i x₁)))
      (rationalEq_multiply_one_left (Γ := Δ) scalarOne)
    have hKL := rationalEq_trans (rationalEq_multiply_congr
        (rationalEq_of_eq (triProd_zero (Γ := Δ) T.lam i x₁))
        (rationalEq_of_eq (triProd_zero (Γ := Δ) T.kappa i x₁)))
      (rationalEq_multiply_one_left (Γ := Δ) scalarOne)
    exact matEq_trans (matEq_trans (scaleMat_congr_matEq hAL hNB) (scaleMat_one _ _ _))
      (matEq_symm (matEq_trans (scaleMat_congr_matEq hKL hSR) (scaleMat_one _ _ _)))
  · simp only [bd, A_t, B_t, d0_2, iVar, kVar, m₂, x₂, Fm.subst_all, Fm.subst_imp, subst_lt,
      subst_matEq, subst_scaleMat, subst_multiply, subst_triAlpha, subst_triMu, subst_triLam,
      subst_triKappa, subst_nodeGram, subst_matMul, subst_transpose, subst_stemProd,
      LiftTriangle.subst_G₀At, LiftTriangle.subst_d₀At, PTm.subst_succ, PTm.subst_monus,
      Syn.subst_var, up_var_zero, subst_up_shift'', up_repl_var_one, subst_repl_shift,
      shift_succ, shift_monus, shift_var_zero, Syn.up_succ, Syn.repl_zero]
    let k' : PTm (n + 1) := var 0
    let k₀₁ := Syn.shift k₀
    let m₁ := Syn.shift m
    let x₁ := Syn.shift x
    let Δ₀ := lt k' k₀₁ :: Fm.all (lt (var 0) (succ (monus (Syn.shift m₁) (Syn.shift k'))) ⟶
      matEq
        (scaleMat (multiply (triAlpha T (var 0) (Syn.shift k') (Syn.shift x₁))
            (triMu T (var 0) (Syn.shift k') (Syn.shift x₁)))
          (nodeGram T (var 0) (Syn.shift k') (Syn.shift x₁))
          (T.d₀At (Syn.shift x₁)) (T.d₀At (Syn.shift x₁)))
        (scaleMat (multiply (triLam T (var 0) (Syn.shift k') (Syn.shift x₁))
            (triKappa T (var 0) (Syn.shift k') (Syn.shift x₁)))
          (matMul (transpose (stemProd T (var 0) (Syn.shift k') (Syn.shift x₁))
              (T.d₀At (Syn.shift x₁)) (T.d₀At (Syn.shift x₁)))
            (T.G₀At (Syn.shift x₁))
            (T.d₀At (Syn.shift x₁)) (T.d₀At (Syn.shift x₁)) (T.d₀At (Syn.shift x₁)))
          (T.d₀At (Syn.shift x₁)) (T.d₀At (Syn.shift x₁)))
        (T.d₀At (Syn.shift x₁)) (T.d₀At (Syn.shift x₁))) :: Γ.map Fm.shift
    refine .allI (.impI ?_)
    let i : PTm (n + 2) := var 0
    let k'₂ := Syn.shift k'
    let m₂' := Syn.shift m₁
    let x₂' := Syn.shift x₁
    let d0 := T.d₀At x₂'
    let Δ := lt i (succ (monus m₂' (succ k'₂))) :: Δ₀.map Fm.shift
    have hlt_k' : Δ ⊢[PRAAx] lt k'₂ (Syn.shift k₀₁) := (Order.shift_lt (Prf.hyp0 : Δ₀ ⊢[PRAAx] _)).wk
    have hk₀₂ : Δ ⊢[PRAAx] le (Syn.shift k₀₁) m₂' := by
      simpa only [Δ, Δ₀, k₀₁, m₂', m₁, Fm.shift, subst_le, Syn.shift] using hk₀.shift.wk.wk.shift.wk
    have hk'_m : Δ ⊢[PRAAx] le (succ k'₂) m₂' := le_trans hlt_k' hk₀₂
    have hi_bd : Δ ⊢[PRAAx] le i (monus m₂' (succ k'₂)) := Order.le_of_lt_succ Prf.hyp0
    have hsum : Δ ⊢[PRAAx] le (i + succ k'₂) m₂' := le_add_of_le_monus hk'_m hi_bd
    have hik : Δ ⊢[PRAAx] lt (i + k'₂) m₂' :=
      le_congr (add_succ i k'₂) (.eqRefl m₂') hsum
    have hsucc_i : Δ ⊢[PRAAx] lt (succ i) (succ (monus m₂' k'₂)) := by
      have h1 : Δ ⊢[PRAAx] le (succ i + k'₂) m₂' :=
        le_congr ((add_succ i k'₂).eqTrans (succ_add i k'₂).eqSymm) (.eqRefl m₂') hsum
      exact Order.lt_succ_of_le (le_monus_of_add_le h1)
    have hValid₂ : Δ ⊢[PRAAx] LiftTriangleValid T m₂' x₂' := by
      simpa only [Δ, Δ₀, m₂', x₂', m₁, x₁, Fm.shift, subst_LiftTriangleValid, Syn.shift] using
        hValid.shift.wk.wk.shift.wk
    have hStep := gram_chain_succ T m₂' x₂' i k'₂
      hValid₂.andE₂.andE₁
      hValid₂.andE₂.andE₂.andE₁
      hValid₂.andE₂.andE₂.andE₂.andE₁
      hValid₂.andE₂.andE₂.andE₂.andE₂.andE₁
      hValid₂.andE₂.andE₂.andE₂.andE₂.andE₂ hik
    have hIH : Δ ⊢[PRAAx] matEq
        (scaleMat (multiply (triAlpha T (succ i) k'₂ x₂') (triMu T (succ i) k'₂ x₂'))
          (nodeGram T (succ i) k'₂ x₂') d0 d0)
        (scaleMat (multiply (triLam T (succ i) k'₂ x₂') (triKappa T (succ i) k'₂ x₂'))
          (matMul (transpose (stemProd T (succ i) k'₂ x₂') d0 d0) (T.G₀At x₂') d0 d0 d0) d0 d0)
        d0 d0 := by
      have hAll : Δ ⊢[PRAAx] _ := (Prf.hyp1 : Δ₀ ⊢[PRAAx] _).shift.wk.allE (succ i)
      simp only [Δ, Δ₀, k'₂, m₂', x₂', m₁, x₁, d0, Fm.shift, Fm.subst_all, Fm.subst_imp,
        subst_lt, subst_matEq, subst_scaleMat, subst_multiply, subst_triAlpha, subst_triMu,
        subst_triLam, subst_triKappa, subst_nodeGram, subst_matMul, subst_transpose, subst_stemProd,
        LiftTriangle.subst_G₀At, LiftTriangle.subst_d₀At, PTm.subst_succ, PTm.subst_monus,
        Syn.subst_var, Syn.inst_zero, subst_up_shift'', Syn.subst_inst_shift] at hAll
      exact hAll.impE hsucc_i
    let rAM := multiply (rowAlpha T i k'₂ x₂') (rowMu T i k'₂ x₂')
    let rLK := multiply (rowLam T i k'₂ x₂') (rowKappa T i k'₂ x₂')
    let tAM := multiply (triAlpha T (succ i) k'₂ x₂') (triMu T (succ i) k'₂ x₂')
    let tLK := multiply (triLam T (succ i) k'₂ x₂') (triKappa T (succ i) k'₂ x₂')
    let St := transpose (T.SAt i x₂') d0 d0
    have rearr4 : ∀ (a b c d : PTm (n + 2)),
        Δ ⊢[PRAAx] rationalEq (multiply (multiply a b) (multiply c d))
          (multiply (multiply a c) (multiply b d)) := fun a b c d => by
      have e1 := rationalEq_multiply_assoc (Γ := Δ) a b (multiply c d)
      have e2 := rationalEq_multiply_congr (rationalEq_refl a)
        (rationalEq_symm (rationalEq_multiply_assoc (Γ := Δ) b c d))
      have e3 := rationalEq_multiply_congr (rationalEq_refl a)
        (rationalEq_multiply_congr (rationalEq_multiply_comm (Γ := Δ) b c) (rationalEq_refl d))
      have e4 := rationalEq_multiply_congr (rationalEq_refl a)
        (rationalEq_multiply_assoc (Γ := Δ) c b d)
      have e5 := rationalEq_symm (rationalEq_multiply_assoc (Γ := Δ) a c (multiply b d))
      exact rationalEq_trans e1 (rationalEq_trans e2 (rationalEq_trans e3 (rationalEq_trans e4 e5)))
    have hLHS_sc : Δ ⊢[PRAAx] rationalEq (multiply (triAlpha T i (succ k'₂) x₂') (triMu T i (succ k'₂) x₂'))
        (multiply rAM tAM) :=
      rationalEq_trans
        (rationalEq_multiply_congr (triProd_succ T.alpha i k'₂ x₂') (triProd_succ T.mu i k'₂ x₂'))
        (rearr4 (rowAlpha T i k'₂ x₂') (triAlpha T (succ i) k'₂ x₂')
          (rowMu T i k'₂ x₂') (triMu T (succ i) k'₂ x₂'))
    have hRHS_sc : Δ ⊢[PRAAx] rationalEq (multiply rLK tLK)
        (multiply (triLam T i (succ k'₂) x₂') (triKappa T i (succ k'₂) x₂')) :=
      rationalEq_symm (rationalEq_trans
        (rationalEq_multiply_congr (triProd_succ T.lam i k'₂ x₂') (triProd_succ T.kappa i k'₂ x₂'))
        (rearr4 (rowLam T i k'₂ x₂') (triLam T (succ i) k'₂ x₂')
          (rowKappa T i k'₂ x₂') (triKappa T (succ i) k'₂ x₂')))
    let StNode := matMul St (nodeGram T (succ i) k'₂ x₂') d0 d0 d0
    let StProdG := matMul St
      (matMul (transpose (stemProd T (succ i) k'₂ x₂') d0 d0) (T.G₀At x₂') d0 d0 d0) d0 d0 d0
    have q1 : Δ ⊢[PRAAx] _ := scaleMat_congr_matEq hLHS_sc
      (matEq_refl (nodeGram T i (succ k'₂) x₂') d0 d0)
    have q2' : Δ ⊢[PRAAx] _ := matEq_trans
      (scaleMat_congr_matEq (rationalEq_multiply_comm (Γ := Δ) rAM tAM)
        (matEq_refl (nodeGram T i (succ k'₂) x₂') d0 d0))
      (matEq_symm (scaleMat_scaleMat tAM rAM (nodeGram T i (succ k'₂) x₂') d0 d0))
    have q3 : Δ ⊢[PRAAx] _ := scaleMat_congr_matEq (rationalEq_refl tAM) hStep
    have q4 : Δ ⊢[PRAAx] _ := scaleMat_scaleMat tAM rLK StNode d0 d0
    have q5 : Δ ⊢[PRAAx] _ := matEq_trans (scaleMat_congr_matEq (rationalEq_multiply_comm (Γ := Δ) tAM rLK)
        (matEq_refl StNode d0 d0))
      (matEq_symm (scaleMat_scaleMat rLK tAM StNode d0 d0))
    have q6 : Δ ⊢[PRAAx] _ := scaleMat_congr_matEq (rationalEq_refl rLK)
      (matEq_trans (matEq_symm (scaleMat_mul_left tAM St (nodeGram T (succ i) k'₂ x₂') d0 d0 d0))
        (matMul_congr_right St d0 d0 d0 hIH))
    have q7 : Δ ⊢[PRAAx] _ := scaleMat_congr_matEq (rationalEq_refl rLK)
      (scaleMat_mul_left tLK St
        (matMul (transpose (stemProd T (succ i) k'₂ x₂') d0 d0) (T.G₀At x₂') d0 d0 d0) d0 d0 d0)
    have q8 : Δ ⊢[PRAAx] _ := scaleMat_congr_matEq hRHS_sc
      (matMul_congr_left (T.G₀At x₂') d0 d0 d0
        (matEq_trans (matEq_symm (transpose_matMul (stemProd T (succ i) k'₂ x₂') (T.SAt i x₂') d0 d0 d0))
          (transpose_congr_matEq (matEq_symm (stemProd_shift T i k'₂ x₂')))))
    have q8' : Δ ⊢[PRAAx] _ := matEq_trans (scaleMat_scaleMat rLK tLK StProdG d0 d0)
      (matEq_trans (scaleMat_congr_matEq (rationalEq_refl (multiply rLK tLK))
        (matEq_symm (matMul_assoc St (transpose (stemProd T (succ i) k'₂ x₂') d0 d0)
          (T.G₀At x₂') d0 d0 d0 d0)))
        q8)
    exact matEq_trans q1 (matEq_trans q2' (matEq_trans q3
      (matEq_trans q4 (matEq_trans q5 (matEq_trans q6 (matEq_trans q7 q8'))))))

theorem gram_triangle_exchange_all (T : LiftTriangle) (m x : PTm n)
    (hValid : Γ ⊢[PRAAx] LiftTriangleValid T m x) :
    Γ ⊢[PRAAx] Fm.all (le (var 0) (Syn.shift m) ⟶
      Fm.all (lt (var 0) (succ (monus (Syn.shift (Syn.shift m)) (Syn.shift (var 0)))) ⟶
        matEq
          (scaleMat (multiply (triAlpha T (var 0) (var 1) (Syn.shift (Syn.shift x)))
              (triMu T (var 0) (var 1) (Syn.shift (Syn.shift x))))
            (nodeGram T (var 0) (var 1) (Syn.shift (Syn.shift x)))
            (T.d₀At (Syn.shift (Syn.shift x))) (T.d₀At (Syn.shift (Syn.shift x))))
          (scaleMat (multiply (triLam T (var 0) (var 1) (Syn.shift (Syn.shift x)))
              (triKappa T (var 0) (var 1) (Syn.shift (Syn.shift x))))
            (matMul (transpose (stemProd T (var 0) (var 1) (Syn.shift (Syn.shift x)))
                (T.d₀At (Syn.shift (Syn.shift x))) (T.d₀At (Syn.shift (Syn.shift x))))
              (T.G₀At (Syn.shift (Syn.shift x)))
              (T.d₀At (Syn.shift (Syn.shift x))) (T.d₀At (Syn.shift (Syn.shift x)))
              (T.d₀At (Syn.shift (Syn.shift x))))
            (T.d₀At (Syn.shift (Syn.shift x))) (T.d₀At (Syn.shift (Syn.shift x))))
          (T.d₀At (Syn.shift (Syn.shift x))) (T.d₀At (Syn.shift (Syn.shift x))))) := by
  refine .allI (.impI ?_)
  let k₀ : PTm (n + 1) := var 0
  let m₁ := Syn.shift m
  let x₁ := Syn.shift x
  have hValid₁ : (le k₀ m₁ :: Γ.map Fm.shift) ⊢[PRAAx] LiftTriangleValid T m₁ x₁ := by
    simpa only [m₁, x₁, Fm.shift, subst_LiftTriangleValid, Syn.shift] using hValid.shift.wk
  have h := gram_triangle_exchange_at T m₁ x₁ k₀ hValid₁ Prf.hyp0
  simpa only [m₁, x₁, k₀, Fm.subst_all, Fm.subst_imp, subst_lt, subst_matEq, subst_scaleMat,
    subst_multiply, subst_triAlpha, subst_triMu, subst_triLam, subst_triKappa, subst_nodeGram,
    subst_matMul, subst_transpose, subst_stemProd, LiftTriangle.subst_G₀At,
    LiftTriangle.subst_d₀At, PTm.subst_succ, PTm.subst_monus, Syn.subst_var, up_var_zero,
    subst_up_shift'', shift_var_zero] using h

/-- Master triangle Gram exchange identity at `(0, m)`:
`(triAlpha · triMu) · M(0, m) = (triLam · triKappa) · stemProd(0, m)ᵀ · G₀`. -/
theorem gram_triangle_exchange (T : LiftTriangle) (m x : PTm n)
    (hValid : Γ ⊢[PRAAx] LiftTriangleValid T m x) :
    Γ ⊢[PRAAx] matEq
      (scaleMat (multiply (triAlpha T zero m x) (triMu T zero m x))
        (nodeGram T zero m x) (T.d₀At x) (T.d₀At x))
      (scaleMat (multiply (triLam T zero m x) (triKappa T zero m x))
        (matMul (transpose (stemProd T zero m x) (T.d₀At x) (T.d₀At x)) (T.G₀At x)
          (T.d₀At x) (T.d₀At x) (T.d₀At x))
        (T.d₀At x) (T.d₀At x))
      (T.d₀At x) (T.d₀At x) := by
  have hall := gram_triangle_exchange_at T m x m hValid (le_refl m)
  have h0 := hall.allE zero
  simp only [Fm.subst_imp, subst_lt, subst_matEq, subst_scaleMat, subst_multiply,
    subst_triAlpha, subst_triMu, subst_triLam, subst_triKappa, subst_nodeGram,
    subst_matMul, subst_transpose, subst_stemProd, LiftTriangle.subst_G₀At,
    LiftTriangle.subst_d₀At, PTm.subst_succ, PTm.subst_monus, PTm.subst_zero,
    Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] at h0
  exact h0.impE (Order.lt_succ_of_le (zero_le (monus m m)))

/-! ## Section 4: Master Determinant, Single-Lift Volume, `p`-Valuation, and Good Subspace -/

/-- Master cleared determinant exchange identity for the lift triangle:
`(A_tot · M_tot)^{d₀} · det(M(0, m)) = (L_tot · K_tot)^{d₀} · det(G₀) · ∏_{r < m} det(S(r))`. -/
theorem determinant_lift_chain_exchange (T : LiftTriangle) (m x : PTm n)
    (hValid : Γ ⊢[PRAAx] LiftTriangleValid T m x) :
    Γ ⊢[PRAAx] rationalEq
      (multiply (power (multiply (triAlpha T zero m x) (triMu T zero m x)) (T.d₀At x))
        (determinant (nodeGram T zero m x) (T.d₀At x)))
      (multiply (power (multiply (triLam T zero m x) (triKappa T zero m x)) (T.d₀At x))
        (multiply (determinant (T.G₀At x) (T.d₀At x)) (ratProd (detStemBody T) m x))) := by
  let d0 := T.d₀At x
  have hEx := gram_triangle_exchange T m x hValid
  have hd0 := determinant_congr_matEq _ _ d0 hEx
  have hdL := determinant_scaleMat (Γ := Γ) (multiply (triAlpha T zero m x) (triMu T zero m x))
    (nodeGram T zero m x) d0
  have hdR := determinant_scaleMat (Γ := Γ) (multiply (triLam T zero m x) (triKappa T zero m x))
    (matMul (transpose (stemProd T zero m x) d0 d0) (T.G₀At x) d0 d0 d0) d0
  have hDetProd := determinant_matMul (Γ := Γ) (transpose (stemProd T zero m x) d0 d0) (T.G₀At x) d0
  have hDetTr := determinant_transpose (Γ := Γ) (stemProd T zero m x) d0
  have hDetSt := determinant_stemProd_zero (Γ := Γ) T m x
  have hStG₀ : Γ ⊢[PRAAx] rationalEq
      (determinant (matMul (transpose (stemProd T zero m x) d0 d0) (T.G₀At x) d0 d0 d0) d0)
      (multiply (determinant (T.G₀At x) d0) (ratProd (detStemBody T) m x)) :=
    rationalEq_trans hDetProd
      (rationalEq_trans
        (rationalEq_multiply_congr (rationalEq_trans hDetTr hDetSt) (rationalEq_refl _))
        (rationalEq_multiply_comm (ratProd (detStemBody T) m x) (determinant (T.G₀At x) d0)))
  have hR' := rationalEq_trans hdR
    (rationalEq_multiply_congr (rationalEq_refl _) hStG₀)
  exact rationalEq_trans (rationalEq_symm hdL) (rationalEq_trans hd0 hR')

/-- Helper: `∏_{r < m} det(singleLiftGram r) = (det G₀)^m · ∏_{r < m} det(S(r))`. -/
theorem ratProd_detSingleLift (T : LiftTriangle) (m x : PTm n)
    (hValid : Γ ⊢[PRAAx] LiftTriangleValid T m x) :
    Γ ⊢[PRAAx] rationalEq (ratProd (detSingleLiftBody T) m x)
      (multiply (power (determinant (T.G₀At x) (T.d₀At x)) m) (ratProd (detStemBody T) m x)) := by
  let cG : PTm 1 := determinant T.G₀ T.d₀
  have hcG : inst1 cG x = determinant (T.G₀At x) (T.d₀At x) := by
    simp only [cG, inst1, subst_determinant, LiftTriangle.G₀At, LiftTriangle.d₀At,
      LiftTriangle.subst_G₀At, LiftTriangle.subst_d₀At]
  have hBody : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      rationalEq (inst2 (detSingleLiftBody T) (var 0) (Syn.shift x))
        (inst2 (mulBody (constBody cG) (detStemBody T)) (var 0) (Syn.shift x))) := by
    refine .allI (.impI ?_)
    let m₁ := Syn.shift m
    let x₁ := Syn.shift x
    let r : PTm (n + 1) := var 0
    let Δ := lt r m₁ :: Γ.map Fm.shift
    have hValid₁ : Δ ⊢[PRAAx] LiftTriangleValid T m₁ x₁ := by
      simpa only [Δ, m₁, x₁, Fm.shift, subst_LiftTriangleValid, Syn.shift] using hValid.shift.wk
    have hSG := stem_metricGram_eq T m₁ x₁ r hValid₁.andE₁ hValid₁.andE₂.andE₁
      hValid₁.andE₂.andE₂.andE₁ Prf.hyp0
    have hd1 := determinant_congr_matEq _ _ (T.d₀At x₁) hSG
    have hd2 := determinant_matMul (Γ := Δ)
      (transpose (T.SAt r x₁) (T.d₀At x₁) (T.d₀At x₁)) (T.G₀At x₁) (T.d₀At x₁)
    have hdT := determinant_transpose (Γ := Δ) (T.SAt r x₁) (T.d₀At x₁)
    have hd3 := rationalEq_trans hd1 (rationalEq_trans hd2
      (rationalEq_trans (rationalEq_multiply_congr hdT (rationalEq_refl _))
        (rationalEq_multiply_comm (determinant (T.SAt r x₁) (T.d₀At x₁))
          (determinant (T.G₀At x₁) (T.d₀At x₁)))))
    rw [inst2_detSingleLiftBody, inst2_mulBody, inst2_constBody, inst2_detStemBody]
    have hcG1 : inst1 cG x₁ = determinant (T.G₀At x₁) (T.d₀At x₁) := by
      simp only [cG, inst1, subst_determinant, LiftTriangle.G₀At, LiftTriangle.d₀At,
        LiftTriangle.subst_G₀At, LiftTriangle.subst_d₀At]
    rw [hcG1]
    exact hd3
  have hP1 := ratProd_congr_bounded (detSingleLiftBody T) (mulBody (constBody cG) (detStemBody T)) m x x hBody
  have hP2 := ratProd_mul (Γ := Γ) (constBody cG) (detStemBody T) m x
  have hP3 := rationalEq_multiply_congr (ratProd_const (Γ := Γ) cG m x)
    (rationalEq_refl (ratProd (detStemBody T) m x))
  have hRes := rationalEq_trans hP1 (rationalEq_trans hP2 hP3)
  rwa [hcG] at hRes

/-- Single-lift volume form of the determinant exchange law (`rh_global.tex` / `NormOfChain.lean`):
`(A_tot · M_tot)^{d₀} · (det G₀)^m · det(M(0, m)) = (L_tot · K_tot)^{d₀} · det(G₀) · ∏_{r < m} det(M₁(r))`. -/
theorem determinant_lift_chain_single_lifts (T : LiftTriangle) (m x : PTm n)
    (hValid : Γ ⊢[PRAAx] LiftTriangleValid T m x) :
    Γ ⊢[PRAAx] rationalEq
      (multiply (power (multiply (triAlpha T zero m x) (triMu T zero m x)) (T.d₀At x))
        (multiply (power (determinant (T.G₀At x) (T.d₀At x)) m)
          (determinant (nodeGram T zero m x) (T.d₀At x))))
      (multiply (power (multiply (triLam T zero m x) (triKappa T zero m x)) (T.d₀At x))
        (multiply (determinant (T.G₀At x) (T.d₀At x)) (ratProd (detSingleLiftBody T) m x))) := by
  let pG := power (determinant (T.G₀At x) (T.d₀At x)) m
  let pAM := power (multiply (triAlpha T zero m x) (triMu T zero m x)) (T.d₀At x)
  let pLK := power (multiply (triLam T zero m x) (triKappa T zero m x)) (T.d₀At x)
  let dG := determinant (T.G₀At x) (T.d₀At x)
  let dM := determinant (nodeGram T zero m x) (T.d₀At x)
  let dS := ratProd (detStemBody T) m x
  have hEx := determinant_lift_chain_exchange T m x hValid
  have hScaled := rationalEq_multiply_congr (rationalEq_refl pG) hEx
  have hL : Γ ⊢[PRAAx] rationalEq (multiply pG (multiply pAM dM)) (multiply pAM (multiply pG dM)) := by
    have a1 := rationalEq_symm (rationalEq_multiply_assoc (Γ := Γ) pG pAM dM)
    have a2 := rationalEq_multiply_congr (rationalEq_multiply_comm (Γ := Γ) pG pAM) (rationalEq_refl dM)
    have a3 := rationalEq_multiply_assoc (Γ := Γ) pAM pG dM
    exact rationalEq_trans a1 (rationalEq_trans a2 a3)
  have hR1 : Γ ⊢[PRAAx] rationalEq (multiply pG (multiply pLK (multiply dG dS)))
      (multiply pLK (multiply dG (multiply pG dS))) := by
    have a1 := rationalEq_symm (rationalEq_multiply_assoc (Γ := Γ) pG pLK (multiply dG dS))
    have a2 := rationalEq_multiply_congr (rationalEq_multiply_comm (Γ := Γ) pG pLK)
      (rationalEq_refl (multiply dG dS))
    have a3 := rationalEq_multiply_assoc (Γ := Γ) pLK pG (multiply dG dS)
    have b1 := rationalEq_symm (rationalEq_multiply_assoc (Γ := Γ) pG dG dS)
    have b2 := rationalEq_multiply_congr (rationalEq_multiply_comm (Γ := Γ) pG dG) (rationalEq_refl dS)
    have b3 := rationalEq_multiply_assoc (Γ := Γ) dG pG dS
    exact rationalEq_trans a1 (rationalEq_trans a2 (rationalEq_trans a3
      (rationalEq_multiply_congr (rationalEq_refl pLK)
        (rationalEq_trans b1 (rationalEq_trans b2 b3)))))
  have hR2 := rationalEq_multiply_congr (rationalEq_refl pLK)
    (rationalEq_multiply_congr (rationalEq_refl dG) (rationalEq_symm (ratProd_detSingleLift T m x hValid)))
  exact rationalEq_trans (rationalEq_symm hL) (rationalEq_trans hScaled (rationalEq_trans hR1 hR2))

/-- Exact prime-valuation balance (and nonvanishing of `det M(0, m)`) for the finite lift triangle:
`d₀ · (v_p(A_tot) + v_p(M_tot)) + v_p(det M(0, m)) = d₀ · (v_p(L_tot) + v_p(K_tot)) + v_p(det G₀) + ∑_{r < m} v_p(det S(r))`. -/
theorem val_determinant_lift_chain_exchange (T : LiftTriangle) (p m x : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (hValid : Γ ⊢[PRAAx] LiftTriangleValid T m x)
    (hA : Γ ⊢[PRAAx] nonzero (triAlpha T zero m x))
    (hM : Γ ⊢[PRAAx] nonzero (triMu T zero m x))
    (hL : Γ ⊢[PRAAx] nonzero (triLam T zero m x))
    (hK : Γ ⊢[PRAAx] nonzero (triKappa T zero m x))
    (hG₀ : Γ ⊢[PRAAx] nonzero (determinant (T.G₀At x) (T.d₀At x)))
    (hS : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      nonzero (determinant (T.SAt (var 0) (Syn.shift x)) (T.d₀At (Syn.shift x))))) :
    Γ ⊢[PRAAx] nonzero (determinant (nodeGram T zero m x) (T.d₀At x)) ⋏
      ZT.eq
        (ZT.ofNat (T.d₀At x) *
            (value p (triAlpha T zero m x) + value p (triMu T zero m x)) +
          value p (determinant (nodeGram T zero m x) (T.d₀At x)))
        (ZT.ofNat (T.d₀At x) *
            (value p (triLam T zero m x) + value p (triKappa T zero m x)) +
          value p (determinant (T.G₀At x) (T.d₀At x)) +
          valSum (detStemBody T) p m x) := by
  let Atot := triAlpha T zero m x
  let Mtot := triMu T zero m x
  let Ltot := triLam T zero m x
  let Ktot := triKappa T zero m x
  let d0 := T.d₀At x
  let dG := determinant (T.G₀At x) d0
  let dM := determinant (nodeGram T zero m x) d0
  let pS := ratProd (detStemBody T) m x
  have hS' : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      nonzero (inst2 (detStemBody T) (var 0) (Syn.shift x))) := by
    refine .allI (.impI ?_)
    let Δ := lt (var 0) (Syn.shift m) :: Γ.map Fm.shift
    have ha : Δ ⊢[PRAAx] _ := hS.shift.wk.allE (var 0)
    simp only [Fm.shift, Fm.subst_all, Fm.subst_imp, subst_lt, subst_nonzero, subst_determinant,
      LiftTriangle.subst_SAt, LiftTriangle.subst_d₀At, up_var_zero, subst_up_shift'',
      Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] at ha
    rw [inst2_detStemBody]
    exact ha.impE Prf.hyp0
  have hpAM := value_multiply p Atot Mtot hp hA hM
  have hpPowAM := value_power p (multiply Atot Mtot) d0 hp hpAM.andE₁
  have hpLK := value_multiply p Ltot Ktot hp hL hK
  have hpPowLK := value_power p (multiply Ltot Ktot) d0 hp hpLK.andE₁
  have hpS := value_ratProd (detStemBody T) p m x hp hS'
  have hpGS := value_multiply p dG pS hp hG₀ hpS.andE₁
  have hpR := value_multiply p (power (multiply Ltot Ktot) d0) (multiply dG pS) hp
    hpPowLK.andE₁ hpGS.andE₁
  have hcL := congr_value p (multiply (power (multiply Atot Mtot) d0) dM) _ hp hpR.andE₁
    (determinant_lift_chain_exchange T m x hValid)
  have hdM_nz : Γ ⊢[PRAAx] nonzero dM := nonzero_right_of_multiply hcL.andE₁
  have hpL := value_multiply p (power (multiply Atot Mtot) d0) dM hp hpPowAM.andE₁ hdM_nz
  refine .andI hdM_nz (ZT.derive ?_)
  have hE1 := ZT.toZ_eq hcL.andE₂
  have hE2 := ZT.toZ_eq hpL.andE₂
  have hE3 := ZT.toZ_eq hpR.andE₂
  rw [hE2, hE3] at hE1
  simp only [ZT.toZ_add, ZT.toZ_eq hpPowAM.andE₂, ZT.toZ_eq hpPowLK.andE₂,
    ZT.toZ_mul, ZT.toZ_eq hpAM.andE₂, ZT.toZ_eq hpLK.andE₂,
    ZT.toZ_eq hpGS.andE₂] at hE1 ⊢
  dsimp only [Atot, Mtot, Ltot, Ktot, d0, dG, dM, pS] at hE1 ⊢
  simp only [ZT.toZ_eq hpS.andE₂] at hE1 ⊢
  linear_combination hE1

/-- Prime-valuation balance in single-lift volume form:
`d₀ · (v_p(A_tot) + v_p(M_tot)) + m · v_p(det G₀) + v_p(det M(0, m)) = d₀ · (v_p(L_tot) + v_p(K_tot)) + v_p(det G₀) + ∑_{r < m} v_p(det M₁(r))`. -/
theorem val_determinant_lift_chain_single_lifts (T : LiftTriangle) (p m x : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (hValid : Γ ⊢[PRAAx] LiftTriangleValid T m x)
    (hA : Γ ⊢[PRAAx] nonzero (triAlpha T zero m x))
    (hM : Γ ⊢[PRAAx] nonzero (triMu T zero m x))
    (hL : Γ ⊢[PRAAx] nonzero (triLam T zero m x))
    (hK : Γ ⊢[PRAAx] nonzero (triKappa T zero m x))
    (hG₀ : Γ ⊢[PRAAx] nonzero (determinant (T.G₀At x) (T.d₀At x)))
    (hS : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      nonzero (determinant (T.SAt (var 0) (Syn.shift x)) (T.d₀At (Syn.shift x))))) :
    Γ ⊢[PRAAx] nonzero (determinant (nodeGram T zero m x) (T.d₀At x)) ⋏
      ZT.eq
        (ZT.ofNat (T.d₀At x) *
            (value p (triAlpha T zero m x) + value p (triMu T zero m x)) +
          ZT.ofNat m * value p (determinant (T.G₀At x) (T.d₀At x)) +
          value p (determinant (nodeGram T zero m x) (T.d₀At x)))
        (ZT.ofNat (T.d₀At x) *
            (value p (triLam T zero m x) + value p (triKappa T zero m x)) +
          value p (determinant (T.G₀At x) (T.d₀At x)) +
          valSum (detSingleLiftBody T) p m x) := by
  have hMain := val_determinant_lift_chain_exchange T p m x hp hValid hA hM hL hK hG₀ hS
  have hdM_nz := hMain.andE₁
  have hSL := ratProd_detSingleLift T m x hValid
  let d0 := T.d₀At x
  let dG := determinant (T.G₀At x) d0
  have hSL_nz_r : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      nonzero (inst2 (detSingleLiftBody T) (var 0) (Syn.shift x))) := by
    refine .allI (.impI ?_)
    let m₁ := Syn.shift m
    let x₁ := Syn.shift x
    let r : PTm (n + 1) := var 0
    let Δ := lt r m₁ :: Γ.map Fm.shift
    have hValid₁ : Δ ⊢[PRAAx] LiftTriangleValid T m₁ x₁ := by
      simpa only [Δ, m₁, x₁, Fm.shift, subst_LiftTriangleValid, Syn.shift] using hValid.shift.wk
    have hSG := stem_metricGram_eq T m₁ x₁ r hValid₁.andE₁ hValid₁.andE₂.andE₁
      hValid₁.andE₂.andE₂.andE₁ Prf.hyp0
    have hd1 := determinant_congr_matEq _ _ (T.d₀At x₁) hSG
    have hd2 := determinant_matMul (Γ := Δ)
      (transpose (T.SAt r x₁) (T.d₀At x₁) (T.d₀At x₁)) (T.G₀At x₁) (T.d₀At x₁)
    have hdT := determinant_transpose (Γ := Δ) (T.SAt r x₁) (T.d₀At x₁)
    have hdReq := rationalEq_trans hd1 (rationalEq_trans hd2
      (rationalEq_multiply_congr hdT (rationalEq_refl (determinant (T.G₀At x₁) (T.d₀At x₁)))))
    have hrS : Δ ⊢[PRAAx] nonzero (determinant (T.SAt r x₁) (T.d₀At x₁)) := by
      have ha : Δ ⊢[PRAAx] _ := hS.shift.wk.allE r
      simp only [Fm.shift, Fm.subst_all, Fm.subst_imp, subst_lt, subst_nonzero, subst_determinant,
        LiftTriangle.subst_SAt, LiftTriangle.subst_d₀At, up_var_zero, subst_up_shift'',
        Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] at ha
      exact ha.impE Prf.hyp0
    have hrG₀ : Δ ⊢[PRAAx] nonzero (determinant (T.G₀At x₁) (T.d₀At x₁)) := by
      simpa only [Δ, x₁, Fm.shift, subst_nonzero, subst_determinant, LiftTriangle.subst_G₀At,
        LiftTriangle.subst_d₀At, Syn.shift] using hG₀.shift.wk
    have hp₁ : Δ ⊢[PRAAx] prime (Syn.shift p) := by
      simpa only [Δ, Fm.shift, subst_prime, Syn.shift] using hp.shift.wk
    have hProd := (value_multiply (Syn.shift p) _ _ hp₁ hrS hrG₀).andE₁
    rw [inst2_detSingleLiftBody]
    exact nonzero_of_rationalEq hProd hdReq
  have hpSL := value_ratProd (detSingleLiftBody T) p m x hp hSL_nz_r
  have hS' : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      nonzero (inst2 (detStemBody T) (var 0) (Syn.shift x))) := by
    refine .allI (.impI ?_)
    let Δ := lt (var 0) (Syn.shift m) :: Γ.map Fm.shift
    have ha : Δ ⊢[PRAAx] _ := hS.shift.wk.allE (var 0)
    simp only [Fm.shift, Fm.subst_all, Fm.subst_imp, subst_lt, subst_nonzero, subst_determinant,
      LiftTriangle.subst_SAt, LiftTriangle.subst_d₀At, up_var_zero, subst_up_shift'',
      Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] at ha
    rw [inst2_detStemBody]; exact ha.impE Prf.hyp0
  have hpS := value_ratProd (detStemBody T) p m x hp hS'
  have hpPowG := value_power p dG m hp hG₀
  have hpRHS := value_multiply p (power dG m) (ratProd (detStemBody T) m x) hp hpPowG.andE₁ hpS.andE₁
  have hCong := congr_value p _ _ hp hpRHS.andE₁ hSL
  refine .andI hdM_nz (ZT.derive ?_)
  have eMain := ZT.toZ_eq hMain.andE₂
  have eSL := ZT.toZ_eq hCong.andE₂
  rw [ZT.toZ_eq hpSL.andE₂, ZT.toZ_eq hpRHS.andE₂, ZT.toZ_add, ZT.toZ_eq hpPowG.andE₂,
    ZT.toZ_mul, ZT.toZ_eq hpS.andE₂] at eSL
  simp only [ZT.toZ_add, ZT.toZ_mul] at eMain ⊢
  linear_combination eMain - eSL

/-- Good invariant-subspace Gram exchange: if `E : d₀ × d_u` satisfies `S(r) E = E S_good(r)`
for all `r < m`, then restricting `nodeGram T 0 m x` along `E` exchanges to `S_good` along `G₀`:
`(A_tot M_tot) · metricGram (G 0 m) (nodeBasis 0 m · E) = (L_tot K_tot) · (∏ S_good)ᵀ · metricGram G₀ E`. -/
theorem good_subspace_lift_chain_exchange (T : LiftTriangle) (m x E : PTm n)
    (S_good : PTm 2) (d_u : PTm 1)
    (hValid : Γ ⊢[PRAAx] LiftTriangleValid T m x)
    (hInv : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      matEq
        (matMul (T.SAt (var 0) (Syn.shift x)) (Syn.shift E)
          (T.d₀At (Syn.shift x)) (T.d₀At (Syn.shift x)) (inst1 d_u (Syn.shift x)))
        (matMul (Syn.shift E) (inst2 S_good (var 0) (Syn.shift x))
          (T.d₀At (Syn.shift x)) (inst1 d_u (Syn.shift x)) (inst1 d_u (Syn.shift x)))
        (T.d₀At (Syn.shift x)) (inst1 d_u (Syn.shift x)))) :
    Γ ⊢[PRAAx] matEq
      (scaleMat (multiply (triAlpha T zero m x) (triMu T zero m x))
        (metricGram (T.GAt zero m x)
          (matMul (nodeBasis T zero m x) E (T.dimAt zero m x) (T.d₀At x) (inst1 d_u x))
          (T.dimAt zero m x) (inst1 d_u x))
        (inst1 d_u x) (inst1 d_u x))
      (scaleMat (multiply (triLam T zero m x) (triKappa T zero m x))
        (matMul (transpose (matProd S_good d_u m x) (inst1 d_u x) (inst1 d_u x))
          (metricGram (T.G₀At x) E (T.d₀At x) (inst1 d_u x))
          (inst1 d_u x) (inst1 d_u x) (inst1 d_u x))
        (inst1 d_u x) (inst1 d_u x))
      (inst1 d_u x) (inst1 d_u x) := by
  let d0 := T.d₀At x
  let du := inst1 d_u x
  have hEx := gram_triangle_exchange T m x hValid
  have hInterProd := matProd_intertwine_rect T.S S_good T.d₀ d_u E m x hInv
  have hStemInter : Γ ⊢[PRAAx] matEq
      (matMul (stemProd T zero m x) E d0 d0 du)
      (matMul E (matProd S_good d_u m x) d0 du du) d0 du :=
    matEq_trans (matMul_congr_left E d0 d0 du (stemProd_zero_eq_matProd T m x)) hInterProd
  have hMulLR := matMul_congr_left E du d0 du
    (matMul_congr_right (transpose E d0 du) du d0 d0 hEx)
  have hL1 : Γ ⊢[PRAAx] _ := matMul_congr_left E du d0 du
    (scaleMat_mul_left (multiply (triAlpha T zero m x) (triMu T zero m x)) (transpose E d0 du)
      (nodeGram T zero m x) du d0 d0)
  have hL2 : Γ ⊢[PRAAx] _ := scaleMat_mul_right (multiply (triAlpha T zero m x) (triMu T zero m x))
    (matMul (transpose E d0 du) (nodeGram T zero m x) du d0 d0) E du d0 du
  have hL3 : Γ ⊢[PRAAx] _ := scaleMat_congr_matEq
    (rationalEq_refl (multiply (triAlpha T zero m x) (triMu T zero m x)))
    (matEq_symm (metricGram_right_factor (T.GAt zero m x) (nodeBasis T zero m x) E
      (T.dimAt zero m x) d0 du))
  have hR1 : Γ ⊢[PRAAx] _ := matMul_congr_left E du d0 du
    (scaleMat_mul_left (multiply (triLam T zero m x) (triKappa T zero m x)) (transpose E d0 du)
      (matMul (transpose (stemProd T zero m x) d0 d0) (T.G₀At x) d0 d0 d0) du d0 d0)
  have hR2 : Γ ⊢[PRAAx] _ := scaleMat_mul_right (multiply (triLam T zero m x) (triKappa T zero m x))
    (matMul (transpose E d0 du)
      (matMul (transpose (stemProd T zero m x) d0 d0) (T.G₀At x) d0 d0 d0) du d0 d0) E du d0 du
  have hT_SE : Γ ⊢[PRAAx] matEq
      (matMul (transpose E d0 du) (transpose (stemProd T zero m x) d0 d0) du d0 d0)
      (matMul (transpose (matProd S_good d_u m x) du du) (transpose E d0 du) du du d0) du d0 :=
    matEq_trans (matEq_symm (transpose_matMul (stemProd T zero m x) E d0 d0 du))
      (matEq_trans (transpose_congr_matEq hStemInter)
        (transpose_matMul E (matProd S_good d_u m x) d0 du du))
  have hR3 : Γ ⊢[PRAAx] _ := scaleMat_congr_matEq
    (rationalEq_refl (multiply (triLam T zero m x) (triKappa T zero m x)))
    (matEq_trans
      (matMul_congr_left E du d0 du
        (matEq_symm (matMul_assoc (transpose E d0 du) (transpose (stemProd T zero m x) d0 d0)
          (T.G₀At x) du d0 d0 d0)))
      (matEq_trans (matMul_congr_left E du d0 du
        (matMul_congr_left (T.G₀At x) du d0 d0 hT_SE))
        (matEq_trans (matMul_congr_left E du d0 du
          (matMul_assoc (transpose (matProd S_good d_u m x) du du) (transpose E d0 du)
            (T.G₀At x) du du d0 d0))
          (matMul_assoc (transpose (matProd S_good d_u m x) du du)
            (matMul (transpose E d0 du) (T.G₀At x) du d0 d0) E du du d0 du))))
  exact matEq_trans (matEq_symm hL3) (matEq_trans (matEq_symm hL2)
    (matEq_trans (matEq_symm hL1) (matEq_trans hMulLR (matEq_trans hR1 (matEq_trans hR2 hR3)))))

/-- Determinant factorization on an invariant subspace `E : d₀ × d_u`. -/
theorem determinant_good_subspace_lift_chain_exchange (T : LiftTriangle) (m x E : PTm n)
    (S_good : PTm 2) (d_u : PTm 1)
    (hValid : Γ ⊢[PRAAx] LiftTriangleValid T m x)
    (hInv : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      matEq
        (matMul (T.SAt (var 0) (Syn.shift x)) (Syn.shift E)
          (T.d₀At (Syn.shift x)) (T.d₀At (Syn.shift x)) (inst1 d_u (Syn.shift x)))
        (matMul (Syn.shift E) (inst2 S_good (var 0) (Syn.shift x))
          (T.d₀At (Syn.shift x)) (inst1 d_u (Syn.shift x)) (inst1 d_u (Syn.shift x)))
        (T.d₀At (Syn.shift x)) (inst1 d_u (Syn.shift x)))) :
    Γ ⊢[PRAAx] rationalEq
      (multiply (power (multiply (triAlpha T zero m x) (triMu T zero m x)) (inst1 d_u x))
        (determinant (metricGram (T.GAt zero m x)
          (matMul (nodeBasis T zero m x) E (T.dimAt zero m x) (T.d₀At x) (inst1 d_u x))
          (T.dimAt zero m x) (inst1 d_u x)) (inst1 d_u x)))
      (multiply (power (multiply (triLam T zero m x) (triKappa T zero m x)) (inst1 d_u x))
        (multiply (determinant (metricGram (T.G₀At x) E (T.d₀At x) (inst1 d_u x)) (inst1 d_u x))
          (ratProd (detBody S_good d_u) m x))) := by
  let du := inst1 d_u x
  have hEx := good_subspace_lift_chain_exchange T m x E S_good d_u hValid hInv
  have hd0 := determinant_congr_matEq _ _ du hEx
  have hdL := determinant_scaleMat (Γ := Γ) (multiply (triAlpha T zero m x) (triMu T zero m x))
    (metricGram (T.GAt zero m x)
      (matMul (nodeBasis T zero m x) E (T.dimAt zero m x) (T.d₀At x) du)
      (T.dimAt zero m x) du) du
  have hdR := determinant_scaleMat (Γ := Γ) (multiply (triLam T zero m x) (triKappa T zero m x))
    (matMul (transpose (matProd S_good d_u m x) du du)
      (metricGram (T.G₀At x) E (T.d₀At x) du) du du du) du
  have hDetProd := determinant_matMul (Γ := Γ) (transpose (matProd S_good d_u m x) du du)
    (metricGram (T.G₀At x) E (T.d₀At x) du) du
  have hDetTr := determinant_transpose (Γ := Γ) (matProd S_good d_u m x) du
  have hDetS := determinant_matProd (Γ := Γ) S_good d_u m x
  have hStG := rationalEq_trans hDetProd
    (rationalEq_trans
      (rationalEq_multiply_congr (rationalEq_trans hDetTr hDetS) (rationalEq_refl _))
      (rationalEq_multiply_comm (ratProd (detBody S_good d_u) m x) _))
  exact rationalEq_trans (rationalEq_symm hdL) (rationalEq_trans hd0
    (rationalEq_trans hdR (rationalEq_multiply_congr (rationalEq_refl _) hStG)))

/-- Exact prime-valuation identity on an invariant subspace `E : d₀ × d_u`. -/
theorem val_determinant_good_subspace_lift_chain_exchange (T : LiftTriangle) (p m x E : PTm n)
    (S_good : PTm 2) (d_u : PTm 1)
    (hp : Γ ⊢[PRAAx] prime p)
    (hValid : Γ ⊢[PRAAx] LiftTriangleValid T m x)
    (hInv : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      matEq
        (matMul (T.SAt (var 0) (Syn.shift x)) (Syn.shift E)
          (T.d₀At (Syn.shift x)) (T.d₀At (Syn.shift x)) (inst1 d_u (Syn.shift x)))
        (matMul (Syn.shift E) (inst2 S_good (var 0) (Syn.shift x))
          (T.d₀At (Syn.shift x)) (inst1 d_u (Syn.shift x)) (inst1 d_u (Syn.shift x)))
        (T.d₀At (Syn.shift x)) (inst1 d_u (Syn.shift x))))
    (hA : Γ ⊢[PRAAx] nonzero (triAlpha T zero m x))
    (hM : Γ ⊢[PRAAx] nonzero (triMu T zero m x))
    (hL : Γ ⊢[PRAAx] nonzero (triLam T zero m x))
    (hK : Γ ⊢[PRAAx] nonzero (triKappa T zero m x))
    (hGE : Γ ⊢[PRAAx] nonzero (determinant (metricGram (T.G₀At x) E (T.d₀At x) (inst1 d_u x)) (inst1 d_u x)))
    (hS : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      nonzero (determinant (inst2 S_good (var 0) (Syn.shift x)) (inst1 d_u (Syn.shift x))))) :
    Γ ⊢[PRAAx] nonzero (determinant (metricGram (T.GAt zero m x)
        (matMul (nodeBasis T zero m x) E (T.dimAt zero m x) (T.d₀At x) (inst1 d_u x))
        (T.dimAt zero m x) (inst1 d_u x)) (inst1 d_u x)) ⋏
      ZT.eq
        (ZT.ofNat (inst1 d_u x) *
            (value p (triAlpha T zero m x) + value p (triMu T zero m x)) +
          value p (determinant (metricGram (T.GAt zero m x)
            (matMul (nodeBasis T zero m x) E (T.dimAt zero m x) (T.d₀At x) (inst1 d_u x))
            (T.dimAt zero m x) (inst1 d_u x)) (inst1 d_u x)))
        (ZT.ofNat (inst1 d_u x) *
            (value p (triLam T zero m x) + value p (triKappa T zero m x)) +
          value p (determinant (metricGram (T.G₀At x) E (T.d₀At x) (inst1 d_u x)) (inst1 d_u x)) +
          valSum (detBody S_good d_u) p m x) := by
  let du := inst1 d_u x
  let Atot := triAlpha T zero m x
  let Mtot := triMu T zero m x
  let Ltot := triLam T zero m x
  let Ktot := triKappa T zero m x
  have hS' : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      nonzero (inst2 (detBody S_good d_u) (var 0) (Syn.shift x))) := by
    refine .allI (.impI ?_)
    let Δ := lt (var 0) (Syn.shift m) :: Γ.map Fm.shift
    have ha : Δ ⊢[PRAAx] _ := hS.shift.wk.allE (var 0)
    simp only [Fm.shift, Fm.subst_all, Fm.subst_imp, subst_lt, subst_nonzero, subst_determinant,
      subst_inst2, subst_inst1, up_var_zero, subst_up_shift'',
      Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] at ha
    rw [inst2_detBody]; exact ha.impE Prf.hyp0
  have hpAM := value_multiply p Atot Mtot hp hA hM
  have hpPowAM := value_power p (multiply Atot Mtot) du hp hpAM.andE₁
  have hpLK := value_multiply p Ltot Ktot hp hL hK
  have hpPowLK := value_power p (multiply Ltot Ktot) du hp hpLK.andE₁
  have hpS := value_ratProd (detBody S_good d_u) p m x hp hS'
  have hpGS := value_multiply p _ _ hp hGE hpS.andE₁
  have hpR := value_multiply p (power (multiply Ltot Ktot) du) _ hp hpPowLK.andE₁ hpGS.andE₁
  have hcL := congr_value p _ _ hp hpR.andE₁
    (determinant_good_subspace_lift_chain_exchange T m x E S_good d_u hValid hInv)
  have hd_nz := nonzero_right_of_multiply hcL.andE₁
  have hpL := value_multiply p (power (multiply Atot Mtot) du) _ hp hpPowAM.andE₁ hd_nz
  refine .andI hd_nz (ZT.derive ?_)
  have hE1 := ZT.toZ_eq hcL.andE₂
  have hE2 := ZT.toZ_eq hpL.andE₂
  have hE3 := ZT.toZ_eq hpR.andE₂
  rw [hE2, hE3] at hE1
  simp only [ZT.toZ_add, ZT.toZ_eq hpPowAM.andE₂, ZT.toZ_eq hpPowLK.andE₂,
    ZT.toZ_mul, ZT.toZ_eq hpAM.andE₂, ZT.toZ_eq hpLK.andE₂,
    ZT.toZ_eq hpGS.andE₂, ZT.toZ_eq hpS.andE₂] at hE1 ⊢
  linear_combination hE1

/-! ## Section 5: Weighted-Chain Specialization & Kronecker-Product Triangle Transport -/

/-- Weighted lift chain `∏_{t < k} w(t, x) · L(i, t, x)` (`TriangleNorms.lean` weight scaling). -/
def weightedChain (T : LiftTriangle) (w : PTm 2) (i k x : PTm n) : PTm n :=
  scaleMat (ratProd w k x) (chainMat T i k x) (T.dimAt i k x) (T.dimAt i zero x)

ipra_subst weightedChain [subst_scaleMat, subst_ratProd, subst_chainMat, PTm.subst_zero]

theorem weightedChain_zero (T : LiftTriangle) (w : PTm 2) (i x : PTm n) :
    Γ ⊢[PRAAx] matEq (weightedChain T w i zero x) (identityMat (T.dimAt i zero x))
      (T.dimAt i zero x) (T.dimAt i zero x) :=
  matEq_trans
    (scaleMat_congr_matEq (rationalEq_of_eq (ratProd_zero (Γ := Γ) w x))
      (matEq_of_eq (chainMat_zero (Γ := Γ) T i x)))
    (scaleMat_one _ _ _)

theorem weightedChain_succ (T : LiftTriangle) (w : PTm 2) (i k x : PTm n) :
    Γ ⊢[PRAAx] matEq (weightedChain T w i (succ k) x)
      (scaleMat (inst2 w k x)
        (matMul (T.LAt i k x) (weightedChain T w i k x)
          (T.dimAt i (succ k) x) (T.dimAt i k x) (T.dimAt i zero x))
        (T.dimAt i (succ k) x) (T.dimAt i zero x))
      (T.dimAt i (succ k) x) (T.dimAt i zero x) := by
  have p1 : Γ ⊢[PRAAx] _ := scaleMat_congr_matEq
    (rationalEq_trans (rationalEq_of_eq (ratProd_succ (Γ := Γ) w k x))
      (rationalEq_multiply_comm (Γ := Γ) (ratProd w k x) (inst2 w k x)))
    (matEq_of_eq (chainMat_succ (Γ := Γ) T i k x)
      (M := T.dimAt i (succ k) x) (N := T.dimAt i zero x))
  have p2 : Γ ⊢[PRAAx] _ := matEq_symm (scaleMat_scaleMat (inst2 w k x) (ratProd w k x)
    (matMul (T.LAt i k x) (chainMat T i k x) (T.dimAt i (succ k) x) (T.dimAt i k x) (T.dimAt i zero x))
    (T.dimAt i (succ k) x) (T.dimAt i zero x))
  have p3 : Γ ⊢[PRAAx] _ := scaleMat_congr_matEq (rationalEq_refl (inst2 w k x))
    (matEq_symm (scaleMat_mul_left (ratProd w k x) (T.LAt i k x) (chainMat T i k x)
      (T.dimAt i (succ k) x) (T.dimAt i k x) (T.dimAt i zero x)))
  exact matEq_trans p1 (matEq_trans p2 p3)

theorem metricGram_weightedChain (T : LiftTriangle) (w : PTm 2) (i k x : PTm n) :
    Γ ⊢[PRAAx] matEq
      (metricGram (T.GAt i k x)
        (matMul (weightedChain T w i k x) (T.JAt i x) (T.dimAt i k x) (T.dimAt i zero x) (T.d₀At x))
        (T.dimAt i k x) (T.d₀At x))
      (scaleMat (multiply (ratProd w k x) (ratProd w k x))
        (nodeGram T i k x) (T.d₀At x) (T.d₀At x))
      (T.d₀At x) (T.d₀At x) := by
  have hB : Γ ⊢[PRAAx] _ := scaleMat_mul_right (ratProd w k x) (chainMat T i k x) (T.JAt i x)
    (T.dimAt i k x) (T.dimAt i zero x) (T.d₀At x)
  exact matEq_trans
    (metricGram_congr_matEq (matEq_refl (T.GAt i k x) (T.dimAt i k x) (T.dimAt i k x)) hB)
    (metricGram_scale_basis (T.GAt i k x) (ratProd w k x) (nodeBasis T i k x) (T.dimAt i k x) (T.d₀At x))

/-- Cleared determinant exchange law for a weighted lift chain at `(0, m)`. -/
theorem determinant_weightedChain_exchange (T : LiftTriangle) (w : PTm 2) (m x : PTm n)
    (hValid : Γ ⊢[PRAAx] LiftTriangleValid T m x) :
    Γ ⊢[PRAAx] rationalEq
      (multiply (power (multiply (triAlpha T zero m x) (triMu T zero m x)) (T.d₀At x))
        (determinant (metricGram (T.GAt zero m x)
          (matMul (weightedChain T w zero m x) (T.JAt zero x)
            (T.dimAt zero m x) (T.dimAt zero zero x) (T.d₀At x))
          (T.dimAt zero m x) (T.d₀At x)) (T.d₀At x)))
      (multiply (power (multiply (ratProd w m x) (ratProd w m x)) (T.d₀At x))
        (multiply (power (multiply (triLam T zero m x) (triKappa T zero m x)) (T.d₀At x))
          (multiply (determinant (T.G₀At x) (T.d₀At x)) (ratProd (detStemBody T) m x)))) := by
  let d0 := T.d₀At x
  let pAM := power (multiply (triAlpha T zero m x) (triMu T zero m x)) d0
  let pW2 := power (multiply (ratProd w m x) (ratProd w m x)) d0
  have hd1 := determinant_congr_matEq _ _ d0 (metricGram_weightedChain (Γ := Γ) T w zero m x)
  have hd2 := determinant_scaleMat (Γ := Γ) (multiply (ratProd w m x) (ratProd w m x))
    (nodeGram T zero m x) d0
  have hL := rationalEq_multiply_congr (rationalEq_refl pAM) (rationalEq_trans hd1 hd2)
  have hAssoc1 := rationalEq_symm (rationalEq_multiply_assoc (Γ := Γ) pAM pW2
    (determinant (nodeGram T zero m x) d0))
  have hComm := rationalEq_multiply_congr (rationalEq_multiply_comm (Γ := Γ) pAM pW2)
    (rationalEq_refl (determinant (nodeGram T zero m x) d0))
  have hAssoc2 := rationalEq_multiply_assoc (Γ := Γ) pW2 pAM (determinant (nodeGram T zero m x) d0)
  have hEx := rationalEq_multiply_congr (rationalEq_refl pW2) (determinant_lift_chain_exchange T m x hValid)
  exact rationalEq_trans hL (rationalEq_trans hAssoc1 (rationalEq_trans hComm (rationalEq_trans hAssoc2 hEx)))

/-! ### Kronecker Product of Lift Triangles -/

private def lift3X1 (t : PTm 3) : PTm 3 := Syn.subst ![var 0, var 1, fstT (var 2)] t
private def lift3X2 (t : PTm 3) : PTm 3 := Syn.subst ![var 0, var 1, sndT (var 2)] t
private def lift2X1 (t : PTm 2) : PTm 2 := Syn.subst ![var 0, fstT (var 1)] t
private def lift2X2 (t : PTm 2) : PTm 2 := Syn.subst ![var 0, sndT (var 1)] t
private def lift1X1 (t : PTm 1) : PTm 1 := Syn.subst ![fstT (var 0)] t
private def lift1X2 (t : PTm 1) : PTm 1 := Syn.subst ![sndT (var 0)] t
private def lift1to2X1 (t : PTm 1) : PTm 2 := inst1 t (fstT (var 1))
private def lift1to2X2 (t : PTm 1) : PTm 2 := inst1 t (sndT (var 1))

/-- Tensor (Kronecker) product `T₁ ⊗ T₂` of two lift triangles sharing `(i, k)` indexing,
with paired parameter `pairT x₁ x₂`. -/
def kronTriangle (T₁ T₂ : LiftTriangle) : LiftTriangle where
  dim := lift3X1 T₁.dim * lift3X2 T₂.dim
  G := matKron (lift3X1 T₁.G) (lift3X2 T₂.G) (lift3X1 T₁.dim) (lift3X1 T₁.dim)
    (lift3X2 T₂.dim) (lift3X2 T₂.dim)
  L := matKron (lift3X1 T₁.L) (lift3X2 T₂.L)
    (inst3 T₁.dim (var 0) (succ (var 1)) (fstT (var 2))) (lift3X1 T₁.dim)
    (inst3 T₂.dim (var 0) (succ (var 1)) (sndT (var 2))) (lift3X2 T₂.dim)
  D := matKron (lift3X1 T₁.D) (lift3X2 T₂.D)
    (inst3 T₁.dim (succ (var 0)) (var 1) (fstT (var 2)))
    (inst3 T₁.dim (var 0) (succ (var 1)) (fstT (var 2)))
    (inst3 T₂.dim (succ (var 0)) (var 1) (sndT (var 2)))
    (inst3 T₂.dim (var 0) (succ (var 1)) (sndT (var 2)))
  Ladj := matKron (lift3X1 T₁.Ladj) (lift3X2 T₂.Ladj)
    (lift3X1 T₁.dim) (inst3 T₁.dim (var 0) (succ (var 1)) (fstT (var 2)))
    (lift3X2 T₂.dim) (inst3 T₂.dim (var 0) (succ (var 1)) (sndT (var 2)))
  J := matKron (lift2X1 T₁.J) (lift2X2 T₂.J)
    (inst3 T₁.dim (var 0) zero (fstT (var 1))) (lift1to2X1 T₁.d₀)
    (inst3 T₂.dim (var 0) zero (sndT (var 1))) (lift1to2X2 T₂.d₀)
  S := matKron (lift2X1 T₁.S) (lift2X2 T₂.S)
    (lift1to2X1 T₁.d₀) (lift1to2X1 T₁.d₀) (lift1to2X2 T₂.d₀) (lift1to2X2 T₂.d₀)
  d₀ := lift1X1 T₁.d₀ * lift1X2 T₂.d₀
  G₀ := matKron (lift1X1 T₁.G₀) (lift1X2 T₂.G₀)
    (lift1X1 T₁.d₀) (lift1X1 T₁.d₀) (lift1X2 T₂.d₀) (lift1X2 T₂.d₀)
  lam := multiply (lift3X1 T₁.lam) (lift3X2 T₂.lam)
  alpha := multiply (lift3X1 T₁.alpha) (lift3X2 T₂.alpha)
  mu := multiply (lift3X1 T₁.mu) (lift3X2 T₂.mu)
  kappa := multiply (lift3X1 T₁.kappa) (lift3X2 T₂.kappa)

private theorem inst3_lift3X1 (t : PTm 3) (i k x₁ x₂ : PTm n) :
    Γ ⊢[PRAAx] inst3 (lift3X1 t) i k (pairT x₁ x₂) ≐ inst3 t i k x₁ := by
  have hsub : inst3 (lift3X1 t) i k (pairT x₁ x₂) = inst3 t i k (fstT (pairT x₁ x₂)) := by
    simp only [lift3X1, inst3, Syn.subst_subst, subst_fstT, subst_vecCons, subst_vecEmpty,
      Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
  rw [hsub]
  exact congrInst3 t (.eqRefl i) (.eqRefl k) (fst_pair x₁ x₂)

private theorem inst3_lift3X2 (t : PTm 3) (i k x₁ x₂ : PTm n) :
    Γ ⊢[PRAAx] inst3 (lift3X2 t) i k (pairT x₁ x₂) ≐ inst3 t i k x₂ := by
  have hsub : inst3 (lift3X2 t) i k (pairT x₁ x₂) = inst3 t i k (sndT (pairT x₁ x₂)) := by
    simp only [lift3X2, inst3, Syn.subst_subst, subst_sndT, subst_vecCons, subst_vecEmpty,
      Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
  rw [hsub]
  exact congrInst3 t (.eqRefl i) (.eqRefl k) (snd_pair x₁ x₂)

private theorem inst2_lift2X1 (t : PTm 2) (i x₁ x₂ : PTm n) :
    Γ ⊢[PRAAx] inst2 (lift2X1 t) i (pairT x₁ x₂) ≐ inst2 t i x₁ := by
  have hsub : inst2 (lift2X1 t) i (pairT x₁ x₂) = inst2 t i (fstT (pairT x₁ x₂)) := by
    simp only [lift2X1, inst2, Syn.subst_subst, subst_fstT, subst_vecCons, subst_vecEmpty,
      Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hsub]
  exact congrInst2 t (.eqRefl i) (fst_pair x₁ x₂)

private theorem inst2_lift2X2 (t : PTm 2) (i x₁ x₂ : PTm n) :
    Γ ⊢[PRAAx] inst2 (lift2X2 t) i (pairT x₁ x₂) ≐ inst2 t i x₂ := by
  have hsub : inst2 (lift2X2 t) i (pairT x₁ x₂) = inst2 t i (sndT (pairT x₁ x₂)) := by
    simp only [lift2X2, inst2, Syn.subst_subst, subst_sndT, subst_vecCons, subst_vecEmpty,
      Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hsub]
  exact congrInst2 t (.eqRefl i) (snd_pair x₁ x₂)

private theorem inst1_lift1X1 (t : PTm 1) (x₁ x₂ : PTm n) :
    Γ ⊢[PRAAx] inst1 (lift1X1 t) (pairT x₁ x₂) ≐ inst1 t x₁ := by
  have hsub : inst1 (lift1X1 t) (pairT x₁ x₂) = inst1 t (fstT (pairT x₁ x₂)) := by
    simp only [lift1X1, inst1, Syn.subst_subst, subst_fstT, subst_vecCons, subst_vecEmpty,
      Syn.subst_var, Matrix.cons_val_zero]
  rw [hsub]
  exact congrInst1 t (fst_pair x₁ x₂)

private theorem inst1_lift1X2 (t : PTm 1) (x₁ x₂ : PTm n) :
    Γ ⊢[PRAAx] inst1 (lift1X2 t) (pairT x₁ x₂) ≐ inst1 t x₂ := by
  have hsub : inst1 (lift1X2 t) (pairT x₁ x₂) = inst1 t (sndT (pairT x₁ x₂)) := by
    simp only [lift1X2, inst1, Syn.subst_subst, subst_sndT, subst_vecCons, subst_vecEmpty,
      Syn.subst_var, Matrix.cons_val_zero]
  rw [hsub]
  exact congrInst1 t (snd_pair x₁ x₂)

private theorem inst2_lift1to2X1 (t : PTm 1) (i x₁ x₂ : PTm n) :
    Γ ⊢[PRAAx] inst2 (lift1to2X1 t) i (pairT x₁ x₂) ≐ inst1 t x₁ := by
  have hsub : inst2 (lift1to2X1 t) i (pairT x₁ x₂) = inst1 t (fstT (pairT x₁ x₂)) := by
    simp only [lift1to2X1, inst2, subst_inst1, subst_fstT, Syn.subst_var,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons]
  rw [hsub]
  exact congrInst1 t (fst_pair x₁ x₂)

private theorem inst2_lift1to2X2 (t : PTm 1) (i x₁ x₂ : PTm n) :
    Γ ⊢[PRAAx] inst2 (lift1to2X2 t) i (pairT x₁ x₂) ≐ inst1 t x₂ := by
  have hsub : inst2 (lift1to2X2 t) i (pairT x₁ x₂) = inst1 t (sndT (pairT x₁ x₂)) := by
    simp only [lift1to2X2, inst2, subst_inst1, subst_sndT, Syn.subst_var,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons]
  rw [hsub]
  exact congrInst1 t (snd_pair x₁ x₂)

private theorem scaleMat_mul_matKron (s₁ s₂ A₁ A₂ m₁ n₁ m₂ n₂ : PTm n) :
    Γ ⊢[PRAAx] matEq
      (scaleMat (multiply s₁ s₂) (matKron A₁ A₂ m₁ n₁ m₂ n₂) (m₁ * m₂) (n₁ * n₂))
      (matKron (scaleMat s₁ A₁ m₁ n₁) (scaleMat s₂ A₂ m₂ n₂) m₁ n₁ m₂ n₂) (m₁ * m₂) (n₁ * n₂) := by
  have h1 : Γ ⊢[PRAAx] _ := matEq_symm (scaleMat_scaleMat s₁ s₂ (matKron A₁ A₂ m₁ n₁ m₂ n₂) (m₁ * m₂) (n₁ * n₂))
  have h2 : Γ ⊢[PRAAx] _ := scaleMat_congr_matEq (rationalEq_refl s₁)
    (matEq_symm (matKron_scale_right s₂ A₁ A₂ m₁ n₁ m₂ n₂))
  have h3 : Γ ⊢[PRAAx] _ := matEq_symm (matKron_scale_left s₁ A₁ (scaleMat s₂ A₂ m₂ n₂) m₁ n₁ m₂ n₂)
  exact matEq_trans h1 (matEq_trans h2 h3)

private theorem kron_dimAt (T₁ T₂ : LiftTriangle) (i k x₁ x₂ : PTm n) :
    Γ ⊢[PRAAx] (kronTriangle T₁ T₂).dimAt i k (pairT x₁ x₂) ≐
      T₁.dimAt i k x₁ * T₂.dimAt i k x₂ := by
  simp only [LiftTriangle.dimAt, kronTriangle, inst3, PTm.subst_mul]
  exact congrMul (inst3_lift3X1 T₁.dim i k x₁ x₂) (inst3_lift3X2 T₂.dim i k x₁ x₂)

private theorem kron_d₀At (T₁ T₂ : LiftTriangle) (x₁ x₂ : PTm n) :
    Γ ⊢[PRAAx] (kronTriangle T₁ T₂).d₀At (pairT x₁ x₂) ≐ T₁.d₀At x₁ * T₂.d₀At x₂ := by
  simp only [LiftTriangle.d₀At, kronTriangle, inst1, PTm.subst_mul]
  exact congrMul (inst1_lift1X1 T₁.d₀ x₁ x₂) (inst1_lift1X2 T₂.d₀ x₁ x₂)

private theorem kron_G₀At (T₁ T₂ : LiftTriangle) (x₁ x₂ : PTm n) :
    Γ ⊢[PRAAx] (kronTriangle T₁ T₂).G₀At (pairT x₁ x₂) ≐
      matKron (T₁.G₀At x₁) (T₂.G₀At x₂) (T₁.d₀At x₁) (T₁.d₀At x₁) (T₂.d₀At x₂) (T₂.d₀At x₂) := by
  simp only [LiftTriangle.G₀At, kronTriangle, inst1, subst_matKron]
  exact congrMatKron (inst1_lift1X1 T₁.G₀ x₁ x₂) (inst1_lift1X2 T₂.G₀ x₁ x₂)
    (inst1_lift1X1 T₁.d₀ x₁ x₂) (inst1_lift1X1 T₁.d₀ x₁ x₂)
    (inst1_lift1X2 T₂.d₀ x₁ x₂) (inst1_lift1X2 T₂.d₀ x₁ x₂)

private theorem kron_GAt (T₁ T₂ : LiftTriangle) (i k x₁ x₂ : PTm n) :
    Γ ⊢[PRAAx] (kronTriangle T₁ T₂).GAt i k (pairT x₁ x₂) ≐
      matKron (T₁.GAt i k x₁) (T₂.GAt i k x₂)
        (T₁.dimAt i k x₁) (T₁.dimAt i k x₁) (T₂.dimAt i k x₂) (T₂.dimAt i k x₂) := by
  simp only [LiftTriangle.GAt, kronTriangle, inst3, subst_matKron]
  exact congrMatKron (inst3_lift3X1 T₁.G i k x₁ x₂) (inst3_lift3X2 T₂.G i k x₁ x₂)
    (inst3_lift3X1 T₁.dim i k x₁ x₂) (inst3_lift3X1 T₁.dim i k x₁ x₂)
    (inst3_lift3X2 T₂.dim i k x₁ x₂) (inst3_lift3X2 T₂.dim i k x₁ x₂)

private theorem kron_JAt (T₁ T₂ : LiftTriangle) (i x₁ x₂ : PTm n) :
    Γ ⊢[PRAAx] (kronTriangle T₁ T₂).JAt i (pairT x₁ x₂) ≐
      matKron (T₁.JAt i x₁) (T₂.JAt i x₂)
        (T₁.dimAt i zero x₁) (T₁.d₀At x₁) (T₂.dimAt i zero x₂) (T₂.d₀At x₂) := by
  rw [LiftTriangle.JAt, kronTriangle, inst2]
  simp only [subst_matKron, subst_inst3, subst_fstT, subst_sndT, PTm.subst_zero, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons]
  exact congrMatKron (inst2_lift2X1 T₁.J i x₁ x₂) (inst2_lift2X2 T₂.J i x₁ x₂)
    (congrInst3 T₁.dim (.eqRefl i) (.eqRefl zero) (fst_pair x₁ x₂)) (inst2_lift1to2X1 T₁.d₀ i x₁ x₂)
    (congrInst3 T₂.dim (.eqRefl i) (.eqRefl zero) (snd_pair x₁ x₂)) (inst2_lift1to2X2 T₂.d₀ i x₁ x₂)

private theorem kron_LAt (T₁ T₂ : LiftTriangle) (i k x₁ x₂ : PTm n) :
    Γ ⊢[PRAAx] (kronTriangle T₁ T₂).LAt i k (pairT x₁ x₂) ≐
      matKron (T₁.LAt i k x₁) (T₂.LAt i k x₂)
        (T₁.dimAt i (succ k) x₁) (T₁.dimAt i k x₁) (T₂.dimAt i (succ k) x₂) (T₂.dimAt i k x₂) := by
  rw [LiftTriangle.LAt, kronTriangle, inst3]
  simp only [subst_matKron, subst_inst3, subst_fstT, subst_sndT, PTm.subst_succ, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  exact congrMatKron (inst3_lift3X1 T₁.L i k x₁ x₂) (inst3_lift3X2 T₂.L i k x₁ x₂)
    (congrInst3 T₁.dim (.eqRefl i) (.eqRefl (succ k)) (fst_pair x₁ x₂)) (inst3_lift3X1 T₁.dim i k x₁ x₂)
    (congrInst3 T₂.dim (.eqRefl i) (.eqRefl (succ k)) (snd_pair x₁ x₂)) (inst3_lift3X2 T₂.dim i k x₁ x₂)

private theorem kron_DAt (T₁ T₂ : LiftTriangle) (i k x₁ x₂ : PTm n) :
    Γ ⊢[PRAAx] (kronTriangle T₁ T₂).DAt i k (pairT x₁ x₂) ≐
      matKron (T₁.DAt i k x₁) (T₂.DAt i k x₂)
        (T₁.dimAt (succ i) k x₁) (T₁.dimAt i (succ k) x₁)
        (T₂.dimAt (succ i) k x₂) (T₂.dimAt i (succ k) x₂) := by
  rw [LiftTriangle.DAt, kronTriangle, inst3]
  simp only [subst_matKron, subst_inst3, subst_fstT, subst_sndT, PTm.subst_succ, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  exact congrMatKron (inst3_lift3X1 T₁.D i k x₁ x₂) (inst3_lift3X2 T₂.D i k x₁ x₂)
    (congrInst3 T₁.dim (.eqRefl (succ i)) (.eqRefl k) (fst_pair x₁ x₂))
    (congrInst3 T₁.dim (.eqRefl i) (.eqRefl (succ k)) (fst_pair x₁ x₂))
    (congrInst3 T₂.dim (.eqRefl (succ i)) (.eqRefl k) (snd_pair x₁ x₂))
    (congrInst3 T₂.dim (.eqRefl i) (.eqRefl (succ k)) (snd_pair x₁ x₂))

private theorem kron_LadjAt (T₁ T₂ : LiftTriangle) (i k x₁ x₂ : PTm n) :
    Γ ⊢[PRAAx] (kronTriangle T₁ T₂).LadjAt i k (pairT x₁ x₂) ≐
      matKron (T₁.LadjAt i k x₁) (T₂.LadjAt i k x₂)
        (T₁.dimAt i k x₁) (T₁.dimAt i (succ k) x₁) (T₂.dimAt i k x₂) (T₂.dimAt i (succ k) x₂) := by
  rw [LiftTriangle.LadjAt, kronTriangle, inst3]
  simp only [subst_matKron, subst_inst3, subst_fstT, subst_sndT, PTm.subst_succ, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  exact congrMatKron (inst3_lift3X1 T₁.Ladj i k x₁ x₂) (inst3_lift3X2 T₂.Ladj i k x₁ x₂)
    (inst3_lift3X1 T₁.dim i k x₁ x₂) (congrInst3 T₁.dim (.eqRefl i) (.eqRefl (succ k)) (fst_pair x₁ x₂))
    (inst3_lift3X2 T₂.dim i k x₁ x₂) (congrInst3 T₂.dim (.eqRefl i) (.eqRefl (succ k)) (snd_pair x₁ x₂))

private theorem kron_SAt (T₁ T₂ : LiftTriangle) (i x₁ x₂ : PTm n) :
    Γ ⊢[PRAAx] (kronTriangle T₁ T₂).SAt i (pairT x₁ x₂) ≐
      matKron (T₁.SAt i x₁) (T₂.SAt i x₂) (T₁.d₀At x₁) (T₁.d₀At x₁) (T₂.d₀At x₂) (T₂.d₀At x₂) := by
  rw [LiftTriangle.SAt, kronTriangle, inst2]
  simp only [subst_matKron]
  exact congrMatKron (inst2_lift2X1 T₁.S i x₁ x₂) (inst2_lift2X2 T₂.S i x₁ x₂)
    (inst2_lift1to2X1 T₁.d₀ i x₁ x₂) (inst2_lift1to2X1 T₁.d₀ i x₁ x₂)
    (inst2_lift1to2X2 T₂.d₀ i x₁ x₂) (inst2_lift1to2X2 T₂.d₀ i x₁ x₂)

private theorem kron_lamAt (T₁ T₂ : LiftTriangle) (i k x₁ x₂ : PTm n) :
    Γ ⊢[PRAAx] (kronTriangle T₁ T₂).lamAt i k (pairT x₁ x₂) ≐
      multiply (T₁.lamAt i k x₁) (T₂.lamAt i k x₂) := by
  simp only [LiftTriangle.lamAt, kronTriangle, inst3, subst_multiply]
  exact RationalAlgebra.multiply_congr (inst3_lift3X1 T₁.lam i k x₁ x₂) (inst3_lift3X2 T₂.lam i k x₁ x₂)

private theorem kron_alphaAt (T₁ T₂ : LiftTriangle) (i k x₁ x₂ : PTm n) :
    Γ ⊢[PRAAx] (kronTriangle T₁ T₂).alphaAt i k (pairT x₁ x₂) ≐
      multiply (T₁.alphaAt i k x₁) (T₂.alphaAt i k x₂) := by
  simp only [LiftTriangle.alphaAt, kronTriangle, inst3, subst_multiply]
  exact RationalAlgebra.multiply_congr (inst3_lift3X1 T₁.alpha i k x₁ x₂) (inst3_lift3X2 T₂.alpha i k x₁ x₂)

private theorem kron_muAt (T₁ T₂ : LiftTriangle) (i k x₁ x₂ : PTm n) :
    Γ ⊢[PRAAx] (kronTriangle T₁ T₂).muAt i k (pairT x₁ x₂) ≐
      multiply (T₁.muAt i k x₁) (T₂.muAt i k x₂) := by
  simp only [LiftTriangle.muAt, kronTriangle, inst3, subst_multiply]
  exact RationalAlgebra.multiply_congr (inst3_lift3X1 T₁.mu i k x₁ x₂) (inst3_lift3X2 T₂.mu i k x₁ x₂)

private theorem kron_kappaAt (T₁ T₂ : LiftTriangle) (i k x₁ x₂ : PTm n) :
    Γ ⊢[PRAAx] (kronTriangle T₁ T₂).kappaAt i k (pairT x₁ x₂) ≐
      multiply (T₁.kappaAt i k x₁) (T₂.kappaAt i k x₂) := by
  simp only [LiftTriangle.kappaAt, kronTriangle, inst3, subst_multiply]
  exact RationalAlgebra.multiply_congr (inst3_lift3X1 T₁.kappa i k x₁ x₂) (inst3_lift3X2 T₂.kappa i k x₁ x₂)

private theorem kronTriangle_baseIsometry (T₁ T₂ : LiftTriangle) (m x₁ x₂ : PTm n)
    (h₁ : Γ ⊢[PRAAx] LiftTriangleValid T₁ m x₁)
    (h₂ : Γ ⊢[PRAAx] LiftTriangleValid T₂ m x₂) :
    Γ ⊢[PRAAx] BaseIsometry (kronTriangle T₁ T₂) m (pairT x₁ x₂) := by
  let T := kronTriangle T₁ T₂
  let x := pairT x₁ x₂
  refine .allI (.impI ?_)
  let m₁ := Syn.shift m
  let y₁ := Syn.shift x₁
  let y₂ := Syn.shift x₂
  let y := pairT y₁ y₂
  let i : PTm (n + 1) := var 0
  let Δ := lt i (succ m₁) :: Γ.map Fm.shift
  have sy : Syn.shift x = y := by simp only [x, y, y₁, y₂, Syn.shift, subst_pairT]
  rw [sy]
  have h1 : Δ ⊢[PRAAx] BaseIsometry T₁ m₁ y₁ := by
    simpa only [Δ, m₁, y₁, Fm.shift, subst_BaseIsometry, Syn.shift] using h₁.andE₁.shift.wk
  have h2 : Δ ⊢[PRAAx] BaseIsometry T₂ m₁ y₂ := by
    simpa only [Δ, m₁, y₂, Fm.shift, subst_BaseIsometry, Syn.shift] using h₂.andE₁.shift.wk
  have b1 := baseIsometry_at h1 Prf.hyp0
  have b2 := baseIsometry_at h2 Prf.hyp0
  have eL := congrMetricGram (kron_GAt (Γ := Δ) T₁ T₂ i zero y₁ y₂) (kron_JAt (Γ := Δ) T₁ T₂ i y₁ y₂)
    (kron_dimAt T₁ T₂ i zero y₁ y₂) (kron_d₀At T₁ T₂ y₁ y₂)
  have hMG := metricGram_matKron (Γ := Δ) (T₁.GAt i zero y₁) (T₂.GAt i zero y₂)
    (T₁.JAt i y₁) (T₂.JAt i y₂) (T₁.dimAt i zero y₁) (T₁.d₀At y₁) (T₂.dimAt i zero y₂) (T₂.d₀At y₂)
  have hK := matKron_congr_matEq b1 b2
  have hG0 := matEq_of_eq (kron_G₀At (Γ := Δ) T₁ T₂ y₁ y₂).eqSymm
    (M := T₁.d₀At y₁ * T₂.d₀At y₂) (N := T₁.d₀At y₁ * T₂.d₀At y₂)
  have hd := kron_d₀At (Γ := Δ) T₁ T₂ y₁ y₂
  exact matEq_congr (.eqRefl _) (.eqRefl _) hd.eqSymm hd.eqSymm
    (matEq_trans
      (matEq_of_eq eL (M := T₁.d₀At y₁ * T₂.d₀At y₂) (N := T₁.d₀At y₁ * T₂.d₀At y₂))
      (matEq_trans hMG (matEq_trans hK hG0)))

private theorem kronTriangle_firstAdjoint (T₁ T₂ : LiftTriangle) (m x₁ x₂ : PTm n)
    (h₁ : Γ ⊢[PRAAx] LiftTriangleValid T₁ m x₁)
    (h₂ : Γ ⊢[PRAAx] LiftTriangleValid T₂ m x₂) :
    Γ ⊢[PRAAx] FirstAdjoint (kronTriangle T₁ T₂) m (pairT x₁ x₂) := by
  let T := kronTriangle T₁ T₂
  let x := pairT x₁ x₂
  refine .allI (.impI ?_)
  let m₁ := Syn.shift m
  let y₁ := Syn.shift x₁
  let y₂ := Syn.shift x₂
  let y := pairT y₁ y₂
  let i : PTm (n + 1) := var 0
  let Δ := lt i m₁ :: Γ.map Fm.shift
  have sy : Syn.shift x = y := by simp only [x, y, y₁, y₂, Syn.shift, subst_pairT]
  rw [sy]
  have h1 : Δ ⊢[PRAAx] FirstAdjoint T₁ m₁ y₁ := by
    simpa only [Δ, m₁, y₁, Fm.shift, subst_FirstAdjoint, Syn.shift] using h₁.andE₂.andE₁.shift.wk
  have h2 : Δ ⊢[PRAAx] FirstAdjoint T₂ m₁ y₂ := by
    simpa only [Δ, m₁, y₂, Fm.shift, subst_FirstAdjoint, Syn.shift] using h₂.andE₂.andE₁.shift.wk
  have f1 := firstAdjoint_at h1 Prf.hyp0
  have f2 := firstAdjoint_at h2 Prf.hyp0
  have hKron1 := matMul_matKron (Γ := Δ) (T₁.GAt i one y₁) (T₂.GAt i one y₂)
    (matMul (T₁.LAt i zero y₁) (T₁.JAt i y₁) (T₁.dimAt i one y₁) (T₁.dimAt i zero y₁) (T₁.d₀At y₁))
    (matMul (T₂.LAt i zero y₂) (T₂.JAt i y₂) (T₂.dimAt i one y₂) (T₂.dimAt i zero y₂) (T₂.d₀At y₂))
    (T₁.dimAt i one y₁) (T₁.dimAt i one y₁) (T₁.d₀At y₁)
    (T₂.dimAt i one y₂) (T₂.dimAt i one y₂) (T₂.d₀At y₂)
  have hKronL : Δ ⊢[PRAAx] _ := matMul_congr_right (Γ := Δ)
    (matKron (T₁.GAt i one y₁) (T₂.GAt i one y₂) (T₁.dimAt i one y₁) (T₁.dimAt i one y₁)
      (T₂.dimAt i one y₂) (T₂.dimAt i one y₂))
    (T₁.dimAt i one y₁ * T₂.dimAt i one y₂) (T₁.dimAt i one y₁ * T₂.dimAt i one y₂)
    (T₁.d₀At y₁ * T₂.d₀At y₂)
    (matMul_matKron (Γ := Δ) (T₁.LAt i zero y₁) (T₂.LAt i zero y₂) (T₁.JAt i y₁) (T₂.JAt i y₂)
      (T₁.dimAt i one y₁) (T₁.dimAt i zero y₁) (T₁.d₀At y₁)
      (T₂.dimAt i one y₂) (T₂.dimAt i zero y₂) (T₂.d₀At y₂))
  have hKronR0 := matMul_matKron (Γ := Δ)
    (matMul (transpose (T₁.DAt i zero y₁) (T₁.dimAt (succ i) zero y₁) (T₁.dimAt i one y₁))
      (T₁.GAt (succ i) zero y₁) (T₁.dimAt i one y₁) (T₁.dimAt (succ i) zero y₁) (T₁.dimAt (succ i) zero y₁))
    (matMul (transpose (T₂.DAt i zero y₂) (T₂.dimAt (succ i) zero y₂) (T₂.dimAt i one y₂))
      (T₂.GAt (succ i) zero y₂) (T₂.dimAt i one y₂) (T₂.dimAt (succ i) zero y₂) (T₂.dimAt (succ i) zero y₂))
    (T₁.JAt (succ i) y₁) (T₂.JAt (succ i) y₂)
    (T₁.dimAt i one y₁) (T₁.dimAt (succ i) zero y₁) (T₁.d₀At y₁)
    (T₂.dimAt i one y₂) (T₂.dimAt (succ i) zero y₂) (T₂.d₀At y₂)
  have hKronR1 : Δ ⊢[PRAAx] _ := matMul_congr_left (Γ := Δ)
    (matKron (T₁.JAt (succ i) y₁) (T₂.JAt (succ i) y₂)
      (T₁.dimAt (succ i) zero y₁) (T₁.d₀At y₁) (T₂.dimAt (succ i) zero y₂) (T₂.d₀At y₂))
    (T₁.dimAt i one y₁ * T₂.dimAt i one y₂) (T₁.dimAt (succ i) zero y₁ * T₂.dimAt (succ i) zero y₂)
    (T₁.d₀At y₁ * T₂.d₀At y₂)
    (matEq_trans
      (matMul_congr_left (Γ := Δ)
        (matKron (T₁.GAt (succ i) zero y₁) (T₂.GAt (succ i) zero y₂)
          (T₁.dimAt (succ i) zero y₁) (T₁.dimAt (succ i) zero y₁)
          (T₂.dimAt (succ i) zero y₂) (T₂.dimAt (succ i) zero y₂))
        (T₁.dimAt i one y₁ * T₂.dimAt i one y₂)
        (T₁.dimAt (succ i) zero y₁ * T₂.dimAt (succ i) zero y₂)
        (T₁.dimAt (succ i) zero y₁ * T₂.dimAt (succ i) zero y₂)
        (transpose_matKron (T₁.DAt i zero y₁) (T₂.DAt i zero y₂)
          (T₁.dimAt (succ i) zero y₁) (T₁.dimAt i one y₁)
          (T₂.dimAt (succ i) zero y₂) (T₂.dimAt i one y₂)))
      (matMul_matKron (Γ := Δ)
        (transpose (T₁.DAt i zero y₁) (T₁.dimAt (succ i) zero y₁) (T₁.dimAt i one y₁))
        (transpose (T₂.DAt i zero y₂) (T₂.dimAt (succ i) zero y₂) (T₂.dimAt i one y₂))
        (T₁.GAt (succ i) zero y₁) (T₂.GAt (succ i) zero y₂)
        (T₁.dimAt i one y₁) (T₁.dimAt (succ i) zero y₁) (T₁.dimAt (succ i) zero y₁)
        (T₂.dimAt i one y₂) (T₂.dimAt (succ i) zero y₂) (T₂.dimAt (succ i) zero y₂)))
  have hCore : Δ ⊢[PRAAx] _ := matEq_trans hKronL (matEq_trans hKron1
    (matEq_trans (matKron_congr_matEq f1 f2) (matEq_trans (matEq_symm hKronR0) (matEq_symm hKronR1))))
  have eLJ := congrMatMul (kron_LAt (Γ := Δ) T₁ T₂ i zero y₁ y₂) (kron_JAt T₁ T₂ i y₁ y₂)
    (kron_dimAt T₁ T₂ i one y₁ y₂) (kron_dimAt T₁ T₂ i zero y₁ y₂) (kron_d₀At T₁ T₂ y₁ y₂)
  have eL := congrMatMul (kron_GAt (Γ := Δ) T₁ T₂ i one y₁ y₂) eLJ
    (kron_dimAt T₁ T₂ i one y₁ y₂) (kron_dimAt T₁ T₂ i one y₁ y₂) (kron_d₀At T₁ T₂ y₁ y₂)
  have eDT := congrTranspose (kron_DAt (Γ := Δ) T₁ T₂ i zero y₁ y₂)
    (kron_dimAt T₁ T₂ (succ i) zero y₁ y₂) (kron_dimAt T₁ T₂ i one y₁ y₂)
  have eDG := congrMatMul eDT (kron_GAt (Γ := Δ) T₁ T₂ (succ i) zero y₁ y₂)
    (kron_dimAt T₁ T₂ i one y₁ y₂) (kron_dimAt T₁ T₂ (succ i) zero y₁ y₂)
    (kron_dimAt T₁ T₂ (succ i) zero y₁ y₂)
  have eR := congrMatMul eDG (kron_JAt (Γ := Δ) T₁ T₂ (succ i) y₁ y₂)
    (kron_dimAt T₁ T₂ i one y₁ y₂) (kron_dimAt T₁ T₂ (succ i) zero y₁ y₂) (kron_d₀At T₁ T₂ y₁ y₂)
  have hd1 := kron_dimAt (Γ := Δ) T₁ T₂ i one y₁ y₂
  have hd0 := kron_d₀At (Γ := Δ) T₁ T₂ y₁ y₂
  exact matEq_congr (.eqRefl _) (.eqRefl _) hd1.eqSymm hd0.eqSymm
    (matEq_trans
      (matEq_of_eq eL (M := T₁.dimAt i one y₁ * T₂.dimAt i one y₂) (N := T₁.d₀At y₁ * T₂.d₀At y₂))
      (matEq_trans hCore
        (matEq_of_eq eR.eqSymm (M := T₁.dimAt i one y₁ * T₂.dimAt i one y₂) (N := T₁.d₀At y₁ * T₂.d₀At y₂))))

private theorem kronTriangle_stemIdentity (T₁ T₂ : LiftTriangle) (m x₁ x₂ : PTm n)
    (h₁ : Γ ⊢[PRAAx] LiftTriangleValid T₁ m x₁)
    (h₂ : Γ ⊢[PRAAx] LiftTriangleValid T₂ m x₂) :
    Γ ⊢[PRAAx] StemIdentity (kronTriangle T₁ T₂) m (pairT x₁ x₂) := by
  let T := kronTriangle T₁ T₂
  let x := pairT x₁ x₂
  refine .allI (.impI ?_)
  let m₁ := Syn.shift m
  let y₁ := Syn.shift x₁
  let y₂ := Syn.shift x₂
  let y := pairT y₁ y₂
  let i : PTm (n + 1) := var 0
  let Δ := lt i m₁ :: Γ.map Fm.shift
  have sy : Syn.shift x = y := by simp only [x, y, y₁, y₂, Syn.shift, subst_pairT]
  rw [sy]
  have h1 : Δ ⊢[PRAAx] StemIdentity T₁ m₁ y₁ := by
    simpa only [Δ, m₁, y₁, Fm.shift, subst_StemIdentity, Syn.shift] using h₁.andE₂.andE₂.andE₁.shift.wk
  have h2 : Δ ⊢[PRAAx] StemIdentity T₂ m₁ y₂ := by
    simpa only [Δ, m₁, y₂, Fm.shift, subst_StemIdentity, Syn.shift] using h₂.andE₂.andE₂.andE₁.shift.wk
  have s1 := stemIdentity_at h1 Prf.hyp0
  have s2 := stemIdentity_at h2 Prf.hyp0
  have hKronL1 := matMul_matKron (Γ := Δ)
    (matMul (T₁.DAt i zero y₁) (T₁.LAt i zero y₁) (T₁.dimAt (succ i) zero y₁) (T₁.dimAt i one y₁) (T₁.dimAt i zero y₁))
    (matMul (T₂.DAt i zero y₂) (T₂.LAt i zero y₂) (T₂.dimAt (succ i) zero y₂) (T₂.dimAt i one y₂) (T₂.dimAt i zero y₂))
    (T₁.JAt i y₁) (T₂.JAt i y₂)
    (T₁.dimAt (succ i) zero y₁) (T₁.dimAt i zero y₁) (T₁.d₀At y₁)
    (T₂.dimAt (succ i) zero y₂) (T₂.dimAt i zero y₂) (T₂.d₀At y₂)
  have hKronL2 : Δ ⊢[PRAAx] _ := matMul_congr_left (Γ := Δ)
    (matKron (T₁.JAt i y₁) (T₂.JAt i y₂) (T₁.dimAt i zero y₁) (T₁.d₀At y₁)
      (T₂.dimAt i zero y₂) (T₂.d₀At y₂))
    (T₁.dimAt (succ i) zero y₁ * T₂.dimAt (succ i) zero y₂)
    (T₁.dimAt i zero y₁ * T₂.dimAt i zero y₂) (T₁.d₀At y₁ * T₂.d₀At y₂)
    (matMul_matKron (Γ := Δ) (T₁.DAt i zero y₁) (T₂.DAt i zero y₂) (T₁.LAt i zero y₁) (T₂.LAt i zero y₂)
      (T₁.dimAt (succ i) zero y₁) (T₁.dimAt i one y₁) (T₁.dimAt i zero y₁)
      (T₂.dimAt (succ i) zero y₂) (T₂.dimAt i one y₂) (T₂.dimAt i zero y₂))
  have hKronR := matMul_matKron (Γ := Δ) (T₁.JAt (succ i) y₁) (T₂.JAt (succ i) y₂)
    (T₁.SAt i y₁) (T₂.SAt i y₂)
    (T₁.dimAt (succ i) zero y₁) (T₁.d₀At y₁) (T₁.d₀At y₁)
    (T₂.dimAt (succ i) zero y₂) (T₂.d₀At y₂) (T₂.d₀At y₂)
  have hCore : Δ ⊢[PRAAx] _ := matEq_trans hKronL2
    (matEq_trans hKronL1 (matEq_trans (matKron_congr_matEq s1 s2) (matEq_symm hKronR)))
  have eDL := congrMatMul (kron_DAt (Γ := Δ) T₁ T₂ i zero y₁ y₂) (kron_LAt T₁ T₂ i zero y₁ y₂)
    (kron_dimAt T₁ T₂ (succ i) zero y₁ y₂) (kron_dimAt T₁ T₂ i one y₁ y₂) (kron_dimAt T₁ T₂ i zero y₁ y₂)
  have eL := congrMatMul eDL (kron_JAt (Γ := Δ) T₁ T₂ i y₁ y₂)
    (kron_dimAt T₁ T₂ (succ i) zero y₁ y₂) (kron_dimAt T₁ T₂ i zero y₁ y₂) (kron_d₀At T₁ T₂ y₁ y₂)
  have eR := congrMatMul (kron_JAt (Γ := Δ) T₁ T₂ (succ i) y₁ y₂) (kron_SAt T₁ T₂ i y₁ y₂)
    (kron_dimAt T₁ T₂ (succ i) zero y₁ y₂) (kron_d₀At T₁ T₂ y₁ y₂) (kron_d₀At T₁ T₂ y₁ y₂)
  have hds := kron_dimAt (Γ := Δ) T₁ T₂ (succ i) zero y₁ y₂
  have hd0 := kron_d₀At (Γ := Δ) T₁ T₂ y₁ y₂
  exact matEq_congr (.eqRefl _) (.eqRefl _) hds.eqSymm hd0.eqSymm
    (matEq_trans
      (matEq_of_eq eL (M := T₁.dimAt (succ i) zero y₁ * T₂.dimAt (succ i) zero y₂)
        (N := T₁.d₀At y₁ * T₂.d₀At y₂))
      (matEq_trans hCore
        (matEq_of_eq eR.eqSymm (M := T₁.dimAt (succ i) zero y₁ * T₂.dimAt (succ i) zero y₂)
          (N := T₁.d₀At y₁ * T₂.d₀At y₂))))

private theorem kronTriangle_squareCommutes (T₁ T₂ : LiftTriangle) (m x₁ x₂ : PTm n)
    (h₁ : Γ ⊢[PRAAx] LiftTriangleValid T₁ m x₁)
    (h₂ : Γ ⊢[PRAAx] LiftTriangleValid T₂ m x₂) :
    Γ ⊢[PRAAx] SquareCommutes (kronTriangle T₁ T₂) m (pairT x₁ x₂) := by
  let T := kronTriangle T₁ T₂
  let x := pairT x₁ x₂
  refine .allI (.impI ?_)
  have hi₀ : (lt (var 0) (Syn.shift m) :: Γ.map Fm.shift) ⊢[PRAAx] lt (var 0) (Syn.shift m) := Prf.hyp0
  refine .allI (.impI (.impI ?_))
  let i : PTm (n + 2) := var 1
  let k : PTm (n + 2) := var 0
  let m₂ := Syn.shift (Syn.shift m)
  let y₁ := Syn.shift (Syn.shift x₁)
  let y₂ := Syn.shift (Syn.shift x₂)
  let y := pairT y₁ y₂
  let Δ := lt (succ (i + k)) m₂ :: lt k m₂ ::
    (lt (var 0) (Syn.shift m)).shift :: (Γ.map Fm.shift).map Fm.shift
  have hi : Δ ⊢[PRAAx] lt i m₂ := by
    have h01 : (Fin.succ 0 : Fin (n + 2)) = 1 := Fin.ext (by simp [Nat.mod_eq_of_lt])
    have hw : Δ ⊢[PRAAx] Fm.shift (lt (var 0) (Syn.shift m)) := hi₀.shift.wk.wk
    simpa only [i, m₂, Fm.shift, subst_lt, Syn.shift, Syn.subst_var, h01] using hw
  have hk : Δ ⊢[PRAAx] lt k m₂ := Prf.hyp1
  have hik : Δ ⊢[PRAAx] lt (succ (i + k)) m₂ := Prf.hyp0
  have h1 : Δ ⊢[PRAAx] SquareCommutes T₁ m₂ y₁ := by
    simpa only [Δ, m₂, y₁, Fm.shift, List.map_map, Function.comp_apply,
      subst_SquareCommutes, Syn.shift] using h₁.andE₂.andE₂.andE₂.andE₁.shift.shift.wk.wk.wk
  have h2 : Δ ⊢[PRAAx] SquareCommutes T₂ m₂ y₂ := by
    simpa only [Δ, m₂, y₂, Fm.shift, List.map_map, Function.comp_apply,
      subst_SquareCommutes, Syn.shift] using h₂.andE₂.andE₂.andE₂.andE₁.shift.shift.wk.wk.wk
  have sy : Syn.shift (Syn.shift x) = y := by
    simp only [x, y, y₁, y₂, Syn.shift, subst_pairT]
  change Δ ⊢[PRAAx] matEq
    (scaleMat (T.lamAt i k (Syn.shift (Syn.shift x)))
      (matMul (T.LAt (succ i) k (Syn.shift (Syn.shift x))) (T.DAt i k (Syn.shift (Syn.shift x)))
        (T.dimAt (succ i) (succ k) (Syn.shift (Syn.shift x)))
        (T.dimAt (succ i) k (Syn.shift (Syn.shift x)))
        (T.dimAt i (succ k) (Syn.shift (Syn.shift x))))
      (T.dimAt (succ i) (succ k) (Syn.shift (Syn.shift x)))
      (T.dimAt i (succ k) (Syn.shift (Syn.shift x))))
    (scaleMat (T.alphaAt i k (Syn.shift (Syn.shift x)))
      (matMul (T.DAt i (succ k) (Syn.shift (Syn.shift x))) (T.LAt i (succ k) (Syn.shift (Syn.shift x)))
        (T.dimAt (succ i) (succ k) (Syn.shift (Syn.shift x)))
        (T.dimAt i (succ (succ k)) (Syn.shift (Syn.shift x)))
        (T.dimAt i (succ k) (Syn.shift (Syn.shift x))))
      (T.dimAt (succ i) (succ k) (Syn.shift (Syn.shift x)))
      (T.dimAt i (succ k) (Syn.shift (Syn.shift x))))
    (T.dimAt (succ i) (succ k) (Syn.shift (Syn.shift x)))
    (T.dimAt i (succ k) (Syn.shift (Syn.shift x)))
  rw [sy]
  have c1 := squareCommutes_at h1 hi hk hik
  have c2 := squareCommutes_at h2 hi hk hik
  have hKronL : Δ ⊢[PRAAx] _ := matEq_trans
    (scaleMat_mul_matKron (T₁.lamAt i k y₁) (T₂.lamAt i k y₂)
      (matMul (T₁.LAt (succ i) k y₁) (T₁.DAt i k y₁)
        (T₁.dimAt (succ i) (succ k) y₁) (T₁.dimAt (succ i) k y₁) (T₁.dimAt i (succ k) y₁))
      (matMul (T₂.LAt (succ i) k y₂) (T₂.DAt i k y₂)
        (T₂.dimAt (succ i) (succ k) y₂) (T₂.dimAt (succ i) k y₂) (T₂.dimAt i (succ k) y₂))
      (T₁.dimAt (succ i) (succ k) y₁) (T₁.dimAt i (succ k) y₁)
      (T₂.dimAt (succ i) (succ k) y₂) (T₂.dimAt i (succ k) y₂))
    (matKron_congr_matEq c1 c2)
  have hKronM : Δ ⊢[PRAAx] _ := matEq_trans
    (scaleMat_congr_matEq (rationalEq_refl (multiply (T₁.lamAt i k y₁) (T₂.lamAt i k y₂)))
      (matMul_matKron (Γ := Δ) (T₁.LAt (succ i) k y₁) (T₂.LAt (succ i) k y₂)
        (T₁.DAt i k y₁) (T₂.DAt i k y₂)
        (T₁.dimAt (succ i) (succ k) y₁) (T₁.dimAt (succ i) k y₁) (T₁.dimAt i (succ k) y₁)
        (T₂.dimAt (succ i) (succ k) y₂) (T₂.dimAt (succ i) k y₂) (T₂.dimAt i (succ k) y₂)))
    (matEq_trans hKronL (matEq_symm (scaleMat_mul_matKron (T₁.alphaAt i k y₁) (T₂.alphaAt i k y₂)
      (matMul (T₁.DAt i (succ k) y₁) (T₁.LAt i (succ k) y₁)
        (T₁.dimAt (succ i) (succ k) y₁) (T₁.dimAt i (succ (succ k)) y₁) (T₁.dimAt i (succ k) y₁))
      (matMul (T₂.DAt i (succ k) y₂) (T₂.LAt i (succ k) y₂)
        (T₂.dimAt (succ i) (succ k) y₂) (T₂.dimAt i (succ (succ k)) y₂) (T₂.dimAt i (succ k) y₂))
      (T₁.dimAt (succ i) (succ k) y₁) (T₁.dimAt i (succ k) y₁)
      (T₂.dimAt (succ i) (succ k) y₂) (T₂.dimAt i (succ k) y₂))))
  have hKronR : Δ ⊢[PRAAx] _ := matEq_trans hKronM
    (scaleMat_congr_matEq (rationalEq_refl (multiply (T₁.alphaAt i k y₁) (T₂.alphaAt i k y₂)))
      (matEq_symm (matMul_matKron (Γ := Δ) (T₁.DAt i (succ k) y₁) (T₂.DAt i (succ k) y₂)
        (T₁.LAt i (succ k) y₁) (T₂.LAt i (succ k) y₂)
        (T₁.dimAt (succ i) (succ k) y₁) (T₁.dimAt i (succ (succ k)) y₁) (T₁.dimAt i (succ k) y₁)
        (T₂.dimAt (succ i) (succ k) y₂) (T₂.dimAt i (succ (succ k)) y₂) (T₂.dimAt i (succ k) y₂))))
  have eLD := congrMatMul (kron_LAt (Γ := Δ) T₁ T₂ (succ i) k y₁ y₂) (kron_DAt T₁ T₂ i k y₁ y₂)
    (kron_dimAt T₁ T₂ (succ i) (succ k) y₁ y₂) (kron_dimAt T₁ T₂ (succ i) k y₁ y₂)
    (kron_dimAt T₁ T₂ i (succ k) y₁ y₂)
  have eL := congrScaleMat (kron_lamAt (Γ := Δ) T₁ T₂ i k y₁ y₂) eLD
    (kron_dimAt T₁ T₂ (succ i) (succ k) y₁ y₂) (kron_dimAt T₁ T₂ i (succ k) y₁ y₂)
  have eDL := congrMatMul (kron_DAt (Γ := Δ) T₁ T₂ i (succ k) y₁ y₂) (kron_LAt T₁ T₂ i (succ k) y₁ y₂)
    (kron_dimAt T₁ T₂ (succ i) (succ k) y₁ y₂) (kron_dimAt T₁ T₂ i (succ (succ k)) y₁ y₂)
    (kron_dimAt T₁ T₂ i (succ k) y₁ y₂)
  have eR := congrScaleMat (kron_alphaAt (Γ := Δ) T₁ T₂ i k y₁ y₂) eDL
    (kron_dimAt T₁ T₂ (succ i) (succ k) y₁ y₂) (kron_dimAt T₁ T₂ i (succ k) y₁ y₂)
  have hdL := kron_dimAt (Γ := Δ) T₁ T₂ (succ i) (succ k) y₁ y₂
  have hdR := kron_dimAt (Γ := Δ) T₁ T₂ i (succ k) y₁ y₂
  exact matEq_congr (.eqRefl _) (.eqRefl _) hdL.eqSymm hdR.eqSymm
    (matEq_trans
      (matEq_of_eq eL (M := T₁.dimAt (succ i) (succ k) y₁ * T₂.dimAt (succ i) (succ k) y₂)
        (N := T₁.dimAt i (succ k) y₁ * T₂.dimAt i (succ k) y₂))
      (matEq_trans hKronR
        (matEq_of_eq eR.eqSymm (M := T₁.dimAt (succ i) (succ k) y₁ * T₂.dimAt (succ i) (succ k) y₂)
          (N := T₁.dimAt i (succ k) y₁ * T₂.dimAt i (succ k) y₂))))

private theorem kronTriangle_adjointIntertwines (T₁ T₂ : LiftTriangle) (m x₁ x₂ : PTm n)
    (h₁ : Γ ⊢[PRAAx] LiftTriangleValid T₁ m x₁)
    (h₂ : Γ ⊢[PRAAx] LiftTriangleValid T₂ m x₂) :
    Γ ⊢[PRAAx] AdjointIntertwines (kronTriangle T₁ T₂) m (pairT x₁ x₂) := by
  let T := kronTriangle T₁ T₂
  let x := pairT x₁ x₂
  refine .allI (.impI ?_)
  have hi₀ : (lt (var 0) (Syn.shift m) :: Γ.map Fm.shift) ⊢[PRAAx] lt (var 0) (Syn.shift m) := Prf.hyp0
  refine .allI (.impI (.impI ?_))
  let i : PTm (n + 2) := var 1
  let k : PTm (n + 2) := var 0
  let m₂ := Syn.shift (Syn.shift m)
  let y₁ := Syn.shift (Syn.shift x₁)
  let y₂ := Syn.shift (Syn.shift x₂)
  let y := pairT y₁ y₂
  let Δ := lt (succ (i + k)) m₂ :: lt k m₂ ::
    (lt (var 0) (Syn.shift m)).shift :: (Γ.map Fm.shift).map Fm.shift
  have hi : Δ ⊢[PRAAx] lt i m₂ := by
    have h01 : (Fin.succ 0 : Fin (n + 2)) = 1 := Fin.ext (by simp [Nat.mod_eq_of_lt])
    have hw : Δ ⊢[PRAAx] Fm.shift (lt (var 0) (Syn.shift m)) := hi₀.shift.wk.wk
    simpa only [i, m₂, Fm.shift, subst_lt, Syn.shift, Syn.subst_var, h01] using hw
  have hk : Δ ⊢[PRAAx] lt k m₂ := Prf.hyp1
  have hik : Δ ⊢[PRAAx] lt (succ (i + k)) m₂ := Prf.hyp0
  have h1 : Δ ⊢[PRAAx] AdjointIntertwines T₁ m₂ y₁ := by
    simpa only [Δ, m₂, y₁, Fm.shift, List.map_map, Function.comp_apply,
      subst_AdjointIntertwines, Syn.shift] using h₁.andE₂.andE₂.andE₂.andE₂.andE₁.shift.shift.wk.wk.wk
  have h2 : Δ ⊢[PRAAx] AdjointIntertwines T₂ m₂ y₂ := by
    simpa only [Δ, m₂, y₂, Fm.shift, List.map_map, Function.comp_apply,
      subst_AdjointIntertwines, Syn.shift] using h₂.andE₂.andE₂.andE₂.andE₂.andE₁.shift.shift.wk.wk.wk
  have sy : Syn.shift (Syn.shift x) = y := by
    simp only [x, y, y₁, y₂, Syn.shift, subst_pairT]
  change Δ ⊢[PRAAx] matEq
    (matMul (T.GAt i (succ (succ k)) (Syn.shift (Syn.shift x)))
      (T.LAt i (succ k) (Syn.shift (Syn.shift x)))
      (T.dimAt i (succ (succ k)) (Syn.shift (Syn.shift x)))
      (T.dimAt i (succ (succ k)) (Syn.shift (Syn.shift x)))
      (T.dimAt i (succ k) (Syn.shift (Syn.shift x))))
    (matMul (transpose (T.LadjAt i (succ k) (Syn.shift (Syn.shift x)))
        (T.dimAt i (succ k) (Syn.shift (Syn.shift x)))
        (T.dimAt i (succ (succ k)) (Syn.shift (Syn.shift x))))
      (T.GAt i (succ k) (Syn.shift (Syn.shift x)))
      (T.dimAt i (succ (succ k)) (Syn.shift (Syn.shift x)))
      (T.dimAt i (succ k) (Syn.shift (Syn.shift x)))
      (T.dimAt i (succ k) (Syn.shift (Syn.shift x))))
    (T.dimAt i (succ (succ k)) (Syn.shift (Syn.shift x)))
    (T.dimAt i (succ k) (Syn.shift (Syn.shift x)))
  rw [sy]
  have a1 := adjointIntertwines_at h1 hi hk hik
  have a2 := adjointIntertwines_at h2 hi hk hik
  have hKronL := matMul_matKron (Γ := Δ)
    (T₁.GAt i (succ (succ k)) y₁) (T₂.GAt i (succ (succ k)) y₂)
    (T₁.LAt i (succ k) y₁) (T₂.LAt i (succ k) y₂)
    (T₁.dimAt i (succ (succ k)) y₁) (T₁.dimAt i (succ (succ k)) y₁) (T₁.dimAt i (succ k) y₁)
    (T₂.dimAt i (succ (succ k)) y₂) (T₂.dimAt i (succ (succ k)) y₂) (T₂.dimAt i (succ k) y₂)
  have hKronR : Δ ⊢[PRAAx] _ := matEq_trans
    (matMul_congr_left (Γ := Δ)
      (matKron (T₁.GAt i (succ k) y₁) (T₂.GAt i (succ k) y₂)
        (T₁.dimAt i (succ k) y₁) (T₁.dimAt i (succ k) y₁)
        (T₂.dimAt i (succ k) y₂) (T₂.dimAt i (succ k) y₂))
      (T₁.dimAt i (succ (succ k)) y₁ * T₂.dimAt i (succ (succ k)) y₂)
      (T₁.dimAt i (succ k) y₁ * T₂.dimAt i (succ k) y₂)
      (T₁.dimAt i (succ k) y₁ * T₂.dimAt i (succ k) y₂)
      (transpose_matKron (T₁.LadjAt i (succ k) y₁) (T₂.LadjAt i (succ k) y₂)
        (T₁.dimAt i (succ k) y₁) (T₁.dimAt i (succ (succ k)) y₁)
        (T₂.dimAt i (succ k) y₂) (T₂.dimAt i (succ (succ k)) y₂)))
    (matMul_matKron (Γ := Δ)
      (transpose (T₁.LadjAt i (succ k) y₁) (T₁.dimAt i (succ k) y₁) (T₁.dimAt i (succ (succ k)) y₁))
      (transpose (T₂.LadjAt i (succ k) y₂) (T₂.dimAt i (succ k) y₂) (T₂.dimAt i (succ (succ k)) y₂))
      (T₁.GAt i (succ k) y₁) (T₂.GAt i (succ k) y₂)
      (T₁.dimAt i (succ (succ k)) y₁) (T₁.dimAt i (succ k) y₁) (T₁.dimAt i (succ k) y₁)
      (T₂.dimAt i (succ (succ k)) y₂) (T₂.dimAt i (succ k) y₂) (T₂.dimAt i (succ k) y₂))
  have hCore : Δ ⊢[PRAAx] _ := matEq_trans hKronL (matEq_trans (matKron_congr_matEq a1 a2) (matEq_symm hKronR))
  have eL := congrMatMul (kron_GAt (Γ := Δ) T₁ T₂ i (succ (succ k)) y₁ y₂)
    (kron_LAt T₁ T₂ i (succ k) y₁ y₂)
    (kron_dimAt T₁ T₂ i (succ (succ k)) y₁ y₂) (kron_dimAt T₁ T₂ i (succ (succ k)) y₁ y₂)
    (kron_dimAt T₁ T₂ i (succ k) y₁ y₂)
  have eLT := congrTranspose (kron_LadjAt (Γ := Δ) T₁ T₂ i (succ k) y₁ y₂)
    (kron_dimAt T₁ T₂ i (succ k) y₁ y₂) (kron_dimAt T₁ T₂ i (succ (succ k)) y₁ y₂)
  have eR := congrMatMul eLT (kron_GAt (Γ := Δ) T₁ T₂ i (succ k) y₁ y₂)
    (kron_dimAt T₁ T₂ i (succ (succ k)) y₁ y₂) (kron_dimAt T₁ T₂ i (succ k) y₁ y₂)
    (kron_dimAt T₁ T₂ i (succ k) y₁ y₂)
  have hdL := kron_dimAt (Γ := Δ) T₁ T₂ i (succ (succ k)) y₁ y₂
  have hdR := kron_dimAt (Γ := Δ) T₁ T₂ i (succ k) y₁ y₂
  exact matEq_congr (.eqRefl _) (.eqRefl _) hdL.eqSymm hdR.eqSymm
    (matEq_trans
      (matEq_of_eq eL (M := T₁.dimAt i (succ (succ k)) y₁ * T₂.dimAt i (succ (succ k)) y₂)
        (N := T₁.dimAt i (succ k) y₁ * T₂.dimAt i (succ k) y₂))
      (matEq_trans hCore
        (matEq_of_eq eR.eqSymm (M := T₁.dimAt i (succ (succ k)) y₁ * T₂.dimAt i (succ (succ k)) y₂)
          (N := T₁.dimAt i (succ k) y₁ * T₂.dimAt i (succ k) y₂))))

private theorem kronTriangle_squareAdjoint (T₁ T₂ : LiftTriangle) (m x₁ x₂ : PTm n)
    (h₁ : Γ ⊢[PRAAx] LiftTriangleValid T₁ m x₁)
    (h₂ : Γ ⊢[PRAAx] LiftTriangleValid T₂ m x₂) :
    Γ ⊢[PRAAx] SquareAdjoint (kronTriangle T₁ T₂) m (pairT x₁ x₂) := by
  let T := kronTriangle T₁ T₂
  let x := pairT x₁ x₂
  refine .allI (.impI ?_)
  have hi₀ : (lt (var 0) (Syn.shift m) :: Γ.map Fm.shift) ⊢[PRAAx] lt (var 0) (Syn.shift m) := Prf.hyp0
  refine .allI (.impI (.impI ?_))
  let i : PTm (n + 2) := var 1
  let k : PTm (n + 2) := var 0
  let m₂ := Syn.shift (Syn.shift m)
  let y₁ := Syn.shift (Syn.shift x₁)
  let y₂ := Syn.shift (Syn.shift x₂)
  let y := pairT y₁ y₂
  let Δ := lt (succ (i + k)) m₂ :: lt k m₂ ::
    (lt (var 0) (Syn.shift m)).shift :: (Γ.map Fm.shift).map Fm.shift
  have hi : Δ ⊢[PRAAx] lt i m₂ := by
    have h01 : (Fin.succ 0 : Fin (n + 2)) = 1 := Fin.ext (by simp [Nat.mod_eq_of_lt])
    have hw : Δ ⊢[PRAAx] Fm.shift (lt (var 0) (Syn.shift m)) := hi₀.shift.wk.wk
    simpa only [i, m₂, Fm.shift, subst_lt, Syn.shift, Syn.subst_var, h01] using hw
  have hk : Δ ⊢[PRAAx] lt k m₂ := Prf.hyp1
  have hik : Δ ⊢[PRAAx] lt (succ (i + k)) m₂ := Prf.hyp0
  have h1 : Δ ⊢[PRAAx] SquareAdjoint T₁ m₂ y₁ := by
    simpa only [Δ, m₂, y₁, Fm.shift, List.map_map, Function.comp_apply,
      subst_SquareAdjoint, Syn.shift] using h₁.andE₂.andE₂.andE₂.andE₂.andE₂.shift.shift.wk.wk.wk
  have h2 : Δ ⊢[PRAAx] SquareAdjoint T₂ m₂ y₂ := by
    simpa only [Δ, m₂, y₂, Fm.shift, List.map_map, Function.comp_apply,
      subst_SquareAdjoint, Syn.shift] using h₂.andE₂.andE₂.andE₂.andE₂.andE₂.shift.shift.wk.wk.wk
  have sy : Syn.shift (Syn.shift x) = y := by
    simp only [x, y, y₁, y₂, Syn.shift, subst_pairT]
  change Δ ⊢[PRAAx] matEq
    (scaleMat (T.muAt i k (Syn.shift (Syn.shift x)))
      (matMul (matMul (transpose (T.LadjAt i (succ k) (Syn.shift (Syn.shift x)))
          (T.dimAt i (succ k) (Syn.shift (Syn.shift x)))
          (T.dimAt i (succ (succ k)) (Syn.shift (Syn.shift x))))
        (transpose (T.DAt i k (Syn.shift (Syn.shift x)))
          (T.dimAt (succ i) k (Syn.shift (Syn.shift x)))
          (T.dimAt i (succ k) (Syn.shift (Syn.shift x))))
        (T.dimAt i (succ (succ k)) (Syn.shift (Syn.shift x)))
        (T.dimAt i (succ k) (Syn.shift (Syn.shift x)))
        (T.dimAt (succ i) k (Syn.shift (Syn.shift x))))
        (T.GAt (succ i) k (Syn.shift (Syn.shift x)))
        (T.dimAt i (succ (succ k)) (Syn.shift (Syn.shift x)))
        (T.dimAt (succ i) k (Syn.shift (Syn.shift x)))
        (T.dimAt (succ i) k (Syn.shift (Syn.shift x))))
      (T.dimAt i (succ (succ k)) (Syn.shift (Syn.shift x)))
      (T.dimAt (succ i) k (Syn.shift (Syn.shift x))))
    (scaleMat (T.kappaAt i k (Syn.shift (Syn.shift x)))
      (matMul (transpose (T.DAt i (succ k) (Syn.shift (Syn.shift x)))
          (T.dimAt (succ i) (succ k) (Syn.shift (Syn.shift x)))
          (T.dimAt i (succ (succ k)) (Syn.shift (Syn.shift x))))
        (matMul (T.GAt (succ i) (succ k) (Syn.shift (Syn.shift x)))
          (T.LAt (succ i) k (Syn.shift (Syn.shift x)))
          (T.dimAt (succ i) (succ k) (Syn.shift (Syn.shift x)))
          (T.dimAt (succ i) (succ k) (Syn.shift (Syn.shift x)))
          (T.dimAt (succ i) k (Syn.shift (Syn.shift x))))
        (T.dimAt i (succ (succ k)) (Syn.shift (Syn.shift x)))
        (T.dimAt (succ i) (succ k) (Syn.shift (Syn.shift x)))
        (T.dimAt (succ i) k (Syn.shift (Syn.shift x))))
      (T.dimAt i (succ (succ k)) (Syn.shift (Syn.shift x)))
      (T.dimAt (succ i) k (Syn.shift (Syn.shift x))))
    (T.dimAt i (succ (succ k)) (Syn.shift (Syn.shift x)))
    (T.dimAt (succ i) k (Syn.shift (Syn.shift x)))
  rw [sy]
  have sa1 := squareAdjoint_at h1 hi hk hik
  have sa2 := squareAdjoint_at h2 hi hk hik
  let d1_2 := T₁.dimAt i (succ (succ k)) y₁
  let d1_1 := T₁.dimAt i (succ k) y₁
  let d1_s := T₁.dimAt (succ i) k y₁
  let d1_ss := T₁.dimAt (succ i) (succ k) y₁
  let d2_2 := T₂.dimAt i (succ (succ k)) y₂
  let d2_1 := T₂.dimAt i (succ k) y₂
  let d2_s := T₂.dimAt (succ i) k y₂
  let d2_ss := T₂.dimAt (succ i) (succ k) y₂
  let LT1 := transpose (T₁.LadjAt i (succ k) y₁) d1_1 d1_2
  let LT2 := transpose (T₂.LadjAt i (succ k) y₂) d2_1 d2_2
  let DT1 := transpose (T₁.DAt i k y₁) d1_s d1_1
  let DT2 := transpose (T₂.DAt i k y₂) d2_s d2_1
  let DT1' := transpose (T₁.DAt i (succ k) y₁) d1_ss d1_2
  let DT2' := transpose (T₂.DAt i (succ k) y₂) d2_ss d2_2
  let GL1 := matMul (T₁.GAt (succ i) (succ k) y₁) (T₁.LAt (succ i) k y₁) d1_ss d1_ss d1_s
  let GL2 := matMul (T₂.GAt (succ i) (succ k) y₂) (T₂.LAt (succ i) k y₂) d2_ss d2_ss d2_s
  let LD1 := matMul LT1 DT1 d1_2 d1_1 d1_s
  let LD2 := matMul LT2 DT2 d2_2 d2_1 d2_s
  let LHS1 := matMul LD1 (T₁.GAt (succ i) k y₁) d1_2 d1_s d1_s
  let LHS2 := matMul LD2 (T₂.GAt (succ i) k y₂) d2_2 d2_s d2_s
  let RHS1 := matMul DT1' GL1 d1_2 d1_ss d1_s
  let RHS2 := matMul DT2' GL2 d2_2 d2_ss d2_s
  have hKronL1 : Δ ⊢[PRAAx] _ := matEq_trans
    (matMul_congr_left (Γ := Δ)
      (transpose (matKron (T₁.DAt i k y₁) (T₂.DAt i k y₂) d1_s d1_1 d2_s d2_1)
        (d1_s * d2_s) (d1_1 * d2_1))
      (d1_2 * d2_2) (d1_1 * d2_1) (d1_s * d2_s)
      (transpose_matKron (T₁.LadjAt i (succ k) y₁) (T₂.LadjAt i (succ k) y₂)
        d1_1 d1_2 d2_1 d2_2))
    (matEq_trans
      (matMul_congr_right (Γ := Δ)
        (matKron LT1 LT2 d1_2 d1_1 d2_2 d2_1)
        (d1_2 * d2_2) (d1_1 * d2_1) (d1_s * d2_s)
        (transpose_matKron (T₁.DAt i k y₁) (T₂.DAt i k y₂) d1_s d1_1 d2_s d2_1))
      (matMul_matKron (Γ := Δ) LT1 LT2 DT1 DT2 d1_2 d1_1 d1_s d2_2 d2_1 d2_s))
  have hKronL2 : Δ ⊢[PRAAx] _ := matEq_trans
    (matMul_congr_left (Γ := Δ)
      (matKron (T₁.GAt (succ i) k y₁) (T₂.GAt (succ i) k y₂) d1_s d1_s d2_s d2_s)
      (d1_2 * d2_2) (d1_s * d2_s) (d1_s * d2_s) hKronL1)
    (matMul_matKron (Γ := Δ) LD1 LD2 (T₁.GAt (succ i) k y₁) (T₂.GAt (succ i) k y₂)
      d1_2 d1_s d1_s d2_2 d2_s d2_s)
  have hKronR1 : Δ ⊢[PRAAx] _ := matEq_trans
    (matMul_congr_left (Γ := Δ)
      (matMul
        (matKron (T₁.GAt (succ i) (succ k) y₁) (T₂.GAt (succ i) (succ k) y₂)
          d1_ss d1_ss d2_ss d2_ss)
        (matKron (T₁.LAt (succ i) k y₁) (T₂.LAt (succ i) k y₂) d1_ss d1_s d2_ss d2_s)
        (d1_ss * d2_ss) (d1_ss * d2_ss) (d1_s * d2_s))
      (d1_2 * d2_2) (d1_ss * d2_ss) (d1_s * d2_s)
      (transpose_matKron (T₁.DAt i (succ k) y₁) (T₂.DAt i (succ k) y₂)
        d1_ss d1_2 d2_ss d2_2))
    (matEq_trans
      (matMul_congr_right (Γ := Δ)
        (matKron DT1' DT2' d1_2 d1_ss d2_2 d2_ss)
        (d1_2 * d2_2) (d1_ss * d2_ss) (d1_s * d2_s)
        (matMul_matKron (T₁.GAt (succ i) (succ k) y₁) (T₂.GAt (succ i) (succ k) y₂)
          (T₁.LAt (succ i) k y₁) (T₂.LAt (succ i) k y₂)
          d1_ss d1_ss d1_s d2_ss d2_ss d2_s))
      (matMul_matKron (Γ := Δ) DT1' DT2' GL1 GL2 d1_2 d1_ss d1_s d2_2 d2_ss d2_s))
  have hCore : Δ ⊢[PRAAx] _ := matEq_trans
    (scaleMat_congr_matEq (rationalEq_refl (multiply (T₁.muAt i k y₁) (T₂.muAt i k y₂))) hKronL2)
    (matEq_trans
      (scaleMat_mul_matKron (T₁.muAt i k y₁) (T₂.muAt i k y₂) LHS1 LHS2 d1_2 d1_s d2_2 d2_s)
      (matEq_trans (matKron_congr_matEq sa1 sa2)
        (matEq_trans
          (matEq_symm (scaleMat_mul_matKron (T₁.kappaAt i k y₁) (T₂.kappaAt i k y₂)
            RHS1 RHS2 d1_2 d1_s d2_2 d2_s))
          (scaleMat_congr_matEq (rationalEq_refl (multiply (T₁.kappaAt i k y₁) (T₂.kappaAt i k y₂)))
            (matEq_symm hKronR1)))))
  have eLT := congrTranspose (kron_LadjAt (Γ := Δ) T₁ T₂ i (succ k) y₁ y₂)
    (kron_dimAt T₁ T₂ i (succ k) y₁ y₂) (kron_dimAt T₁ T₂ i (succ (succ k)) y₁ y₂)
  have eDT := congrTranspose (kron_DAt (Γ := Δ) T₁ T₂ i k y₁ y₂)
    (kron_dimAt T₁ T₂ (succ i) k y₁ y₂) (kron_dimAt T₁ T₂ i (succ k) y₁ y₂)
  have eLD := congrMatMul eLT eDT
    (kron_dimAt T₁ T₂ i (succ (succ k)) y₁ y₂) (kron_dimAt T₁ T₂ i (succ k) y₁ y₂)
    (kron_dimAt T₁ T₂ (succ i) k y₁ y₂)
  have eLDG := congrMatMul eLD (kron_GAt (Γ := Δ) T₁ T₂ (succ i) k y₁ y₂)
    (kron_dimAt T₁ T₂ i (succ (succ k)) y₁ y₂) (kron_dimAt T₁ T₂ (succ i) k y₁ y₂)
    (kron_dimAt T₁ T₂ (succ i) k y₁ y₂)
  have eL := congrScaleMat (kron_muAt (Γ := Δ) T₁ T₂ i k y₁ y₂) eLDG
    (kron_dimAt T₁ T₂ i (succ (succ k)) y₁ y₂) (kron_dimAt T₁ T₂ (succ i) k y₁ y₂)
  have eDT' := congrTranspose (kron_DAt (Γ := Δ) T₁ T₂ i (succ k) y₁ y₂)
    (kron_dimAt T₁ T₂ (succ i) (succ k) y₁ y₂) (kron_dimAt T₁ T₂ i (succ (succ k)) y₁ y₂)
  have eGL := congrMatMul (kron_GAt (Γ := Δ) T₁ T₂ (succ i) (succ k) y₁ y₂)
    (kron_LAt T₁ T₂ (succ i) k y₁ y₂)
    (kron_dimAt T₁ T₂ (succ i) (succ k) y₁ y₂) (kron_dimAt T₁ T₂ (succ i) (succ k) y₁ y₂)
    (kron_dimAt T₁ T₂ (succ i) k y₁ y₂)
  have eDGL := congrMatMul eDT' eGL
    (kron_dimAt T₁ T₂ i (succ (succ k)) y₁ y₂) (kron_dimAt T₁ T₂ (succ i) (succ k) y₁ y₂)
    (kron_dimAt T₁ T₂ (succ i) k y₁ y₂)
  have eR := congrScaleMat (kron_kappaAt (Γ := Δ) T₁ T₂ i k y₁ y₂) eDGL
    (kron_dimAt T₁ T₂ i (succ (succ k)) y₁ y₂) (kron_dimAt T₁ T₂ (succ i) k y₁ y₂)
  have hdL := kron_dimAt (Γ := Δ) T₁ T₂ i (succ (succ k)) y₁ y₂
  have hdR := kron_dimAt (Γ := Δ) T₁ T₂ (succ i) k y₁ y₂
  exact matEq_congr (.eqRefl _) (.eqRefl _) hdL.eqSymm hdR.eqSymm
    (matEq_trans
      (matEq_of_eq eL (M := d1_2 * d2_2) (N := d1_s * d2_s))
      (matEq_trans hCore
        (matEq_of_eq eR.eqSymm (M := d1_2 * d2_2) (N := d1_s * d2_s))))

/-- Validity of two lift triangles `T₁, T₂` implies validity of their Kronecker product `kronTriangle T₁ T₂`. -/
theorem kronTriangle_valid (T₁ T₂ : LiftTriangle) (m x₁ x₂ : PTm n)
    (h₁ : Γ ⊢[PRAAx] LiftTriangleValid T₁ m x₁)
    (h₂ : Γ ⊢[PRAAx] LiftTriangleValid T₂ m x₂) :
    Γ ⊢[PRAAx] LiftTriangleValid (kronTriangle T₁ T₂) m (pairT x₁ x₂) :=
  .andI (kronTriangle_baseIsometry T₁ T₂ m x₁ x₂ h₁ h₂)
    (.andI (kronTriangle_firstAdjoint T₁ T₂ m x₁ x₂ h₁ h₂)
      (.andI (kronTriangle_stemIdentity T₁ T₂ m x₁ x₂ h₁ h₂)
        (.andI (kronTriangle_squareCommutes T₁ T₂ m x₁ x₂ h₁ h₂)
          (.andI (kronTriangle_adjointIntertwines T₁ T₂ m x₁ x₂ h₁ h₂)
            (kronTriangle_squareAdjoint T₁ T₂ m x₁ x₂ h₁ h₂)))))

/-- Chain matrices of a Kronecker triangle factor as the Kronecker product of chain matrices. -/
theorem chainMat_kronTriangle (T₁ T₂ : LiftTriangle) (i k x₁ x₂ : PTm n) :
    Γ ⊢[PRAAx] matEq
      (chainMat (kronTriangle T₁ T₂) i k (pairT x₁ x₂))
      (matKron (chainMat T₁ i k x₁) (chainMat T₂ i k x₂)
        (T₁.dimAt i k x₁) (T₁.dimAt i zero x₁) (T₂.dimAt i k x₂) (T₂.dimAt i zero x₂))
      (T₁.dimAt i k x₁ * T₂.dimAt i k x₂) (T₁.dimAt i zero x₁ * T₂.dimAt i zero x₂) := by
  let T := kronTriangle T₁ T₂
  let i₁ := Syn.shift i
  let y₁ := Syn.shift x₁
  let y₂ := Syn.shift x₂
  let LHS : PTm (n + 1) := chainMat T i₁ (var 0) (pairT y₁ y₂)
  let RHS : PTm (n + 1) := matKron (chainMat T₁ i₁ (var 0) y₁) (chainMat T₂ i₁ (var 0) y₂)
    (T₁.dimAt i₁ (var 0) y₁) (T₁.dimAt i₁ zero y₁) (T₂.dimAt i₁ (var 0) y₂) (T₂.dimAt i₁ zero y₂)
  let M : PTm (n + 1) := T₁.dimAt i₁ (var 0) y₁ * T₂.dimAt i₁ (var 0) y₂
  let N : PTm (n + 1) := T₁.dimAt i₁ zero y₁ * T₂.dimAt i₁ zero y₂
  refine binduct_matEq k LHS RHS M N ?_ ?_ ?_
  · simp only [T, LHS, RHS, M, N, i₁, y₁, y₂, subst_matEq, subst_chainMat, subst_matKron,
      subst_pairT, LiftTriangle.subst_dimAt, PTm.subst_zero, PTm.subst_mul,
      Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift]
  · simp only [LHS, RHS, M, N, i₁, y₁, y₂, subst_matEq, subst_chainMat, subst_matKron,
      subst_pairT, LiftTriangle.subst_dimAt, PTm.subst_zero, PTm.subst_mul,
      Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift]
    have hd := kron_dimAt (Γ := Γ) T₁ T₂ i zero x₁ x₂
    have eId := Prf.eqCongr (Γ := Γ) (Ax := PRAAx) (identityMat (var 0) : PTm 1)
      (σ := ![T.dimAt i zero (pairT x₁ x₂)]) (σ' := ![T₁.dimAt i zero x₁ * T₂.dimAt i zero x₂])
      (fun j => by fin_cases j; exact hd)
    simp only [subst_identityMat, Syn.subst_var, Matrix.cons_val_zero] at eId
    have p1 := matEq_of_eq ((chainMat_zero (Γ := Γ) T i (pairT x₁ x₂)).eqTrans eId)
      (M := T₁.dimAt i zero x₁ * T₂.dimAt i zero x₂)
      (N := T₁.dimAt i zero x₁ * T₂.dimAt i zero x₂)
    have p2 := matEq_symm (matKron_id (Γ := Γ) (T₁.dimAt i zero x₁) (T₂.dimAt i zero x₂))
    have p3 := matKron_congr_matEq
      (matEq_symm (matEq_of_eq (chainMat_zero (Γ := Γ) T₁ i x₁)
        (M := T₁.dimAt i zero x₁) (N := T₁.dimAt i zero x₁)))
      (matEq_symm (matEq_of_eq (chainMat_zero (Γ := Γ) T₂ i x₂)
        (M := T₂.dimAt i zero x₂) (N := T₂.dimAt i zero x₂)))
    exact matEq_trans p1 (matEq_trans p2 p3)
  · simp only [LHS, RHS, M, N, i₁, y₁, y₂, subst_matEq, subst_chainMat, subst_matKron,
      subst_pairT, LiftTriangle.subst_dimAt, PTm.subst_succ, PTm.subst_zero, PTm.subst_mul,
      Syn.subst_var, Syn.repl_zero, subst_repl_shift]
    let j : PTm (n + 1) := var 0
    let y := pairT y₁ y₂
    let Δ := matEq (chainMat T i₁ j y)
      (matKron (chainMat T₁ i₁ j y₁) (chainMat T₂ i₁ j y₂)
        (T₁.dimAt i₁ j y₁) (T₁.dimAt i₁ zero y₁) (T₂.dimAt i₁ j y₂) (T₂.dimAt i₁ zero y₂))
      (T₁.dimAt i₁ j y₁ * T₂.dimAt i₁ j y₂) (T₁.dimAt i₁ zero y₁ * T₂.dimAt i₁ zero y₂) :: Γ.map Fm.shift
    have hih : Δ ⊢[PRAAx] matEq (chainMat T i₁ j y)
        (matKron (chainMat T₁ i₁ j y₁) (chainMat T₂ i₁ j y₂)
          (T₁.dimAt i₁ j y₁) (T₁.dimAt i₁ zero y₁) (T₂.dimAt i₁ j y₂) (T₂.dimAt i₁ zero y₂))
        (T₁.dimAt i₁ j y₁ * T₂.dimAt i₁ j y₂) (T₁.dimAt i₁ zero y₁ * T₂.dimAt i₁ zero y₂) :=
      Prf.hyp0
    have eL := congrMatMul (kron_LAt (Γ := Δ) T₁ T₂ i₁ j y₁ y₂) (.eqRefl (chainMat T i₁ j y))
      (kron_dimAt T₁ T₂ i₁ (succ j) y₁ y₂) (kron_dimAt T₁ T₂ i₁ j y₁ y₂) (kron_dimAt T₁ T₂ i₁ zero y₁ y₂)
    have s1 := matEq_of_eq ((chainMat_succ (Γ := Δ) T i₁ j y).eqTrans eL)
      (M := T₁.dimAt i₁ (succ j) y₁ * T₂.dimAt i₁ (succ j) y₂)
      (N := T₁.dimAt i₁ zero y₁ * T₂.dimAt i₁ zero y₂)
    have s2 := matMul_congr_right
      (matKron (T₁.LAt i₁ j y₁) (T₂.LAt i₁ j y₂)
        (T₁.dimAt i₁ (succ j) y₁) (T₁.dimAt i₁ j y₁) (T₂.dimAt i₁ (succ j) y₂) (T₂.dimAt i₁ j y₂))
      (T₁.dimAt i₁ (succ j) y₁ * T₂.dimAt i₁ (succ j) y₂)
      (T₁.dimAt i₁ j y₁ * T₂.dimAt i₁ j y₂)
      (T₁.dimAt i₁ zero y₁ * T₂.dimAt i₁ zero y₂) hih
    have s3 := matMul_matKron (Γ := Δ) (T₁.LAt i₁ j y₁) (T₂.LAt i₁ j y₂) (chainMat T₁ i₁ j y₁) (chainMat T₂ i₁ j y₂)
      (T₁.dimAt i₁ (succ j) y₁) (T₁.dimAt i₁ j y₁) (T₁.dimAt i₁ zero y₁)
      (T₂.dimAt i₁ (succ j) y₂) (T₂.dimAt i₁ j y₂) (T₂.dimAt i₁ zero y₂)
    have s4 := matKron_congr_matEq
      (matEq_symm (matEq_of_eq (chainMat_succ (Γ := Δ) T₁ i₁ j y₁)
        (M := T₁.dimAt i₁ (succ j) y₁) (N := T₁.dimAt i₁ zero y₁)))
      (matEq_symm (matEq_of_eq (chainMat_succ (Γ := Δ) T₂ i₁ j y₂)
        (M := T₂.dimAt i₁ (succ j) y₂) (N := T₂.dimAt i₁ zero y₂)))
    exact matEq_trans s1 (matEq_trans s2 (matEq_trans s3 s4))

/-- Node Gram matrices of a Kronecker triangle factor as the Kronecker product of node Gram matrices. -/
theorem nodeGram_kronTriangle (T₁ T₂ : LiftTriangle) (i k x₁ x₂ : PTm n) :
    Γ ⊢[PRAAx] matEq
      (nodeGram (kronTriangle T₁ T₂) i k (pairT x₁ x₂))
      (matKron (nodeGram T₁ i k x₁) (nodeGram T₂ i k x₂)
        (T₁.d₀At x₁) (T₁.d₀At x₁) (T₂.d₀At x₂) (T₂.d₀At x₂))
      (T₁.d₀At x₁ * T₂.d₀At x₂) (T₁.d₀At x₁ * T₂.d₀At x₂) := by
  let T := kronTriangle T₁ T₂
  let x := pairT x₁ x₂
  have hX := chainMat_kronTriangle (Γ := Γ) T₁ T₂ i k x₁ x₂
  have eNB := congrMatMul (.eqRefl (chainMat T i k x)) (kron_JAt (Γ := Γ) T₁ T₂ i x₁ x₂)
    (kron_dimAt T₁ T₂ i k x₁ x₂) (kron_dimAt T₁ T₂ i zero x₁ x₂) (kron_d₀At T₁ T₂ x₁ x₂)
  have hNB : Γ ⊢[PRAAx] matEq (nodeBasis T i k x)
      (matKron (nodeBasis T₁ i k x₁) (nodeBasis T₂ i k x₂)
        (T₁.dimAt i k x₁) (T₁.d₀At x₁) (T₂.dimAt i k x₂) (T₂.d₀At x₂))
      (T₁.dimAt i k x₁ * T₂.dimAt i k x₂) (T₁.d₀At x₁ * T₂.d₀At x₂) :=
    matEq_trans
      (matEq_of_eq eNB (M := T₁.dimAt i k x₁ * T₂.dimAt i k x₂) (N := T₁.d₀At x₁ * T₂.d₀At x₂))
      (matEq_trans
        (matMul_congr_left
          (matKron (T₁.JAt i x₁) (T₂.JAt i x₂)
            (T₁.dimAt i zero x₁) (T₁.d₀At x₁) (T₂.dimAt i zero x₂) (T₂.d₀At x₂))
          (T₁.dimAt i k x₁ * T₂.dimAt i k x₂)
          (T₁.dimAt i zero x₁ * T₂.dimAt i zero x₂) (T₁.d₀At x₁ * T₂.d₀At x₂) hX)
        (matMul_matKron (chainMat T₁ i k x₁) (chainMat T₂ i k x₂) (T₁.JAt i x₁) (T₂.JAt i x₂)
          (T₁.dimAt i k x₁) (T₁.dimAt i zero x₁) (T₁.d₀At x₁)
          (T₂.dimAt i k x₂) (T₂.dimAt i zero x₂) (T₂.d₀At x₂)))
  have eG := congrMetricGram (kron_GAt (Γ := Γ) T₁ T₂ i k x₁ x₂) (.eqRefl (nodeBasis T i k x))
    (kron_dimAt T₁ T₂ i k x₁ x₂) (kron_d₀At T₁ T₂ x₁ x₂)
  exact matEq_trans
    (matEq_of_eq eG (M := T₁.d₀At x₁ * T₂.d₀At x₂) (N := T₁.d₀At x₁ * T₂.d₀At x₂))
    (matEq_trans
      (metricGram_congr_matEq
        (matEq_refl
          (matKron (T₁.GAt i k x₁) (T₂.GAt i k x₂)
            (T₁.dimAt i k x₁) (T₁.dimAt i k x₁) (T₂.dimAt i k x₂) (T₂.dimAt i k x₂))
          (T₁.dimAt i k x₁ * T₂.dimAt i k x₂) (T₁.dimAt i k x₁ * T₂.dimAt i k x₂))
        hNB)
      (metricGram_matKron (T₁.GAt i k x₁) (T₂.GAt i k x₂) (nodeBasis T₁ i k x₁) (nodeBasis T₂ i k x₂)
        (T₁.dimAt i k x₁) (T₁.d₀At x₁) (T₂.dimAt i k x₂) (T₂.d₀At x₂)))

end LeanProofs.IPRA.Analysis.RationalLiftChainExchange
