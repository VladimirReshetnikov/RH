import IPRADerivations.Core.EvalTactics

/-!
# Regression suite for `Core/EvalTactics`

Standalone positive and negative regression checks covering:
* `ipra_pair_simp`: single-pass memoized collapse of nested `fstT`/`sndT` pair
  projections including a 12-field balanced `pairT` tree (22+ projections) with
  folded `def`s, `pairVector`, `with [hQ]` chaining via `Prf.fstE`/`Prf.sndE`,
  hypothesis rewriting (`at h`), `PTm.num 16383` safety, and partial reduction;
* `ipra_eval`: meta-level `Syn.subst_subst` / `inst2` / `inst3` / `pairVectorField`
  reductions, object-level `PTm.toPR` (`ap1`/`ap2`/`ap3`/`app`), `rec1`, `rec2`,
  `recDef` (`Matrix.vecCons` and `Fin.cases`), `sim₁`/`sim₂`, folded `def` bodies
  with RHS untouched (both `rec2_succ` and `inst2` styles), and partial goals
  closed by `ipra_ring`;
* Negative checks (`fail_if_success`): non-`Prf` goal, invalid context/theory/type
  in `with`, no projections for `ipra_pair_simp`, and no-op for `ipra_eval`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs true
set_option linter.unusedVariables true

namespace LeanProofs.IPRA.Checks.EvalTacticsTests

open_ipra

section Fixtures

private def fixedData12 {n : ℕ} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : PTm n) : PTm n :=
  pairT
    (pairT (pairT a0 a1) (pairT a2 (pairT a3 (pairT a4 a5))))
    (pairT (pairT a6 a7) (pairT a8 (pairT a9 (pairT a10 a11))))

private def bodyTerm12 {n : ℕ} (d : PTm n) : PTm n :=
  fstT (fstT (fstT d)) +
  sndT (fstT (fstT d)) +
  fstT (sndT (fstT d)) +
  fstT (sndT (sndT (fstT d))) +
  fstT (sndT (sndT (sndT (fstT d)))) +
  sndT (sndT (sndT (sndT (fstT d)))) +
  fstT (fstT (sndT d)) +
  sndT (fstT (sndT d)) +
  fstT (sndT (sndT d)) +
  fstT (sndT (sndT (sndT d))) +
  fstT (sndT (sndT (sndT (sndT d)))) +
  sndT (sndT (sndT (sndT (sndT d))))

private def paramData {n : ℕ} (a b c : PTm n) : PTm n := pairT a (pairT b c)

private def body2 : PTm 2 :=
  (var 0 + fstT (var 1)) * (fstT (sndT (var 1)) + sndT (sndT (var 1)))

private def sampleBody : PTm 2 :=
  var 0 * fstT (var 1) + sndT (sndT (var 1))

private def sampleF : PR 2 := PTm.toPR sampleBody

private def recBase : PTm 1 := fstT (var 0) + sndT (var 0)
private def recStep : PTm 3 :=
  fstT (var 2) + var 0 * var 1 + fstT (sndT (var 2)) + sndT (sndT (var 2))
private def foldF : PR 2 := rec2 recBase recStep
private def foldRec {n : ℕ} (S R N j : PTm n) : PTm n := ap2 foldF j (paramData S R N)

private def stepRecUpdate {n : ℕ} (S R N j acc : PTm n) : PTm n := S + j * acc + R + N
private def stepRecBody : PTm 3 :=
  stepRecUpdate (fstT (var 2)) (fstT (sndT (var 2))) (sndT (sndT (var 2))) (var 0) (var 1)
private def stepFoldF : PR 2 := rec2 recBase stepRecBody
private def stepFold {n : ℕ} (S R N j : PTm n) : PTm n := ap2 stepFoldF j (paramData S R N)

private def recDefBase : PTm 2 := fstT (var 0) + sndT (var 1)
private def recDefStep : PTm 4 := var 0 + var 1 + fstT (var 2) + sndT (var 3)
private def recDefF : PR 3 := recDef recDefBase recDefStep

private def simB1 : PTm 1 := fstT (var 0)
private def simB2 : PTm 1 := sndT (var 0)
private def simS1 : PTm 4 := var 0 + var 1 + var 2 + fstT (var 3)
private def simS2 : PTm 4 := var 2 + sndT (var 3)

private def badMetaBody : PTm 3 := var 0 + var 1 * var 2

end Fixtures

/-! ## 1. 12-field balanced pairT tree (22+ projections) -/

theorem pair_simp_12_field_tree {n : ℕ} {Γ : List (Fm PTm n)}
    (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : PTm n) :
    Γ ⊢[PRAAx]
      (fstT (fstT (fstT (fixedData12 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11))) +
       sndT (fstT (fstT (fixedData12 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11))) +
       fstT (sndT (fstT (fixedData12 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11))) +
       fstT (sndT (sndT (fstT (fixedData12 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11)))) +
       fstT (sndT (sndT (sndT (fstT (fixedData12 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11))))) +
       sndT (sndT (sndT (sndT (fstT (fixedData12 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11))))) +
       fstT (fstT (sndT (fixedData12 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11))) +
       sndT (fstT (sndT (fixedData12 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11))) +
       fstT (sndT (sndT (fixedData12 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11))) +
       fstT (sndT (sndT (sndT (fixedData12 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11)))) +
       fstT (sndT (sndT (sndT (sndT (fixedData12 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11))))) +
       sndT (sndT (sndT (sndT (sndT (fixedData12 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11)))))) ≐
      (a0 + a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9 + a10 + a11) := by
  ipra_pair_simp using [fixedData12]

theorem eval_12_field_body_term {n : ℕ} {Γ : List (Fm PTm n)}
    (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : PTm n) :
    Γ ⊢[PRAAx] bodyTerm12 (fixedData12 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11) ≐
      (a0 + a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9 + a10 + a11) := by
  ipra_eval [bodyTerm12, fixedData12]

/-! ## 2 & 3. `inst2 body i (parameters ...)` and `ap2 nameF i (data ...)` -/

theorem eval_inst2_parameters {n : ℕ} {Γ : List (Fm PTm n)} (i a b c : PTm n) :
    Γ ⊢[PRAAx] inst2 body2 i (paramData a b c) ≐ (i + a) * (b + c) := by
  ipra_eval [body2, paramData]

/-! ## Projections inside substitutions into opaque bodies -/

private def indexBack (f : PTm 2) : PTm 2 :=
  inst2 f (monus (fstT (var 1)) (succ (var 0))) (sndT (var 1))

theorem eval_opaque_body {n : ℕ} {Γ : List (Fm PTm n)} (f : PTm 2) (N j y : PTm n) :
    Γ ⊢[PRAAx] inst2 (indexBack f) j (pairT N y) ≐ inst2 f (monus N (succ j)) y := by
  fail_if_success (ipra_eval [indexBack,subst_inst2]; done)
  ipra_eval! [indexBack,subst_inst2]

theorem eval_nested_bodies {Γ : List (Fm PTm 2)} (g : PTm 3) (f : PTm 2) (i s a b : PTm 2)
    (hs : Γ ⊢[PRAAx] s ≐ pairT a b) :
    Γ ⊢[PRAAx] inst2 (inst3 g (var 0) (inst2 f (var 0) (fstT (var 1))) (sndT (var 1))) i s ≐
      inst3 g i (inst2 f i a) b := by
  ipra_eval! [subst_inst2,subst_inst3] with [hs]

-- The ambient arity can coincide with the arity of the body. Projections
-- on the right still belong to the arguments, never to the body itself.
theorem eval_binary_rhs {Γ : List (Fm PTm 2)} (f : PTm 2) (a b : PTm 2) :
    Γ ⊢[PRAAx] inst2 f a b ≐ inst2 f (fstT (pairT a b)) b := by
  ipra_eval!

theorem eval_ternary_rhs {Γ : List (Fm PTm 3)} (f : PTm 3) (a b c : PTm 3) :
    Γ ⊢[PRAAx] inst3 f a b c ≐ inst3 f a (sndT (pairT a b)) c := by
  ipra_eval!

theorem eval_distinct_bodies {n : ℕ} {Γ : List (Fm PTm n)} (f g : PTm 2) (a b : PTm n)
    (h : Γ ⊢[PRAAx] inst2 f a b ≐ inst2 g a b) :
    Γ ⊢[PRAAx] Syn.subst ![fstT (pairT a b),sndT (pairT a b)] f ≐ inst2 g a b := by
  fail_if_success (ipra_eval!; done)
  ipra_eval!
  exact h

theorem eval_ap2_toPR_sample {n : ℕ} {Γ : List (Fm PTm n)} (i a b c : PTm n) :
    Γ ⊢[PRAAx] ap2 sampleF i (paramData a b c) ≐ i * a + c := by
  ipra_eval [sampleF, sampleBody, paramData]

/-! ## 4. Recursive `fold (succ j)` with LHS unwrap and RHS untouched -/

theorem eval_fold_succ_self_ref {n : ℕ} {Γ : List (Fm PTm n)} (S R N j : PTm n) :
    Γ ⊢[PRAAx] stepFold S R N (succ j) ≐ stepRecUpdate S R N j (stepFold S R N j) := by
  ipra_eval [stepFold, stepFoldF, stepRecBody, paramData]

theorem eval_fold_succ_arith {n : ℕ} {Γ : List (Fm PTm n)} (S R N j : PTm n) :
    Γ ⊢[PRAAx] foldRec S R N (succ j) ≐ (S + j * foldRec S R N j + R + N) := by
  ipra_eval [foldRec, foldF, recStep, paramData]

/-! ## 5. `rec1`, `rec2`, `recDef`, `sim₁`, `sim₂`, and `pairVector` / `pairVectorField` -/

theorem eval_rec1_zero {n : ℕ} {Γ : List (Fm PTm n)} (s1 : PTm 2) :
    Γ ⊢[PRAAx] ap1 (rec1 (zero + zero : PTm 0) s1) zero ≐ (zero + zero) := by
  ipra_eval

theorem eval_rec1_succ {n : ℕ} {Γ : List (Fm PTm n)} (c0 : PTm 0) (y : PTm n) :
    Γ ⊢[PRAAx] ap1 (rec1 c0 (var 0 + var 1)) (succ y) ≐ (y + ap1 (rec1 c0 (var 0 + var 1)) y) := by
  ipra_eval

theorem eval_rec2_zero {n : ℕ} {Γ : List (Fm PTm n)} (a b : PTm n) :
    Γ ⊢[PRAAx] ap2 (rec2 recBase recStep) zero (pairT a b) ≐ (a + b) := by
  ipra_eval [recBase]

theorem eval_recDef_zero_vecCons {n : ℕ} {Γ : List (Fm PTm n)} (a b c d : PTm n) :
    Γ ⊢[PRAAx] PTm.app recDefF ![zero, pairT a b, pairT c d] ≐ (a + d) := by
  ipra_eval [recDefF, recDefBase]

theorem eval_recDef_succ_vecCons {n : ℕ} {Γ : List (Fm PTm n)} (y a b c d : PTm n) :
    Γ ⊢[PRAAx] PTm.app recDefF ![succ y, pairT a b, pairT c d] ≐
      (y + PTm.app recDefF ![y, pairT a b, pairT c d] + a + d) := by
  ipra_eval [recDefF, recDefStep]

theorem eval_recDef_zero_finCases {n : ℕ} {Γ : List (Fm PTm n)} (a b c d : PTm n) :
    Γ ⊢[PRAAx] PTm.app recDefF (Fin.cases zero ![pairT a b, pairT c d]) ≐ (a + d) := by
  ipra_eval [recDefF, recDefBase]

theorem eval_sim1_zero {n : ℕ} {Γ : List (Fm PTm n)} (a b : PTm n) :
    Γ ⊢[PRAAx] sim₁ simB1 simB2 simS1 simS2 zero ![pairT a b] ≐ a := by
  ipra_eval [simB1]

theorem eval_sim1_succ {n : ℕ} {Γ : List (Fm PTm n)} (y a b : PTm n) :
    Γ ⊢[PRAAx] sim₁ simB1 simB2 simS1 simS2 (succ y) ![pairT a b] ≐
      (y + sim₁ simB1 simB2 simS1 simS2 y ![pairT a b] +
        sim₂ simB1 simB2 simS1 simS2 y ![pairT a b] + a) := by
  ipra_eval [simS1]

theorem eval_sim2_succ {n : ℕ} {Γ : List (Fm PTm n)} (y a b : PTm n) :
    Γ ⊢[PRAAx] sim₂ simB1 simB2 simS1 simS2 (succ y) ![pairT a b] ≐
      (sim₂ simB1 simB2 simS1 simS2 y ![pairT a b] + b) := by
  ipra_eval [simS2]

theorem pair_simp_pairVector {n : ℕ} {Γ : List (Fm PTm n)} (a b c : PTm n) :
    Γ ⊢[PRAAx]
      (fstT (pairVector 2 ![a, b, c]) + fstT (sndT (pairVector 2 ![a, b, c])) +
        sndT (sndT (pairVector 2 ![a, b, c]))) ≐ (a + b + c) := by
  ipra_pair_simp

/-- Pair reduction inside a literal argument vector in a local derivation. -/
theorem pair_simp_app_vector {n : ℕ} {Γ : List (Fm PTm n)} (a b c : PTm n)
    (h : Γ ⊢[PRAAx] PTm.app sampleF ![fstT (pairT a b), sndT (pairT a b)] ≐ c) :
    Γ ⊢[PRAAx] PTm.app sampleF ![a, b] ≐ c := by
  ipra_pair_simp at h
  exact h

theorem eval_pairVectorField_lookup {n : ℕ} {Γ : List (Fm PTm n)} (a b c : PTm n) :
    Γ ⊢[PRAAx] pairVectorField 2 (pairVector 2 ![a, b, c]) 1 ≐ b := by
  ipra_eval

/-! ## 6. `with [hQ]` chaining (`Prf.fstE` / `Prf.sndE` and `at h`) -/

theorem pair_simp_with_chaining {n : ℕ} {Γ : List (Fm PTm n)} (z a b c : PTm n)
    (hQ : Γ ⊢[PRAAx] z ≐ pairT a (pairT b c)) :
    Γ ⊢[PRAAx] (fstT z + fstT (sndT z) + sndT (sndT z)) ≐ (a + b + c) := by
  ipra_pair_simp with [hQ]

theorem pair_simp_with_at_hyp {n : ℕ} {Γ : List (Fm PTm n)} (z a b c d : PTm n)
    (hQ : Γ ⊢[PRAAx] pairT a (pairT b c) ≐ z)
    (h : Γ ⊢[PRAAx] le (fstT (sndT z)) d) :
    Γ ⊢[PRAAx] le b d := by
  ipra_pair_simp with [hQ] at h
  exact h

/-! ## 7. Meta-equality `inst2`/`inst3` with `Syn.subst_subst` -/

theorem meta_eval_inst3_body {n : ℕ} (x y z : PTm n) :
    inst3 badMetaBody x y z = x + y * z := by
  ipra_eval [badMetaBody]

theorem meta_eval_inst2_compose {n : ℕ} (G : PTm 2) (t r M x : PTm n) :
    inst2 (Syn.subst ![var 0, pairT (fstT (var 1)) (sndT (sndT (var 1)))] G) t (pairT r (pairT M x)) =
      inst2 G t (pairT (fstT (pairT r (pairT M x))) (sndT (sndT (pairT r (pairT M x))))) := by
  ipra_eval

/-! ## 8. `PTm.num 16383` safety inside a pair tree -/

theorem pair_simp_large_num_safe {n : ℕ} {Γ : List (Fm PTm n)} (a b : PTm n) :
    Γ ⊢[PRAAx]
      (fstT (pairT (PTm.num 16383) (pairT a (PTm.num 16383 + b))) +
        fstT (sndT (pairT (PTm.num 16383) (pairT a (PTm.num 16383 + b)))) +
        sndT (sndT (pairT (PTm.num 16383) (pairT a (PTm.num 16383 + b))))) ≐
      (PTm.num 16383 + a + (PTm.num 16383 + b)) := by
  ipra_pair_simp

theorem eval_large_num_safe {n : ℕ} {Γ : List (Fm PTm n)} (i a b : PTm n) :
    Γ ⊢[PRAAx] ap2 sampleF i (paramData (PTm.num 16383) a b) ≐ (i * PTm.num 16383 + b) := by
  ipra_eval [sampleF, sampleBody, paramData]

/-! ## 9. Partial reduction leaving clean goal for `ipra_ring` -/

theorem pair_simp_partial_then_ring {n : ℕ} {Γ : List (Fm PTm n)} (a b c : PTm n) :
    Γ ⊢[PRAAx] (fstT (pairT a b) + sndT (pairT b c) + zero) ≐ (c + a) := by
  ipra_pair_simp
  ipra_ring

theorem eval_partial_then_ring {n : ℕ} {Γ : List (Fm PTm n)} (i a b c : PTm n) :
    Γ ⊢[PRAAx] inst2 body2 i (paramData a b c) ≐ ((b + c) * (a + i)) := by
  ipra_eval [body2, paramData]
  ipra_ring

/-! ## 10. Negative checks (`fail_if_success`) -/

private example : (1 : ℕ) = 1 := by
  fail_if_success ipra_pair_simp
  rfl

private example {n : ℕ} {Γ : List (Fm PTm n)} (a b c : PTm n) (bad : Nat)
    (hWrongCtx : ((zero : PTm n) ≐ zero) :: Γ ⊢[PRAAx] a ≐ pairT b c)
    (hWrongTheory : Γ ⊢[(fun _ _ => False : Theory PTm)] a ≐ pairT b c)
    (hNonPair : Γ ⊢[PRAAx] a ≐ (b + c)) :
    Γ ⊢[PRAAx] a ≐ (b + c) := by
  let _ := bad
  let _ := hWrongCtx
  let _ := hWrongTheory
  fail_if_success ipra_pair_simp
  fail_if_success ipra_pair_simp with [bad]
  fail_if_success ipra_pair_simp with [hWrongCtx]
  fail_if_success ipra_pair_simp with [hWrongTheory]
  fail_if_success ipra_pair_simp with [hNonPair]
  fail_if_success ipra_eval
  exact hNonPair

end LeanProofs.IPRA.Checks.EvalTacticsTests
