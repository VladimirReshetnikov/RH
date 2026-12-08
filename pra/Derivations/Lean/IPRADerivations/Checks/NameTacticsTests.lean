import IPRADerivations.Analysis.Names.Arithmetic.NameTactics

/-!
# Regression Tests for `Analysis/Names/Arithmetic/NameTactics`

Exercises every tactic and edge case documented in `NameTactics.lean`:
`ipra_name_regular`, `ipra_name_chain`/`ipra_name_eq`, `ipra_name_ring`,
`ipra_name_envelope`/`ipra_name_samples`, and `ipra_name_eval`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs true
set_option linter.unusedVariables true

namespace LeanProofs.IPRA.Analysis.NameTactics.Tests

open LeanProofs.IPRA
open LeanProofs.ConciseIPRA
open Syn
open scoped Fm
open LeanProofs.IPRA.PTm (num)
open LeanProofs.ConciseIPRA.PTm (zero)
open LeanProofs.IPRA.Analysis.GaussianEuclideanDistanceName (pointCN)
open LeanProofs.IPRA.Analysis.GaussianNameEquivalence
  (diagonalEquivalent crossEquivalent)
open LeanProofs.IPRA.Analysis.GaussianNameArithmetic
  (addF multiplyF addData multiplyData multiplyModulus input)
open LeanProofs.IPRA.Analysis.GaussianNameRingLaws
  (zeroF oneF negativeF negativeData tripleInput)
open LeanProofs.IPRA.Analysis.GaussianRationalHorner (qzero qadd qmul canonical)
open LeanProofs.IPRA.Analysis.GaussianRationalMetric (qsub bounded distanceBounded)
open LeanProofs.IPRA.Analysis.GaussianCoefficientNameBounds (unit)
open LeanProofs.IPRA.Analysis.GaussianNameBounds (U)

section Fixtures

private def localDiffF (f g : PR 2) : PR 2 := addF f (negativeF g)
private def localDiffData {n : ℕ} (x y : PTm n) : PTm n := addData x (negativeData y)

private abbrev asymSumF (f g : PR 2) : PR 2 := addF f g
private def asymSumData {n : ℕ} (x y : PTm n) : PTm n := addData x y

private def nonConstParamF : PR 2 :=
  PTm.toPR (qadd (var 1) (var 1) : PTm 2)

private def opaqueWrapperF (f : PR 2) : PR 2 := addF f oneF
private def opaqueWrapperData {n : ℕ} (x : PTm n) : PTm n := addData x zero

private def crossPairFormula {n : ℕ} (f g : PR 2) (x y : PTm n) : Fm PTm n :=
  crossEquivalent f g x y

private def aliasConstF : PR 2 := PTm.toPR (var 1 : PTm 2)
private abbrev opaqueProdF (f g : PR 2) : PR 2 := multiplyF f g
private def opaqueProdData {n : ℕ} (f g : PR 2) (x y : PTm n) : PTm n := multiplyData f g x y

end Fixtures

/-! ## 1. `ipra_name_regular` Tests -/

section RegularTests

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem test_regular_nested (f g h : PR 2) (x y z a : PTm n)
    (hf : Γ ⊢[PRAAx] pointCN f x) (hg : Γ ⊢[PRAAx] pointCN g y)
    (hh : Γ ⊢[PRAAx] pointCN h z) :
    Γ ⊢[PRAAx] pointCN (multiplyF (addF f (negativeF g)) (addF h (multiplyF oneF constParamF)))
      (multiplyData (addF f (negativeF g)) (addF h (multiplyF oneF constParamF))
        (addData x (negativeData y)) (addData z (multiplyData oneF constParamF zero a))) := by
  ipra_name_regular

theorem test_regular_cross_endpoints_and_data_congr (f g h : PR 2) (x y y' z : PTm n)
    (hCross : Γ ⊢[PRAAx] crossEquivalent f g x y)
    (hEq : Γ ⊢[PRAAx] y ≐ y')
    (hReg : Γ ⊢[PRAAx] GaussianFastValueCut.regular h two z) :
    Γ ⊢[PRAAx] tripleInput f g (GaussianFastValueCut.nameF h) x y' (GaussianFastValueCut.nameData two z) := by
  ipra_name_regular

theorem test_regular_sequent_and_using (f g : PR 2) (x y : PTm n) (h : Γ ⊢[PRAAx] input f g x y) :
    (asymSumF f g, asymSumData x y) |> fun p =>
      (crossEquivalent f g x y :: Γ) ⊢[PRAAx] pointCN p.1 p.2 := by
  ipra_name_regular with [h] using [asymSumData]

theorem test_regular_sequent_hyp (f : PR 2) (x y : PTm n) :
    [pointCN f x, x ≐ y] ⊢[PRAAx] pointCN (addF f zeroF) (addData y zero) := by
  ipra_name_regular

end RegularTests

/-! ## 2. `ipra_name_chain` and `ipra_name_eq` Tests -/

section ChainTests

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem test_chain_diag_refl (f : PR 2) (x : PTm n) :
    Γ ⊢[PRAAx] diagonalEquivalent f f x x := by
  ipra_name_chain

theorem test_chain_multihop_symm_trans (f g h k : PR 2) (x y z w w' : PTm n)
    (h1 : Γ ⊢[PRAAx] crossEquivalent g f y x)
    (h2 : Γ ⊢[PRAAx] crossEquivalent g h y z)
    (h3 : Γ ⊢[PRAAx] diagonalEquivalent k h w z)
    (hk : Γ ⊢[PRAAx] pointCN k w)
    (hw : Γ ⊢[PRAAx] w ≐ w') :
    Γ ⊢[PRAAx] diagonalEquivalent f k x w' := by
  ipra_name_chain

theorem test_chain_clusters_and_congruence (f f' g g' : PR 2) (x x' y y' a b : PTm n)
    (h1 : Γ ⊢[PRAAx] crossEquivalent f f' x x')
    (h2 : Γ ⊢[PRAAx] crossEquivalent g g' y y') :
    Γ ⊢[PRAAx] crossEquivalent
      (addF (multiplyF f (negativeF g)) (multiplyF constParamF oneF))
      (addF (multiplyF f' (negativeF g')) (multiplyF oneF constParamF))
      (addData (multiplyData f (negativeF g) x (negativeData y))
        (multiplyData constParamF oneF GaussianRationalReciprocal.qone a))
      (addData (multiplyData f' (negativeF g') x' (negativeData y'))
        (multiplyData oneF constParamF b GaussianRationalSyntheticDivision.qone)) := by
  ipra_name_eq

end ChainTests

/-! ## 3. `ipra_name_ring` Tests -/

section RingTests

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem test_ring_pure_identity (a b : PR 2) (xa xb : PTm n)
    (ha : Γ ⊢[PRAAx] pointCN a xa) (hb : Γ ⊢[PRAAx] pointCN b xb) :
    Γ ⊢[PRAAx] crossEquivalent
      (multiplyF (addF a b) (addF a (negativeF b)))
      (addF (multiplyF a a) (negativeF (multiplyF b b)))
      (multiplyData (addF a b) (addF a (negativeF b))
        (addData xa xb) (addData xa (negativeData xb)))
      (addData (multiplyData a a xa xa) (negativeData (multiplyData b b xb xb))) := by
  ipra_name_ring

theorem test_ring_arbitrary_anchors (a : PR 2) (xa ank1 ank2 : PTm n)
    (ha : Γ ⊢[PRAAx] pointCN a xa) :
    Γ ⊢[PRAAx] crossEquivalent
      (multiplyF oneF (addF (addF a zeroF) (addF (negativeF a) a)))
      a
      (multiplyData oneF (addF (addF a zeroF) (addF (negativeF a) a))
        ank1 (addData (addData xa ank2) (addData (negativeData xa) xa)))
      xa := by
  ipra_name_ring

theorem test_ring_inverse_cancellation (D P G F : PR 2) (d p g f a1 a2 : PTm n)
    (hD : Γ ⊢[PRAAx] pointCN D d) (hP : Γ ⊢[PRAAx] pointCN P p)
    (hG : Γ ⊢[PRAAx] pointCN G g) (hF : Γ ⊢[PRAAx] pointCN F f)
    (hDP : Γ ⊢[PRAAx] crossEquivalent (multiplyF D P) oneF (multiplyData D P d p) a1)
    (hGDF : Γ ⊢[PRAAx] crossEquivalent
      (multiplyF (multiplyF G D) F) oneF
      (multiplyData (multiplyF G D) F (multiplyData G D g d) f) a2) :
    Γ ⊢[PRAAx] crossEquivalent (multiplyF F G) P (multiplyData F G f g) p := by
  ipra_name_ring

theorem test_ring_gauss_four_equations
    (Q0 Q1 D0 D1 R0 R1 N0 N1 : PR 2)
    (q0 q1 d0 d1 r0 r1 n0 n1 a0 a1 : PTm n)
    (hQ0 : Γ ⊢[PRAAx] pointCN Q0 q0) (hQ1 : Γ ⊢[PRAAx] pointCN Q1 q1)
    (hD0 : Γ ⊢[PRAAx] pointCN D0 d0) (hD1 : Γ ⊢[PRAAx] pointCN D1 d1)
    (hR0 : Γ ⊢[PRAAx] pointCN R0 r0) (hR1 : Γ ⊢[PRAAx] pointCN R1 r1)
    (hN0 : Γ ⊢[PRAAx] pointCN N0 n0) (hN1 : Γ ⊢[PRAAx] pointCN N1 n1)
    (hq0 : Γ ⊢[PRAAx] crossEquivalent (multiplyF Q0 D0) oneF (multiplyData Q0 D0 q0 d0) a0)
    (hq1 : Γ ⊢[PRAAx] crossEquivalent (multiplyF Q1 D1) oneF (multiplyData Q1 D1 q1 d1) a1)
    (hr0 : Γ ⊢[PRAAx] crossEquivalent (multiplyF R0 D0) N0 (multiplyData R0 D0 r0 d0) n0)
    (hr1 : Γ ⊢[PRAAx] crossEquivalent (multiplyF R1 D1) N1 (multiplyData R1 D1 r1 d1) n1) :
    Γ ⊢[PRAAx] crossEquivalent
      (addF (multiplyF Q0 N0) (multiplyF Q1 N1))
      (addF R0 R1)
      (addData (multiplyData Q0 N0 q0 n0) (multiplyData Q1 N1 q1 n1))
      (addData r0 r1) := by
  ipra_name_ring

theorem test_ring_local_diff_cancel (A B : PR 2) (xa xb : PTm n)
    (hA : Γ ⊢[PRAAx] pointCN A xa) (hB : Γ ⊢[PRAAx] pointCN B xb) :
    Γ ⊢[PRAAx] crossEquivalent
      (addF (localDiffF A B) B) A
      (addData (localDiffData xa xb) xb) xa := by
  ipra_name_ring

theorem test_ring_const_param_rational_bridge (f : PR 2) (xf a b c : PTm n)
    (hf : Γ ⊢[PRAAx] pointCN f xf)
    (hInv : Γ ⊢[PRAAx] qmul a b ≐ GaussianRationalReciprocal.qone)
    (hSum : Γ ⊢[PRAAx] qadd a b ≐ c) :
    Γ ⊢[PRAAx]
      crossEquivalent
        (multiplyF constParamF (multiplyF constParamF f)) f
        (multiplyData constParamF (multiplyF constParamF f) a (multiplyData constParamF f b xf)) xf ⋏
      diagonalEquivalent
        (addF constParamF constParamF) constParamF
        (addData a b) c := by
  ipra_name_ring

theorem test_ring_asym_and_non_const_and_partial_opaque_and_formula_wrapper
    (f g : PR 2) (xf xg anc : PTm n)
    (hfg : Γ ⊢[PRAAx] crossPairFormula (asymSumF f g) nonConstParamF (asymSumData xf xg) anc)
    (hW : Γ ⊢[PRAAx] pointCN (opaqueWrapperF nonConstParamF) (opaqueWrapperData anc))
    (hWeq : Γ ⊢[PRAAx] crossEquivalent (opaqueWrapperF nonConstParamF) f
      (opaqueWrapperData anc) xf) :
    (pointCN g xg :: Γ) ⊢[PRAAx]
      crossEquivalent (addF (asymSumF f g) (opaqueWrapperF nonConstParamF)) (addF nonConstParamF f)
        (addData (asymSumData xf xg) (opaqueWrapperData anc)) (addData anc xf) := by
  ipra_name_ring

theorem test_ring_alias_constF_minus_one (f : PR 2) (x : PTm n)
    (hf : Γ ⊢[PRAAx] pointCN f x) :
    Γ ⊢[PRAAx]
      crossEquivalent (multiplyF f f) (addF (multiplyF f (addF f aliasConstF)) f)
        (multiplyData f f x x)
        (addData (multiplyData f (addF f aliasConstF) x (addData x (qsub qzero GaussianRationalReciprocal.qone))) x) := by
  ipra_name_ring

theorem test_ring_opaque_abbrev_prod_atom (f g h : PR 2) (x y z : PTm n)
    (hp : Γ ⊢[PRAAx] pointCN (opaqueProdF f g) (opaqueProdData f g x y))
    (hq : Γ ⊢[PRAAx] pointCN h z) :
    Γ ⊢[PRAAx]
      crossEquivalent (multiplyF (opaqueProdF f g) h) (multiplyF h (opaqueProdF f g))
        (multiplyData (opaqueProdF f g) h (opaqueProdData f g x y) z)
        (multiplyData h (opaqueProdF f g) z (opaqueProdData f g x y)) := by
  ipra_name_ring

end RingTests

/-! ## 4. `ipra_name_envelope` & `ipra_name_samples` Tests -/

section EnvelopeTests

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem test_envelope_from_raw_diag (f g : PR 2) (x y K : PTm n)
    (hf : Γ ⊢[PRAAx] pointCN f x) (hg : Γ ⊢[PRAAx] pointCN g y)
    (hEnv : Γ ⊢[PRAAx] GaussianValueNormalizerExtensionality.rawDiagonal f g x y K) :
    Γ ⊢[PRAAx] crossEquivalent f g x y := by
  ipra_name_envelope

theorem test_envelope_with_explicit_K (f g : PR 2) (x y : PTm n)
    (hf : Γ ⊢[PRAAx] pointCN f x) (hg : Γ ⊢[PRAAx] pointCN g y)
    (hStep : Γ.map Fm.shift ⊢[PRAAx]
      distanceBounded (ap2 f (var 0) (Syn.shift x)) (ap2 g (var 0) (Syn.shift y))
        (Syn.shift two) (unit (var 0))) :
    Γ ⊢[PRAAx] crossEquivalent f g x y := by
  ipra_name_envelope two
  exact hStep

theorem test_samples_auto_close_zero_const (a anc : PTm n)
    (ha : Γ ⊢[PRAAx] a ≐ qzero) :
    Γ ⊢[PRAAx] crossEquivalent constParamF zeroF a anc := by
  have ha' : (Γ.map Fm.shift) ⊢[PRAAx] Syn.shift a ≐ qzero := by
    simpa only [Fm.shift, Fm.subst_eq, Syn.shift, GaussianRationalHorner.subst_qzero] using ha.shift
  ipra_name_samples
  exact (GaussianNameRingLaws.constant_parameter_at (var 0) (Syn.shift a)).eqTrans
    (ha'.eqTrans (GaussianNameRingLaws.zero_at (var 0) (Syn.shift anc)).eqSymm)

theorem test_samples_auto_close_const_refl (a : PTm n) :
    Γ ⊢[PRAAx] crossEquivalent constParamF constParamF a a := by
  ipra_name_samples

end EnvelopeTests

/-! ## 5. `ipra_name_eval` Tests -/

section EvalTests

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem test_eval_suite (f g : PR 2) (x y s t p r : PTm n)
    (hCross : Γ ⊢[PRAAx] crossEquivalent f g x y)
    (hle : Γ ⊢[PRAAx] le p r) :
    Γ ⊢[PRAAx]
      distanceBounded (ap2 f s x) (ap2 g t y) (unit s + unit t) (unit s * unit t) ⋏
      distanceBounded (ap2 f s x) (ap2 f t x) (unit s + unit t) (unit s * unit t) ⋏
      distanceBounded (ap2 f p x) (ap2 g p y) two (unit p) ⋏
      distanceBounded (ap2 f r x) (ap2 f p x) two (unit p) ⋏
      distanceBounded (ap2 (addF f g) p (addData x y))
        (qadd (ap2 f p x) (ap2 g p y)) GaussianNameRingLaws.three (unit p) ⋏
      distanceBounded (ap2 (multiplyF f g) p (multiplyData f g x y))
        (qmul (ap2 f p x) (ap2 g p y)) (multiplyModulus f g x y + one) (unit p) ⋏
      distanceBounded (ap2 (negativeF f) p (negativeData x))
        (qsub qzero (ap2 f p x)) GaussianNameRingLaws.three (unit p) ⋏
      distanceBounded (ap2 (localDiffF f g) p (localDiffData x y))
        (qsub (ap2 f p x) (ap2 g p y)) (num 6) (unit p) ⋏
      bounded (ap2 f s x) (U f x) one ⋏
      canonical (ap2 (addF f g) p (addData x y)) ⋏
      canonical (ap2 (multiplyF f g) p (multiplyData f g x y)) ⋏
      canonical (ap2 (negativeF f) p (negativeData x)) ⋏
      canonical (ap2 (GaussianFastValueCut.nameF f) p (GaussianFastValueCut.nameData two x)) ⋏
      ap2 zeroF p x ≐ qzero ⋏
      ap2 oneF p x ≐ GaussianRationalReciprocal.qone ⋏
      ap2 constParamF p x ≐ x := by
  refine .andI (by ipra_name_eval) (.andI (by ipra_name_eval) (.andI (by ipra_name_eval)
    (.andI (by ipra_name_eval) (.andI (by ipra_name_eval) (.andI (by ipra_name_eval)
      (.andI (by ipra_name_eval) (.andI (by ipra_name_eval) (.andI (by ipra_name_eval)
        (.andI (by ipra_name_eval) (.andI (by ipra_name_eval) (.andI (by ipra_name_eval)
          (.andI (by ipra_name_eval) (.andI (by ipra_name_eval) (.andI (by ipra_name_eval)
            (by ipra_name_eval)))))))))))))))

end EvalTests

end LeanProofs.IPRA.Analysis.NameTactics.Tests
