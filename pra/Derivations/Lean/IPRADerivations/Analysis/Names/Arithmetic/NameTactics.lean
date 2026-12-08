import IPRADerivations.Analysis.Names.Arithmetic.GaussianNameRingLaws
import IPRADerivations.Core.AlgebraTactics
import IPRADerivations.Core.RewriteTactics

/-!
# Domain Automation for Fast Normalized Gaussian Names

Zero-fan-out leaf tactic module anchored at
`Analysis/Names/Arithmetic/GaussianNameRingLaws`, `Core/AlgebraTactics`, and
`Core/RewriteTactics`. All `PR 2` and `PTm n` name constructors (`addF`, `addData`,
`multiplyF`, `multiplyData`, `negativeF`, `negativeData`, `zeroF`, `oneF`, `constParamF`,
`GaussianFastValueCut.nameF`/`nameData`, `GaussianNamedDifference.nameF`/`data`) are
treated as opaque AST constructors — never expanded with default `whnf` or default `isDefEq`.

Provides five user-facing tactics:
* `ipra_name_regular (with [h₁, …])? (using [d₁, …])?` — derive `pointCN f x`
  (and `input`, `tripleInput`, `⋏`/`∧` conjunctions) structurally, including
  `crossEquivalent` endpoint extraction and `pointCN_data_congr`.
* `ipra_name_chain (with [h₁, …])? (using [d₁, …])?` (alias `ipra_name_eq`) —
  derive `crossEquivalent f g x y` and `diagonalEquivalent f g x y` via BFS
  equivalence closure, `0`/`1` clusters, `cross_data_congr`, and premise-free
  structural congruence (`add_cross`, `multiply_cross`, `negative_cross`).
* `ipra_name_ring (with [h₁, …])? (using [d₁, …])?` — derive `crossEquivalent` /
  `diagonalEquivalent` modulo the full `CommRing (NameQ Γ)` quotient theory and
  harvested name/rational ideal-membership hypotheses (`ring1` fast path +
  atom-abstracted Gröbner `grind`).
* `ipra_name_envelope (K)? (with [h₁, …])? (using [d₁, …])?` (alias `ipra_name_samples`) —
  close `crossEquivalent` directly from `rawDiagonal` / `diagonalRate` /
  `diagonalEquivalent` / `pointwiseEqual`, or discharge both `pointCN` premises
  and reduce to the single clean shifted same-clock comparison / sample equality subgoal.
* `ipra_name_eval (with [h₁, …])? (using [d₁, …])?` — discharge name-evaluation
  bridges (`cross_at`, `point_at`, `cross_diagonal_at`, `diagonal_at`,
  `point_at_later`, `add_sample_error`, `multiply_sample_error`, `negative_sample_error`,
  `diff_sample_error`, `sample_bound`, `*_canonical`, `zero_at`, `one_at`,
  `constant_parameter_at`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs true
set_option linter.unusedVariables true

namespace LeanProofs.IPRA.Analysis.NameTactics

/-! ## Section 1: Pure Kernel Helper Lemmas & Quotient Ring `NameQ Γ` -/

section KernelHelpers

open LeanProofs.IPRA
open LeanProofs.ConciseIPRA
open Syn
open scoped Fm
open LeanProofs.ConciseIPRA.PTm (zero succ)
open LeanProofs.IPRA.PTm (num)
open LeanProofs.IPRA.Analysis.GaussianEuclideanDistanceName (pointCN shift_pointCN)
open LeanProofs.IPRA.Analysis.GaussianNameEquivalence
  (diagonalEquivalent crossEquivalent shift_diagonalEquivalent shift_crossEquivalent
    cross_data_congr diagonal_at cross_at cross_diagonal_at point_at point_at_later
    diagonal_to_cross cross_to_diagonal diagonal_refl cross_refl cross_symm cross_trans)
open LeanProofs.IPRA.Analysis.GaussianNameArithmetic
  (addF multiplyF addData multiplyData multiplyModulus input
    add_fast multiply_fast add_canonical multiply_canonical
    add_equivalent multiply_equivalent)
open LeanProofs.IPRA.Analysis.GaussianNameRingLaws
  (zeroF oneF negativeF negativeData three tripleInput
    equivalent_of_envelope add_sample_error multiply_sample_error negative_sample_error
    add_sample_error_right zero_at one_at constant_parameter_at constant_parameter_regular
    zero_name_cross one_name_cross zero_fast one_fast constant_zero_cross constant_one_cross
    negative_fast negative_canonical negative_equivalent
    add_commutative add_associative add_zero add_zero_left add_negative
    multiply_commutative multiply_associative multiply_one multiply_one_left
    multiply_zero_left multiply_zero_right multiply_unit_left multiply_unit_right
    distributive right_distributive)
open LeanProofs.IPRA.Analysis.GaussianRationalHorner (qzero qadd qmul canonical)
open LeanProofs.IPRA.Analysis.GaussianRationalMetric
  (qnegative qsub bounded distanceBounded qnegative_canonical)
open LeanProofs.IPRA.Analysis.GaussianCoefficientNameBounds (unit unit_positive)
open LeanProofs.IPRA.Analysis.GaussianRationalDistanceOrder
  (distance_congr distance_triangle_same)
open LeanProofs.IPRA.Analysis.GaussianRationalPowerDifference (distance_refl_zero)
open LeanProofs.IPRA.Analysis.GaussianRationalSyntheticDivision
  (qadd_congr qmul_congr qsub_congr qzero_add)
open LeanProofs.IPRA.Analysis.GaussianReciprocalHorner (qadd_commutative qadd_zero_right)
open LeanProofs.IPRA.Analysis.GaussianNameBounds (U sample_bound)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The constant-parameter `PR 2` sampler `fun (_, a) => a`. -/
abbrev constParamF : PR 2 := PTm.toPR (var 1 : PTm 2)

/-! ### Sequent, Regularity, and Premise-Free Congruence Adapters -/

omit Γ in
private theorem nt_wk_nil {φ : Fm PTm n} :
    ∀ {Δ : List (Fm PTm n)}, (([] : List (Fm PTm n)) ⊢[PRAAx] φ) → (Δ ⊢[PRAAx] φ)
  | [], h => h
  | _ :: _, h => (nt_wk_nil h).wk

private theorem nt_wk {φ : Fm PTm n} (ψ : Fm PTm n) (h : Γ ⊢[PRAAx] φ) :
    (ψ :: Γ) ⊢[PRAAx] φ := h.wk

private theorem nt_andI {φ ψ : Fm PTm n} (h₁ : Γ ⊢[PRAAx] φ) (h₂ : Γ ⊢[PRAAx] ψ) :
    Γ ⊢[PRAAx] φ ⋏ ψ := .andI h₁ h₂

private theorem nt_andE₁ {φ ψ : Fm PTm n} (h : Γ ⊢[PRAAx] φ ⋏ ψ) : Γ ⊢[PRAAx] φ := h.andE₁
private theorem nt_andE₂ {φ ψ : Fm PTm n} (h : Γ ⊢[PRAAx] φ ⋏ ψ) : Γ ⊢[PRAAx] ψ := h.andE₂

private theorem nt_eq_refl (a : PTm n) : Γ ⊢[PRAAx] a ≐ a := .eqRefl a
private theorem nt_eq_symm {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) : Γ ⊢[PRAAx] b ≐ a := h.eqSymm
private theorem nt_eq_trans {a b c : PTm n} (h₁ : Γ ⊢[PRAAx] a ≐ b) (h₂ : Γ ⊢[PRAAx] b ≐ c) :
    Γ ⊢[PRAAx] a ≐ c := h₁.eqTrans h₂

/-- Extract left-endpoint regularity from any `crossEquivalent` derivation. -/
theorem pointCN_of_cross_left {f g : PR 2} {x y : PTm n}
    (h : Γ ⊢[PRAAx] crossEquivalent f g x y) : Γ ⊢[PRAAx] pointCN f x :=
  cross_trans f g f x y x h (cross_symm f g x y h)

/-- Extract right-endpoint regularity from any `crossEquivalent` derivation. -/
theorem pointCN_of_cross_right {f g : PR 2} {x y : PTm n}
    (h : Γ ⊢[PRAAx] crossEquivalent f g x y) : Γ ⊢[PRAAx] pointCN g y :=
  cross_trans g f g y x y (cross_symm f g x y h) h

/-- Transport `pointCN` across a provably equal data term. -/
theorem pointCN_data_congr {f : PR 2} {x y : PTm n}
    (he : Γ ⊢[PRAAx] x ≐ y) (hx : Γ ⊢[PRAAx] pointCN f x) : Γ ⊢[PRAAx] pointCN f y :=
  cross_data_congr f f x y x y he he (cross_refl f x hx)

/-- Premise-free congruence for `addF` / `addData` under `crossEquivalent`. -/
theorem add_cross {f₁ f₂ g₁ g₂ : PR 2} {x₁ x₂ y₁ y₂ : PTm n}
    (hf : Γ ⊢[PRAAx] crossEquivalent f₁ f₂ x₁ x₂)
    (hg : Γ ⊢[PRAAx] crossEquivalent g₁ g₂ y₁ y₂) :
    Γ ⊢[PRAAx] crossEquivalent (addF f₁ g₁) (addF f₂ g₂) (addData x₁ y₁) (addData x₂ y₂) :=
  add_equivalent f₁ f₂ g₁ g₂ x₁ x₂ y₁ y₂
    (pointCN_of_cross_left hf) (pointCN_of_cross_right hf)
    (pointCN_of_cross_left hg) (pointCN_of_cross_right hg)
    (cross_to_diagonal f₁ f₂ x₁ x₂ hf) (cross_to_diagonal g₁ g₂ y₁ y₂ hg)

/-- Premise-free congruence for `multiplyF` / `multiplyData` under `crossEquivalent`. -/
theorem multiply_cross {f₁ f₂ g₁ g₂ : PR 2} {x₁ x₂ y₁ y₂ : PTm n}
    (hf : Γ ⊢[PRAAx] crossEquivalent f₁ f₂ x₁ x₂)
    (hg : Γ ⊢[PRAAx] crossEquivalent g₁ g₂ y₁ y₂) :
    Γ ⊢[PRAAx] crossEquivalent (multiplyF f₁ g₁) (multiplyF f₂ g₂)
      (multiplyData f₁ g₁ x₁ y₁) (multiplyData f₂ g₂ x₂ y₂) :=
  multiply_equivalent f₁ f₂ g₁ g₂ x₁ x₂ y₁ y₂
    (pointCN_of_cross_left hf) (pointCN_of_cross_right hf)
    (pointCN_of_cross_left hg) (pointCN_of_cross_right hg)
    (cross_to_diagonal f₁ f₂ x₁ x₂ hf) (cross_to_diagonal g₁ g₂ y₁ y₂ hg)

/-- Premise-free congruence for `negativeF` / `negativeData` under `crossEquivalent`. -/
theorem negative_cross {f₁ f₂ : PR 2} {x₁ x₂ : PTm n}
    (hf : Γ ⊢[PRAAx] crossEquivalent f₁ f₂ x₁ x₂) :
    Γ ⊢[PRAAx] crossEquivalent (negativeF f₁) (negativeF f₂) (negativeData x₁) (negativeData x₂) :=
  negative_equivalent f₁ f₂ x₁ x₂
    (pointCN_of_cross_left hf) (pointCN_of_cross_right hf)
    (cross_to_diagonal f₁ f₂ x₁ x₂ hf)

/-- Premise-free congruence for differences `addF f (negativeF g)` under `crossEquivalent`. -/
theorem difference_cross {f₁ f₂ g₁ g₂ : PR 2} {x₁ x₂ y₁ y₂ : PTm n}
    (hf : Γ ⊢[PRAAx] crossEquivalent f₁ f₂ x₁ x₂)
    (hg : Γ ⊢[PRAAx] crossEquivalent g₁ g₂ y₁ y₂) :
    Γ ⊢[PRAAx] crossEquivalent (addF f₁ (negativeF g₁)) (addF f₂ (negativeF g₂))
      (addData x₁ (negativeData y₁)) (addData x₂ (negativeData y₂)) :=
  add_cross hf (negative_cross hg)

private theorem nt_cross_refl (f : PR 2) (x : PTm n) (hf : Γ ⊢[PRAAx] pointCN f x) :
    Γ ⊢[PRAAx] crossEquivalent f f x x := cross_refl f x hf
private theorem nt_cross_symm (f g : PR 2) (x y : PTm n)
    (h : Γ ⊢[PRAAx] crossEquivalent f g x y) : Γ ⊢[PRAAx] crossEquivalent g f y x :=
  cross_symm f g x y h
private theorem nt_cross_trans (f g h : PR 2) (x y z : PTm n)
    (h₁ : Γ ⊢[PRAAx] crossEquivalent f g x y) (h₂ : Γ ⊢[PRAAx] crossEquivalent g h y z) :
    Γ ⊢[PRAAx] crossEquivalent f h x z := cross_trans f g h x y z h₁ h₂
private theorem nt_cross_data_congr (f g : PR 2) (x x' y y' : PTm n)
    (hx : Γ ⊢[PRAAx] x ≐ x') (hy : Γ ⊢[PRAAx] y ≐ y')
    (h : Γ ⊢[PRAAx] crossEquivalent f g x y) : Γ ⊢[PRAAx] crossEquivalent f g x' y' :=
  cross_data_congr f g x x' y y' hx hy h
private theorem nt_cross_to_diag (f g : PR 2) (x y : PTm n)
    (h : Γ ⊢[PRAAx] crossEquivalent f g x y) : Γ ⊢[PRAAx] diagonalEquivalent f g x y :=
  cross_to_diagonal f g x y h
private theorem nt_diag_to_cross (f g : PR 2) (x y : PTm n)
    (hf : Γ ⊢[PRAAx] pointCN f x) (hg : Γ ⊢[PRAAx] pointCN g y)
    (h : Γ ⊢[PRAAx] diagonalEquivalent f g x y) : Γ ⊢[PRAAx] crossEquivalent f g x y :=
  diagonal_to_cross f g x y hf hg h
private theorem nt_diag_refl (f : PR 2) (x : PTm n) : Γ ⊢[PRAAx] diagonalEquivalent f f x x :=
  diagonal_refl f x

/-! ### Arbitrary-Anchor Identity & Inverse Helpers -/

/-- Right additive identity with an arbitrary datum on `zeroF`. -/
theorem add_zero_any {f : PR 2} {x anchor : PTm n} (hf : Γ ⊢[PRAAx] pointCN f x) :
    Γ ⊢[PRAAx] crossEquivalent (addF f zeroF) f (addData x anchor) x :=
  cross_trans _ _ _ _ _ _
    (add_cross (cross_refl f x hf) (zero_name_cross anchor x))
    (GaussianNameRingLaws.add_zero f x hf)

/-- Left additive identity with an arbitrary datum on `zeroF`. -/
theorem add_zero_left_any {f : PR 2} {x anchor : PTm n} (hf : Γ ⊢[PRAAx] pointCN f x) :
    Γ ⊢[PRAAx] crossEquivalent (addF zeroF f) f (addData anchor x) x :=
  cross_trans _ _ _ _ _ _
    (add_cross (zero_name_cross anchor x) (cross_refl f x hf))
    (GaussianNameRingLaws.add_zero_left f x hf)

/-- Right multiplicative identity with an arbitrary datum on `oneF`. -/
theorem multiply_one_any {f : PR 2} {x anchor : PTm n} (hf : Γ ⊢[PRAAx] pointCN f x) :
    Γ ⊢[PRAAx] crossEquivalent (multiplyF f oneF) f (multiplyData f oneF x anchor) x :=
  multiply_unit_right f oneF x anchor zero hf (one_fast anchor) (one_name_cross anchor zero)

/-- Left multiplicative identity with an arbitrary datum on `oneF`. -/
theorem multiply_one_left_any {f : PR 2} {x anchor : PTm n} (hf : Γ ⊢[PRAAx] pointCN f x) :
    Γ ⊢[PRAAx] crossEquivalent (multiplyF oneF f) f (multiplyData oneF f anchor x) x :=
  multiply_unit_left oneF f anchor x zero (one_fast anchor) hf (one_name_cross anchor zero)

/-- Left additive inverse law with an arbitrary target datum on `zeroF`. -/
theorem neg_add_zero_any {f : PR 2} {x anchor : PTm n} (hf : Γ ⊢[PRAAx] pointCN f x) :
    Γ ⊢[PRAAx] crossEquivalent (addF (negativeF f) f) zeroF (addData (negativeData x) x) anchor :=
  cross_trans _ _ _ _ _ _
    (add_commutative (negativeF f) f (negativeData x) x (negative_fast f x hf) hf)
    (cross_trans _ _ _ _ _ _ (add_negative f x hf) (zero_name_cross x anchor))

/-! ### Envelope, Sample-Equality, Difference, and Constant-Parameter Bridges -/

/-- Close `crossEquivalent f g x y` directly from a single-clock shifted distance envelope. -/
theorem cross_of_diagonal_envelope (f g : PR 2) (x y K : PTm n)
    (hf : Γ ⊢[PRAAx] pointCN f x) (hg : Γ ⊢[PRAAx] pointCN g y)
    (h : Γ.map Fm.shift ⊢[PRAAx]
      distanceBounded (ap2 f (var 0) (Syn.shift x)) (ap2 g (var 0) (Syn.shift y))
        (Syn.shift K) (unit (var 0))) :
    Γ ⊢[PRAAx] crossEquivalent f g x y :=
  equivalent_of_envelope f g x y K hf hg (.allI h)

/-- Close `crossEquivalent f g x y` from shifted sample equality. -/
theorem cross_of_sample_eq (f g : PR 2) (x y : PTm n)
    (hf : Γ ⊢[PRAAx] pointCN f x) (hg : Γ ⊢[PRAAx] pointCN g y)
    (h : Γ.map Fm.shift ⊢[PRAAx]
      ap2 f (var 0) (Syn.shift x) ≐ ap2 g (var 0) (Syn.shift y)) :
    Γ ⊢[PRAAx] crossEquivalent f g x y := by
  refine cross_of_diagonal_envelope f g x y zero hf hg ?_
  have h0 : Γ.map Fm.shift ⊢[PRAAx]
      distanceBounded (ap2 f (var 0) (Syn.shift x)) (ap2 g (var 0) (Syn.shift y))
        zero (unit (var 0)) :=
    distance_congr h.eqSymm (.eqRefl (ap2 g (var 0) (Syn.shift y))) (.eqRefl zero)
      (.eqRefl (unit (var 0)))
      (distance_refl_zero (ap2 g (var 0) (Syn.shift y)) (unit (var 0)) (unit_positive (var 0)))
  simpa only [Syn.shift, ConciseIPRA.PTm.subst_zero] using h0

/-- Close `crossEquivalent f g x y` from `rawDiagonal` or `diagonalRate`. -/
private theorem nt_cross_of_rawDiagonal (f g : PR 2) (x y K : PTm n)
    (hf : Γ ⊢[PRAAx] pointCN f x) (hg : Γ ⊢[PRAAx] pointCN g y)
    (h : Γ ⊢[PRAAx] GaussianValueNormalizerExtensionality.rawDiagonal f g x y K) :
    Γ ⊢[PRAAx] crossEquivalent f g x y :=
  equivalent_of_envelope f g x y K hf hg h

/-- Bridge a shifted `pointwiseEqual`-style `ap2` equality hypothesis to `crossEquivalent`. -/
private theorem nt_cross_of_all_sample_eq (f g : PR 2) (x y : PTm n)
    (hf : Γ ⊢[PRAAx] pointCN f x) (hg : Γ ⊢[PRAAx] pointCN g y)
    (h : Γ ⊢[PRAAx] .all (ap2 f (var 0) (Syn.shift x) ≐ ap2 g (var 0) (Syn.shift y))) :
    Γ ⊢[PRAAx] crossEquivalent f g x y := by
  refine cross_of_sample_eq f g x y hf hg ?_
  have h1 := h.shift.allE (var 0)
  simp only [Fm.subst_eq, subst_ap2, Syn.subst_var,
    Syn.up_zero, Foundations.BoundedFormulas.subst_up_shift',
    Syn.inst_zero, Syn.subst_inst_shift] at h1
  simpa only [Syn.shift] using h1

theorem qnegative_congr {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] qnegative a ≐ qnegative b :=
  Common.congrPairT (RationalAlgebra.negative_congr (congrFst h))
    (RationalAlgebra.negative_congr (congrSnd h))

theorem qsub_zero_eq_qnegative (a : PTm n) : Γ ⊢[PRAAx] qsub qzero a ≐ qnegative a :=
  (qadd_commutative qzero (qnegative a)).eqTrans (qadd_zero_right _ (qnegative_canonical a))

/-- Sample-error bridge for normalized differences within `6 / 2^k`, requiring no extra imports. -/
theorem diff_sample_error (f g : PR 2) (x y k : PTm n)
    (hf : Γ ⊢[PRAAx] pointCN f x) (hg : Γ ⊢[PRAAx] pointCN g y) :
    Γ ⊢[PRAAx] distanceBounded (ap2 (addF f (negativeF g)) k (addData x (negativeData y)))
      (qsub (ap2 f k x) (ap2 g k y)) (num 6) (unit k) := by
  have first := add_sample_error f (negativeF g) x (negativeData y) k hf (negative_fast g y hg)
  have second := negative_sample_error g y k hg
  have trivialDistance := distance_refl_zero (Γ := Γ) (ap2 f k x) (unit k) (unit_positive k)
  have joined := GaussianNameArithmetic.sum_distance
    (ap2 f k x) (ap2 f k x) (ap2 (negativeF g) k (negativeData y)) (qsub qzero (ap2 g k y))
    zero three (unit k) (unit_positive k) trivialDistance second
  have endpoint : Γ ⊢[PRAAx] qadd (ap2 f k x) (qsub qzero (ap2 g k y)) ≐ qsub (ap2 f k x) (ap2 g k y) :=
    qadd_congr (.eqRefl _) (qzero_add _ (qnegative_canonical _))
  have hRad : Γ ⊢[PRAAx] three + (zero + three) ≐ num 6 := by
    unfold three; ipra_ring
  exact distance_congr (.eqRefl _) endpoint hRad (.eqRefl _)
    (distance_triangle_same _ _ _ _ _ _ (unit_positive k) first joined)

/-- Compare two `constParamF` names whose rational parameters are provably equal. -/
theorem constant_eq_cross {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] crossEquivalent constParamF constParamF a b :=
  cross_data_congr constParamF constParamF a a a b (.eqRefl a) h
    (cross_refl constParamF a (constant_parameter_regular a))

/-- Compare the parameter sampler at `GaussianRationalSyntheticDivision.qone` with `oneF`. -/
theorem constant_one_cross_synth (x : PTm n) :
    Γ ⊢[PRAAx] crossEquivalent constParamF oneF GaussianRationalSyntheticDivision.qone x :=
  constant_one_cross x

/-- Lift rational `qadd` on parameters into name addition of `constParamF` names. -/
theorem constant_add_cross (a b : PTm n) :
    Γ ⊢[PRAAx] crossEquivalent (addF constParamF constParamF) constParamF (addData a b) (qadd a b) := by
  apply equivalent_of_envelope _ _ _ _ three
    (add_fast _ _ _ _ (constant_parameter_regular a) (constant_parameter_regular b))
    (constant_parameter_regular _)
  ipra_enter using [GaussianNameArithmetic.subst_addData,
    GaussianRationalHorner.subst_qadd, three, two, one]
  exact distance_congr (.eqRefl _)
    ((qadd_congr (constant_parameter_at _ _) (constant_parameter_at _ _)).eqTrans
      (constant_parameter_at _ _).eqSymm)
    (.eqRefl _) (.eqRefl _)
    (add_sample_error _ _ _ _ (var 0) (constant_parameter_regular _) (constant_parameter_regular _))

/-- Lift rational `qmul` on parameters into name multiplication of `constParamF` names. -/
theorem constant_mul_cross (a b : PTm n) :
    Γ ⊢[PRAAx] crossEquivalent (multiplyF constParamF constParamF) constParamF
      (multiplyData constParamF constParamF a b) (qmul a b) := by
  apply equivalent_of_envelope _ _ _ _ (multiplyModulus constParamF constParamF a b + one)
    (multiply_fast _ _ _ _ (constant_parameter_regular a) (constant_parameter_regular b))
    (constant_parameter_regular _)
  ipra_enter using [GaussianNameArithmetic.subst_multiplyData,
    GaussianNameArithmetic.subst_multiplyModulus,
    GaussianRationalHorner.subst_qmul, two, one]
  exact distance_congr (.eqRefl _)
    ((qmul_congr (constant_parameter_at _ _) (constant_parameter_at _ _)).eqTrans
      (constant_parameter_at _ _).eqSymm)
    (.eqRefl _) (.eqRefl _)
    (multiply_sample_error _ _ _ _ (var 0) (constant_parameter_regular _) (constant_parameter_regular _))

/-- Lift rational `qnegative` on parameters into name negation of `constParamF` names. -/
theorem constant_neg_cross (a : PTm n) :
    Γ ⊢[PRAAx] crossEquivalent (negativeF constParamF) constParamF (negativeData a) (qnegative a) := by
  apply equivalent_of_envelope _ _ _ _ three
    (negative_fast _ _ (constant_parameter_regular a))
    (constant_parameter_regular _)
  ipra_enter using [GaussianNameRingLaws.subst_negativeData,
    GaussianRationalMetric.subst_qnegative, three, two, one]
  exact distance_congr (.eqRefl _)
    (((qsub_congr (.eqRefl _) (constant_parameter_at _ _)).eqTrans
      (qsub_zero_eq_qnegative _)).eqTrans (constant_parameter_at _ _).eqSymm)
    (.eqRefl _) (.eqRefl _)
    (negative_sample_error _ _ (var 0) (constant_parameter_regular _))

/-- Lift rational `qsub` on parameters into name difference of `constParamF` names. -/
theorem constant_sub_cross (a b : PTm n) :
    Γ ⊢[PRAAx] crossEquivalent (addF constParamF (negativeF constParamF)) constParamF
      (addData a (negativeData b)) (qsub a b) :=
  cross_trans _ _ _ _ _ _
    (add_cross (cross_refl constParamF a (constant_parameter_regular a)) (constant_neg_cross b))
    (constant_add_cross a (qnegative b))

/-! ### Quotient Commutative Ring `NameQ Γ` (Zero `@[simp]`) -/

/-- A regular Gaussian name under context `Γ`. -/
structure RegName (Γ : List (Fm PTm n)) where
  fn : PR 2
  data : PTm n
  reg : Γ ⊢[PRAAx] pointCN fn data

/-- Cross-equivalence on regular Gaussian names is an equivalence relation. -/
def nameSetoid (Γ : List (Fm PTm n)) : Setoid (RegName Γ) where
  r a b := Γ ⊢[PRAAx] crossEquivalent a.fn b.fn a.data b.data
  iseqv :=
    ⟨fun a => cross_refl a.fn a.data a.reg,
     fun h => cross_symm _ _ _ _ h,
     fun h₁ h₂ => cross_trans _ _ _ _ _ _ h₁ h₂⟩

/-- Regular Gaussian names modulo cross-equivalence form a commutative ring. -/
def NameQ (Γ : List (Fm PTm n)) : Type := Quotient (nameSetoid Γ)

namespace NameQ

/-- Project a regular name into `NameQ Γ`. -/
def mk (Γ : List (Fm PTm n)) (f : PR 2) (x : PTm n) (reg : Γ ⊢[PRAAx] pointCN f x) : NameQ Γ :=
  Quotient.mk (nameSetoid Γ) ⟨f, x, reg⟩

theorem sound {a b : RegName Γ}
    (h : Γ ⊢[PRAAx] crossEquivalent a.fn b.fn a.data b.data) :
    (Quotient.mk (nameSetoid Γ) a : NameQ Γ) = Quotient.mk (nameSetoid Γ) b :=
  Quotient.sound h

theorem exact {a b : RegName Γ}
    (h : (Quotient.mk (nameSetoid Γ) a : NameQ Γ) = Quotient.mk (nameSetoid Γ) b) :
    Γ ⊢[PRAAx] crossEquivalent a.fn b.fn a.data b.data :=
  Quotient.exact h

theorem sound_mk {f g : PR 2} {x y : PTm n}
    {hf : Γ ⊢[PRAAx] pointCN f x} {hg : Γ ⊢[PRAAx] pointCN g y}
    (h : Γ ⊢[PRAAx] crossEquivalent f g x y) :
    mk Γ f x hf = mk Γ g y hg :=
  @Quotient.sound (RegName Γ) (nameSetoid Γ) ⟨f, x, hf⟩ ⟨g, y, hg⟩ h

theorem exact_mk {f g : PR 2} {x y : PTm n}
    {hf : Γ ⊢[PRAAx] pointCN f x} {hg : Γ ⊢[PRAAx] pointCN g y}
    (h : mk Γ f x hf = mk Γ g y hg) :
    Γ ⊢[PRAAx] crossEquivalent f g x y :=
  @Quotient.exact (RegName Γ) (nameSetoid Γ) ⟨f, x, hf⟩ ⟨g, y, hg⟩ h

@[elab_as_elim]
theorem ind {motive : NameQ Γ → Prop}
    (h : ∀ (f : PR 2) (x : PTm n) (reg : Γ ⊢[PRAAx] pointCN f x), motive (mk Γ f x reg))
    (q : NameQ Γ) : motive q :=
  Quotient.ind (fun a => h a.fn a.data a.reg) q

instance : Zero (NameQ Γ) := ⟨mk Γ zeroF zero (zero_fast zero)⟩
instance : One (NameQ Γ) := ⟨mk Γ oneF zero (one_fast zero)⟩

instance : Add (NameQ Γ) :=
  ⟨Quotient.map₂ (fun a b => ⟨addF a.fn b.fn, addData a.data b.data, add_fast _ _ _ _ a.reg b.reg⟩)
    (fun _ _ h₁ _ _ h₂ => add_cross h₁ h₂)⟩

instance : Mul (NameQ Γ) :=
  ⟨Quotient.map₂ (fun a b =>
      ⟨multiplyF a.fn b.fn, multiplyData a.fn b.fn a.data b.data, multiply_fast _ _ _ _ a.reg b.reg⟩)
    (fun _ _ h₁ _ _ h₂ => multiply_cross h₁ h₂)⟩

instance : Neg (NameQ Γ) :=
  ⟨Quotient.map (fun a => ⟨negativeF a.fn, negativeData a.data, negative_fast _ _ a.reg⟩)
    (fun _ _ h => negative_cross h)⟩

instance : Sub (NameQ Γ) := ⟨fun a b => a + -b⟩

instance instCommRing : CommRing (NameQ Γ) where
  add_assoc a b c := by
    induction a using NameQ.ind with | h f x hf =>
    induction b using NameQ.ind with | h g y hg =>
    induction c using NameQ.ind with | h k z hk =>
    exact sound_mk (add_associative f g k x y z hf hg hk)
  zero_add a := by
    induction a using NameQ.ind with | h f x hf =>
    exact sound_mk (add_zero_left_any hf)
  add_zero a := by
    induction a using NameQ.ind with | h f x hf =>
    exact sound_mk (add_zero_any hf)
  add_comm a b := by
    induction a using NameQ.ind with | h f x hf =>
    induction b using NameQ.ind with | h g y hg =>
    exact sound_mk (add_commutative f g x y hf hg)
  neg_add_cancel a := by
    induction a using NameQ.ind with | h f x hf =>
    exact sound_mk (neg_add_zero_any hf)
  mul_assoc a b c := by
    induction a using NameQ.ind with | h f x hf =>
    induction b using NameQ.ind with | h g y hg =>
    induction c using NameQ.ind with | h k z hk =>
    exact sound_mk (multiply_associative f g k x y z hf hg hk)
  one_mul a := by
    induction a using NameQ.ind with | h f x hf =>
    exact sound_mk (multiply_one_left_any hf)
  mul_one a := by
    induction a using NameQ.ind with | h f x hf =>
    exact sound_mk (multiply_one_any hf)
  zero_mul a := by
    induction a using NameQ.ind with | h f x hf =>
    exact sound_mk (multiply_zero_left f zero x zero)
  mul_zero a := by
    induction a using NameQ.ind with | h f x hf =>
    exact sound_mk (multiply_zero_right f x zero zero)
  left_distrib a b c := by
    induction a using NameQ.ind with | h f x hf =>
    induction b using NameQ.ind with | h g y hg =>
    induction c using NameQ.ind with | h k z hk =>
    exact sound_mk (distributive f g k x y z hf hg hk)
  right_distrib a b c := by
    induction a using NameQ.ind with | h f x hf =>
    induction b using NameQ.ind with | h g y hg =>
    induction c using NameQ.ind with | h k z hk =>
    exact sound_mk (right_distributive f g k x y z hf hg hk)
  mul_comm a b := by
    induction a using NameQ.ind with | h f x hf =>
    induction b using NameQ.ind with | h g y hg =>
    exact sound_mk (multiply_commutative f g x y hf hg)
  sub_eq_add_neg _ _ := rfl
  nsmul := nsmulRec
  zsmul := zsmulRec
  npow := npowRec

theorem mk_zero (x : PTm n) (hx : Γ ⊢[PRAAx] pointCN zeroF x) :
    mk Γ zeroF x hx = 0 :=
  sound_mk (zero_name_cross x zero)

theorem mk_one (x : PTm n) (hx : Γ ⊢[PRAAx] pointCN oneF x) :
    mk Γ oneF x hx = 1 :=
  sound_mk (one_name_cross x zero)

theorem mk_data_congr (f : PR 2) (x y : PTm n)
    (hx : Γ ⊢[PRAAx] pointCN f x) (hy : Γ ⊢[PRAAx] pointCN f y)
    (he : Γ ⊢[PRAAx] x ≐ y) :
    mk Γ f x hx = mk Γ f y hy :=
  sound_mk (cross_data_congr f f y x y y he.eqSymm (.eqRefl y) (cross_refl f y hy))

theorem mk_add_eval (f g : PR 2) (x y : PTm n)
    (hf : Γ ⊢[PRAAx] pointCN f x) (hg : Γ ⊢[PRAAx] pointCN g y)
    (h : Γ ⊢[PRAAx] pointCN (addF f g) (addData x y))
    {u v : NameQ Γ} (hu : mk Γ f x hf = u) (hv : mk Γ g y hg = v) :
    mk Γ (addF f g) (addData x y) h = u + v :=
  hu ▸ hv ▸ rfl

theorem mk_mul_eval (f g : PR 2) (x y : PTm n)
    (hf : Γ ⊢[PRAAx] pointCN f x) (hg : Γ ⊢[PRAAx] pointCN g y)
    (h : Γ ⊢[PRAAx] pointCN (multiplyF f g) (multiplyData f g x y))
    {u v : NameQ Γ} (hu : mk Γ f x hf = u) (hv : mk Γ g y hg = v) :
    mk Γ (multiplyF f g) (multiplyData f g x y) h = u * v :=
  hu ▸ hv ▸ rfl

theorem mk_neg_eval (f : PR 2) (x : PTm n)
    (hf : Γ ⊢[PRAAx] pointCN f x)
    (h : Γ ⊢[PRAAx] pointCN (negativeF f) (negativeData x))
    {u : NameQ Γ} (hu : mk Γ f x hf = u) :
    mk Γ (negativeF f) (negativeData x) h = -u :=
  hu ▸ rfl

theorem mk_diff_eval (f g : PR 2) (x y : PTm n)
    (hf : Γ ⊢[PRAAx] pointCN f x) (hg : Γ ⊢[PRAAx] pointCN g y)
    (h : Γ ⊢[PRAAx] pointCN (addF f (negativeF g)) (addData x (negativeData y)))
    {u v : NameQ Γ} (hu : mk Γ f x hf = u) (hv : mk Γ g y hg = v) :
    mk Γ (addF f (negativeF g)) (addData x (negativeData y)) h = u - v :=
  hu ▸ hv ▸ rfl

theorem mk_const_zero (hx : Γ ⊢[PRAAx] pointCN constParamF (qzero : PTm n)) :
    mk Γ constParamF qzero hx = 0 :=
  sound_mk (constant_zero_cross zero)

theorem mk_const_one_recip
    (hx : Γ ⊢[PRAAx] pointCN constParamF (GaussianRationalReciprocal.qone : PTm n)) :
    mk Γ constParamF GaussianRationalReciprocal.qone hx = 1 :=
  sound_mk (constant_one_cross zero)

theorem mk_const_one_synth
    (hx : Γ ⊢[PRAAx] pointCN constParamF (GaussianRationalSyntheticDivision.qone : PTm n)) :
    mk Γ constParamF GaussianRationalSyntheticDivision.qone hx = 1 :=
  sound_mk (constant_one_cross_synth zero)

theorem mk_const_add_eval (a b : PTm n)
    (hc : Γ ⊢[PRAAx] pointCN constParamF (qadd a b))
    {u v : NameQ Γ}
    (ha : mk Γ constParamF a (constant_parameter_regular a) = u)
    (hb : mk Γ constParamF b (constant_parameter_regular b) = v) :
    mk Γ constParamF (qadd a b) hc = u + v := by
  have h1 : mk Γ constParamF (qadd a b) hc =
      mk Γ (addF constParamF constParamF) (addData a b)
        (add_fast _ _ _ _ (constant_parameter_regular a) (constant_parameter_regular b)) :=
    sound_mk (cross_symm _ _ _ _ (constant_add_cross a b))
  exact h1.trans (mk_add_eval constParamF constParamF a b _ _ _ ha hb)

theorem mk_const_mul_eval (a b : PTm n)
    (hc : Γ ⊢[PRAAx] pointCN constParamF (qmul a b))
    {u v : NameQ Γ}
    (ha : mk Γ constParamF a (constant_parameter_regular a) = u)
    (hb : mk Γ constParamF b (constant_parameter_regular b) = v) :
    mk Γ constParamF (qmul a b) hc = u * v := by
  have h1 : mk Γ constParamF (qmul a b) hc =
      mk Γ (multiplyF constParamF constParamF) (multiplyData constParamF constParamF a b)
        (multiply_fast _ _ _ _ (constant_parameter_regular a) (constant_parameter_regular b)) :=
    sound_mk (cross_symm _ _ _ _ (constant_mul_cross a b))
  exact h1.trans (mk_mul_eval constParamF constParamF a b _ _ _ ha hb)

theorem mk_const_neg_eval (a : PTm n)
    (hc : Γ ⊢[PRAAx] pointCN constParamF (qnegative a))
    {u : NameQ Γ}
    (ha : mk Γ constParamF a (constant_parameter_regular a) = u) :
    mk Γ constParamF (qnegative a) hc = -u := by
  have h1 : mk Γ constParamF (qnegative a) hc =
      mk Γ (negativeF constParamF) (negativeData a)
        (negative_fast _ _ (constant_parameter_regular a)) :=
    sound_mk (cross_symm _ _ _ _ (constant_neg_cross a))
  exact h1.trans (mk_neg_eval constParamF a _ _ ha)

theorem mk_const_sub_eval (a b : PTm n)
    (hc : Γ ⊢[PRAAx] pointCN constParamF (qsub a b))
    {u v : NameQ Γ}
    (ha : mk Γ constParamF a (constant_parameter_regular a) = u)
    (hb : mk Γ constParamF b (constant_parameter_regular b) = v) :
    mk Γ constParamF (qsub a b) hc = u - v := by
  have h1 : mk Γ constParamF (qsub a b) hc =
      mk Γ (addF constParamF (negativeF constParamF)) (addData a (negativeData b))
        (add_fast _ _ _ _ (constant_parameter_regular a)
          (negative_fast _ _ (constant_parameter_regular b))) :=
    sound_mk (cross_symm _ _ _ _ (constant_sub_cross a b))
  exact h1.trans (mk_diff_eval constParamF constParamF a b _ _ _ ha hb)

theorem mk_eq_of_cross (f g : PR 2) (x y : PTm n)
    (hf : Γ ⊢[PRAAx] pointCN f x) (hg : Γ ⊢[PRAAx] pointCN g y)
    (hCross : Γ ⊢[PRAAx] crossEquivalent f g x y)
    {u v : NameQ Γ} (hu : mk Γ f x hf = u) (hv : mk Γ g y hg = v) :
    u = v :=
  hu.symm.trans ((sound_mk hCross).trans hv)

theorem mk_eq_of_const_eq (a b : PTm n) (hEq : Γ ⊢[PRAAx] a ≐ b)
    {u v : NameQ Γ}
    (ha : mk Γ constParamF a (constant_parameter_regular a) = u)
    (hb : mk Γ constParamF b (constant_parameter_regular b) = v) :
    u = v :=
  mk_eq_of_cross constParamF constParamF a b _ _ (constant_eq_cross hEq) ha hb

theorem cross_of_eval (f g : PR 2) (x y : PTm n)
    (hf : Γ ⊢[PRAAx] pointCN f x) (hg : Γ ⊢[PRAAx] pointCN g y)
    {u v : NameQ Γ} (hu : mk Γ f x hf = u) (hv : mk Γ g y hg = v) (heq : u = v) :
    Γ ⊢[PRAAx] crossEquivalent f g x y :=
  exact_mk (hu.trans (heq.trans hv.symm))

end NameQ

end KernelHelpers

/-! ## Section 2: Opaque-Safe MetaM Engine -/

section MetaEngine

open Lean Elab Tactic Meta
open LeanProofs.IPRA.Analysis.GaussianEuclideanDistanceName (shift_pointCN)
open LeanProofs.IPRA.Analysis.GaussianNameEquivalence
  (shift_diagonalEquivalent shift_crossEquivalent diagonal_at cross_at cross_diagonal_at
    point_at point_at_later)
open LeanProofs.IPRA.Analysis.GaussianNameArithmetic
  (addF multiplyF addData multiplyData add_fast multiply_fast add_canonical multiply_canonical)
open LeanProofs.IPRA.Analysis.GaussianNameRingLaws
  (zeroF oneF negativeF negativeData zero_at one_at constant_parameter_at
    constant_parameter_regular zero_name_cross one_name_cross zero_fast one_fast
    constant_zero_cross constant_one_cross negative_fast negative_canonical
    add_sample_error multiply_sample_error negative_sample_error)
open LeanProofs.IPRA.Analysis.GaussianFastValueCut (nameF nameData)
open LeanProofs.IPRA.Analysis.GaussianNameBounds (sample_bound)

private def isDefEqFast (a b : Expr) : MetaM Bool := do
  let a ← instantiateMVars a
  let b ← instantiateMVars b
  if a == b then return true
  withTransparency .reducible (withNewMCtxDepth (isDefEq a b))

private partial def zetaReduceFast (e : Expr) : MetaM Expr := do
  let e ← instantiateMVars e
  match e with
  | .fvar fv =>
    if let some val ← fv.getValue? then zetaReduceFast val else return e
  | .app f a => return mkApp (← zetaReduceFast f) (← zetaReduceFast a)
  | .proj nm idx s => return .proj nm idx (← zetaReduceFast s)
  | .letE _ _ val body _ => zetaReduceFast (body.instantiate1 val)
  | _ => return e

private partial def peelLetE : Expr → Expr
  | .letE _ _ val body _ => peelLetE (body.instantiate1 val)
  | e => e

private partial def natLitVal? : Expr → Option Nat
  | .lit (.natVal k) => some k
  | .const ``Nat.zero _ => some 0
  | .app (.const ``Nat.succ _) k => (natLitVal? k).map (· + 1)
  | e =>
    if e.isAppOfArity ``OfNat.ofNat 3 then natLitVal? e.getAppArgs[1]!
    else if e.isAppOfArity ``Fin.mk 3 then natLitVal? e.getAppArgs[1]!
    else none

private def matchTermFast (a b : Expr) : MetaM Bool := do
  if ← isDefEqFast a b then return true
  let a' ← zetaReduceFast a
  let b' ← zetaReduceFast b
  if a' == b' then return true
  withTransparency .reducible (withNewMCtxDepth (isDefEq a' b'))

private def nonImportedDiffFName : Name :=
  `LeanProofs.IPRA.Analysis.GaussianNamedDifference.nameF
private def nonImportedDiffDataName : Name :=
  `LeanProofs.IPRA.Analysis.GaussianNamedDifference.data
private def nonImportedDiagRateName : Name :=
  `LeanProofs.IPRA.Analysis.GaussianNamedDiagonalRate.diagonalRate
private def nonImportedPointwiseEqName : Name :=
  `LeanProofs.IPRA.Analysis.GaussianNameConjugation.pointwiseEqual

private def prStopSet : NameSet :=
  [ ``LeanProofs.IPRA.Analysis.GaussianNameArithmetic.addF,
    ``LeanProofs.IPRA.Analysis.GaussianNameArithmetic.multiplyF,
    ``LeanProofs.IPRA.Analysis.GaussianNameRingLaws.negativeF,
    ``LeanProofs.IPRA.Analysis.GaussianNameRingLaws.zeroF,
    ``LeanProofs.IPRA.Analysis.GaussianNameRingLaws.oneF,
    ``LeanProofs.IPRA.Analysis.NameTactics.constParamF,
    ``LeanProofs.IPRA.Analysis.GaussianFastValueCut.nameF,
    nonImportedDiffFName,
    ``LeanProofs.IPRA.PTm.toPR,
    ``LeanProofs.ConciseIPRA.PR.comp,
    ``LeanProofs.ConciseIPRA.PR.prec,
    ``LeanProofs.ConciseIPRA.PR.proj,
    ``LeanProofs.ConciseIPRA.PR.zero,
    ``LeanProofs.ConciseIPRA.PR.succ
  ].foldl (·.insert ·) {}

private def dataStopSet : NameSet :=
  [ ``LeanProofs.IPRA.Analysis.GaussianNameArithmetic.addData,
    ``LeanProofs.IPRA.Analysis.GaussianNameArithmetic.multiplyData,
    ``LeanProofs.IPRA.Analysis.GaussianNameRingLaws.negativeData,
    ``LeanProofs.IPRA.Analysis.GaussianFastValueCut.nameData,
    nonImportedDiffDataName,
    ``LeanProofs.IPRA.Analysis.GaussianRationalHorner.qzero,
    ``LeanProofs.IPRA.Analysis.GaussianRationalReciprocal.qone,
    ``LeanProofs.IPRA.Analysis.GaussianRationalSyntheticDivision.qone,
    ``LeanProofs.IPRA.Analysis.GaussianRationalHorner.qadd,
    ``LeanProofs.IPRA.Analysis.GaussianRationalHorner.qmul,
    ``LeanProofs.IPRA.Analysis.GaussianRationalMetric.qsub,
    ``LeanProofs.IPRA.Analysis.GaussianRationalMetric.qnegative,
    ``LeanProofs.IPRA.Analysis.GaussianRationalHorner.ofGaussian,
    ``LeanProofs.IPRA.pairT,
    ``LeanProofs.IPRA.fstT,
    ``LeanProofs.IPRA.sndT,
    ``LeanProofs.IPRA.ap1,
    ``LeanProofs.IPRA.ap2,
    ``LeanProofs.IPRA.ap3,
    ``LeanProofs.IPRA.Analysis.GaussianCoefficientNameBounds.unit,
    ``LeanProofs.IPRA.Analysis.GaussianEuclideanPointDistance.unit,
    ``LeanProofs.ConciseIPRA.PTm.zero,
    ``LeanProofs.ConciseIPRA.PTm.succ,
    ``LeanProofs.IPRA.one,
    ``LeanProofs.IPRA.two,
    ``LeanProofs.IPRA.Analysis.GaussianNameRingLaws.three,
    ``LeanProofs.IPRA.PTm.num,
    ``LeanProofs.ConciseIPRA.Syn.var
  ].foldl (·.insert ·) {}

private def unfoldNonStopStep? (stop : NameSet) (userSet : NameSet) (e : Expr) :
    MetaM (Option Expr) := do
  let e ← instantiateMVars e
  match e with
  | .letE _ _ val body _ => return some (peelLetE (body.instantiate1 val))
  | .fvar fv => return ← fv.getValue?
  | _ =>
    if let some c := e.getAppFn.constName? then
      if stop.contains c && !userSet.contains c then
        return none
      let env ← getEnv
      if let some (.defnInfo d) := env.find? c then
        let ok := match d.hints with | .opaque => false | _ => true
        if d.all.length == 1 && ok then
          if let some u ← Meta.unfoldDefinition? e then
            return some (peelLetE u)
    return none

private partial def peelToHeadWith (stop : NameSet) (userSet : NameSet) (allowDef : Bool)
    (e : Expr) (fuel : Nat := 4) : MetaM Expr := do
  let e ← instantiateMVars e
  let eW ← withTransparency .reducible (whnfCore e)
  if eW != e then
    return ← peelToHeadWith stop userSet allowDef eW fuel
  if let some c := e.getAppFn.constName? then
    if userSet.contains c then
      if let some u ← unfoldNonStopStep? {} userSet e then
        return ← peelToHeadWith stop userSet allowDef u (fuel - 1)
    if stop.contains c then return e
  if fuel == 0 then return e
  if e.isLet || e.isFVar then
    if let some u ← unfoldNonStopStep? stop userSet e then
      return ← peelToHeadWith stop userSet allowDef u (fuel - 1)
  if allowDef then
    if let some u ← unfoldNonStopStep? stop userSet e then
      return ← peelToHeadWith stop userSet allowDef u (fuel - 1)
  return e

private def matchTermWithUser (userSet : NameSet) (a b : Expr) : MetaM Bool := do
  if ← matchTermFast a b then return true
  if userSet.isEmpty then return false
  let a' ← peelToHeadWith dataStopSet userSet false a 2
  let b' ← peelToHeadWith dataStopSet userSet false b 2
  matchTermFast a' b'

private def isVarOneFin2? (e : Expr) : MetaM Bool := do
  let eW ← withTransparency .reducible (whnfCore (← instantiateMVars e))
  if eW.isAppOfArity ``LeanProofs.ConciseIPRA.Syn.var 4 then
    let args := eW.getAppArgs
    if natLitVal? args[2]! == some 2 && natLitVal? args[3]! == some 1 then
      return true
  if eW.isAppOfArity ``LeanProofs.ConciseIPRA.PTm.var 2 then
    let args := eW.getAppArgs
    if natLitVal? args[0]! == some 2 && natLitVal? args[1]! == some 1 then
      return true
  return false

private partial def isConstParamF (userSet : NameSet) (f : Expr) (fuel : Nat := 2) : MetaM Bool := do
  let f ← instantiateMVars f
  if f.isConstOf ``LeanProofs.IPRA.Analysis.NameTactics.constParamF then
    return true
  if f.isAppOfArity ``LeanProofs.IPRA.PTm.toPR 2 then
    let args := f.getAppArgs
    if natLitVal? args[0]! == some 2 then
      if ← isVarOneFin2? args[1]! then return true
    return false
  if fuel == 0 then return false
  match f with
  | .const c _ =>
    if prStopSet.contains c && !userSet.contains c then return false
    let env ← getEnv
    if let some (.defnInfo d) := env.find? c then
      let ok := match d.hints with | .opaque => false | _ => true
      if d.all.length == 1 && ok then
        let v := peelLetE d.value
        if v.isConst || v.isAppOfArity ``LeanProofs.IPRA.PTm.toPR 2 then
          return ← isConstParamF userSet v (fuel - 1)
    return false
  | .fvar fv =>
    if let some val ← fv.getValue? then
      return ← isConstParamF userSet val (fuel - 1)
    return false
  | .letE _ _ val body _ =>
    return ← isConstParamF userSet (body.instantiate1 val) (fuel - 1)
  | _ => return false

private partial def matchPRFast (a b : Expr) (fuel : Nat := 3) : MetaM Bool := do
  if ← isDefEqFast a b then return true
  if fuel == 0 then return false
  let a' ← peelToHeadWith prStopSet {} false a 2
  let b' ← peelToHeadWith prStopSet {} false b 2
  if ← isDefEqFast a' b' then return true
  if a'.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianNameArithmetic.addF 2 &&
     b'.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianNameArithmetic.addF 2 then
    let aa := a'.getAppArgs; let ba := b'.getAppArgs
    return (← matchPRFast aa[0]! ba[0]! (fuel - 1)) &&
           (← matchPRFast aa[1]! ba[1]! (fuel - 1))
  if a'.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianNameArithmetic.multiplyF 2 &&
     b'.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianNameArithmetic.multiplyF 2 then
    let aa := a'.getAppArgs; let ba := b'.getAppArgs
    return (← matchPRFast aa[0]! ba[0]! (fuel - 1)) &&
           (← matchPRFast aa[1]! ba[1]! (fuel - 1))
  if a'.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianNameRingLaws.negativeF 1 &&
     b'.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianNameRingLaws.negativeF 1 then
    return ← matchPRFast a'.getAppArgs[0]! b'.getAppArgs[0]! (fuel - 1)
  if a'.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianFastValueCut.nameF 1 &&
     b'.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianFastValueCut.nameF 1 then
    return ← matchPRFast a'.getAppArgs[0]! b'.getAppArgs[0]! (fuel - 1)
  if a'.isAppOfArity nonImportedDiffFName 2 &&
     b'.isAppOfArity nonImportedDiffFName 2 then
    let aa := a'.getAppArgs; let ba := b'.getAppArgs
    return (← matchPRFast aa[0]! ba[0]! (fuel - 1)) &&
           (← matchPRFast aa[1]! ba[1]! (fuel - 1))
  if (← isConstParamF {} a') && (← isConstParamF {} b') then
    return true
  return false

private partial def matchVarZero (e : Expr) : MetaM Bool := do
  let eW ← withTransparency .reducible (whnfCore (← instantiateMVars e))
  if eW.isAppOfArity ``LeanProofs.ConciseIPRA.Syn.var 4 then
    return natLitVal? eW.getAppArgs[3]! == some 0
  if eW.isAppOfArity ``LeanProofs.ConciseIPRA.PTm.var 2 then
    return natLitVal? eW.getAppArgs[1]! == some 0
  return false

private def matchShiftOf? (e : Expr) : MetaM (Option Expr) := do
  let eW ← withTransparency .reducible (whnfCore (← instantiateMVars e))
  if eW.isAppOfArity ``LeanProofs.ConciseIPRA.Syn.shift 3 then
    return some eW.getAppArgs[2]!
  return none

private def matchAp2? (e : Expr) : Option (Expr × Expr × Expr) :=
  if e.isAppOfArity ``LeanProofs.IPRA.ap2 4 then
    let a := e.getAppArgs; some (a[1]!, a[2]!, a[3]!)
  else none

private def matchUnit? (e : Expr) : Option Expr :=
  if e.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianCoefficientNameBounds.unit 2 ||
     e.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianEuclideanPointDistance.unit 2 then
    some e.getAppArgs[1]!
  else none

private def matchQAdd? (e : Expr) : Option (Expr × Expr) :=
  if e.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianRationalHorner.qadd 3 then
    let a := e.getAppArgs; some (a[1]!, a[2]!)
  else none

private def matchQMul? (e : Expr) : Option (Expr × Expr) :=
  if e.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianRationalHorner.qmul 3 then
    let a := e.getAppArgs; some (a[1]!, a[2]!)
  else none

private def matchQSub? (e : Expr) : Option (Expr × Expr) :=
  if e.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianRationalMetric.qsub 3 then
    let a := e.getAppArgs; some (a[1]!, a[2]!)
  else none

private def matchQNeg? (e : Expr) : Option Expr :=
  if e.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianRationalMetric.qnegative 2 then
    some e.getAppArgs[1]!
  else none

private def matchQZero? (e : Expr) : Bool :=
  e.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianRationalHorner.qzero 1

private inductive QOneKind where
  | recip | synth
  deriving BEq

private def matchQOne? (e : Expr) : Option QOneKind :=
  if e.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianRationalReciprocal.qone 1 then
    some .recip
  else if e.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianRationalSyntheticDivision.qone 1 then
    some .synth
  else none

/-! ### Formula Matching & Peeling -/

private def matchPointCN? (φ : Expr) : Option (Expr × Expr) :=
  if φ.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianEuclideanDistanceName.pointCN 3 then
    let a := φ.getAppArgs; some (a[1]!, a[2]!)
  else none

private def matchCross? (φ : Expr) : Option (Expr × Expr × Expr × Expr) :=
  if φ.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianNameEquivalence.crossEquivalent 5 then
    let a := φ.getAppArgs; some (a[1]!, a[2]!, a[3]!, a[4]!)
  else none

private def matchDiag? (φ : Expr) : Option (Expr × Expr × Expr × Expr) :=
  if φ.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianNameEquivalence.diagonalEquivalent 5 then
    let a := φ.getAppArgs; some (a[1]!, a[2]!, a[3]!, a[4]!)
  else none

private def matchInput? (φ : Expr) : Option (Expr × Expr × Expr × Expr) :=
  if φ.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianNameArithmetic.input 5 then
    let a := φ.getAppArgs; some (a[1]!, a[2]!, a[3]!, a[4]!)
  else none

private def matchTripleInput? (φ : Expr) : Option (Expr × Expr × Expr × Expr × Expr × Expr) :=
  if φ.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianNameRingLaws.tripleInput 7 then
    let a := φ.getAppArgs; some (a[1]!, a[2]!, a[3]!, a[4]!, a[5]!, a[6]!)
  else none

private def matchRegular? (φ : Expr) : Option (Expr × Expr × Expr) :=
  if φ.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianFastValueCut.regular 4 then
    let a := φ.getAppArgs; some (a[1]!, a[2]!, a[3]!)
  else none

private def matchRawDiagonal? (φ : Expr) : Option (Expr × Expr × Expr × Expr × Expr) :=
  if φ.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianValueNormalizerExtensionality.rawDiagonal 6 ||
     φ.isAppOfArity nonImportedDiagRateName 6 then
    let a := φ.getAppArgs; some (a[1]!, a[2]!, a[3]!, a[4]!, a[5]!)
  else none

private def matchPointwiseEqual? (φ : Expr) : Option (Expr × Expr × Expr × Expr) :=
  if φ.isAppOfArity nonImportedPointwiseEqName 5 then
    let a := φ.getAppArgs; some (a[1]!, a[2]!, a[3]!, a[4]!)
  else none

private def matchDistanceBounded? (φ : Expr) : Option (Expr × Expr × Expr × Expr) :=
  if φ.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianRationalMetric.distanceBounded 5 then
    let a := φ.getAppArgs; some (a[1]!, a[2]!, a[3]!, a[4]!)
  else none

private def matchBounded? (φ : Expr) : Option (Expr × Expr × Expr) :=
  if φ.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianRationalMetric.bounded 4 then
    let a := φ.getAppArgs; some (a[1]!, a[2]!, a[3]!)
  else none

private def matchCanonical? (φ : Expr) : Option Expr :=
  if φ.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianRationalHorner.canonical 2 then
    some φ.getAppArgs[1]!
  else none

private def matchFmEq? (φ : Expr) : Option (Expr × Expr) :=
  if φ.isAppOfArity ``LeanProofs.ConciseIPRA.Fm.eq 4 then
    let a := φ.getAppArgs; some (a[2]!, a[3]!)
  else none

private def matchLe? (φ : Expr) : Option (Expr × Expr) :=
  if φ.isAppOfArity ``LeanProofs.IPRA.le 3 then
    let a := φ.getAppArgs; some (a[1]!, a[2]!)
  else none

private def isKnownFormulaHead (φ : Expr) : Bool :=
  (matchPointCN? φ).isSome || (matchCross? φ).isSome || (matchDiag? φ).isSome ||
  (matchInput? φ).isSome || (matchTripleInput? φ).isSome ||
  (matchRegular? φ).isSome || (matchRawDiagonal? φ).isSome ||
  (matchPointwiseEqual? φ).isSome || (matchDistanceBounded? φ).isSome ||
  (matchBounded? φ).isSome || (matchCanonical? φ).isSome ||
  (matchFmEq? φ).isSome || (matchLe? φ).isSome

private def isFormulaConnective (φ : Expr) : Bool :=
  φ.isAppOfArity ``LeanProofs.ConciseIPRA.Fm.and 4 ||
  φ.isAppOfArity ``LeanProofs.ConciseIPRA.Fm.imp 4 ||
  φ.isAppOfArity ``LeanProofs.ConciseIPRA.Fm.or 4 ||
  φ.isAppOfArity ``LeanProofs.ConciseIPRA.Fm.all 3 ||
  φ.isAppOfArity ``LeanProofs.ConciseIPRA.Fm.ex 3 ||
  φ.isAppOfArity ``LeanProofs.ConciseIPRA.Fm.bot 2 ||
  φ.isAppOfArity ``LeanProofs.IPRA.neg 3

private partial def peelKnownFormula? (φ : Expr) (userSet : NameSet := {})
    (fuel : Nat := 4) : MetaM (Option Expr) := do
  let cur ← instantiateMVars φ
  if isKnownFormulaHead cur then return some cur
  if fuel == 0 || isFormulaConnective cur then return none
  let curW ← withTransparency .reducible (whnfCore cur)
  if curW != cur then
    return ← peelKnownFormula? curW userSet (fuel - 1)
  if cur.isLet || cur.isFVar then
    if let some u ← unfoldNonStopStep? {} userSet cur then
      return ← peelKnownFormula? u userSet (fuel - 1)
    return none
  if let some c := cur.getAppFn.constName? then
    let env ← getEnv
    if let some (.defnInfo d) := env.find? c then
      let ok := match d.hints with | .opaque => false | _ => true
      if d.all.length == 1 && ok then
        if let some u ← Meta.unfoldDefinition? cur then
          return ← peelKnownFormula? (peelLetE u) userSet (fuel - 1)
  return none

private def peelGoalFormula (φ : Expr) (userSet : NameSet) : MetaM Expr := do
  let cur ← instantiateMVars φ
  if isKnownFormulaHead cur || isFormulaConnective cur then return cur
  return (← peelKnownFormula? cur userSet 4).getD cur

/-! ### Sequent, Shift, and Local Context Harvesting -/

private def parsePrfExpr? (ty : Expr) : MetaM (Option (Expr × Expr × Expr)) := do
  let tyW ← instantiateMVars (← withTransparency .reducible (whnf ty))
  match tyW.getAppFn.constName?, tyW.getAppArgs with
  | some ``LeanProofs.ConciseIPRA.Prf, #[_, _, ax, n, Γ, φ] =>
    if ← withNewMCtxDepth (isDefEq ax (mkConst ``LeanProofs.ConciseIPRA.PRAAx)) then
      return some (n, Γ, ← instantiateMVars φ)
    return none
  | _, _ => return none

private def parsePrfGoal (goal : MVarId) : MetaM (Expr × Expr × Expr) :=
  goal.withContext do
    let ty ← instantiateMVars (← withTransparency .reducible (whnf (← goal.getType)))
    match ty.getAppFn.constName?, ty.getAppArgs with
    | some ``LeanProofs.ConciseIPRA.Prf, #[_, _, ax, n, Γ, φ] =>
      unless ← withNewMCtxDepth (isDefEq ax (mkConst ``LeanProofs.ConciseIPRA.PRAAx)) do
        throwError "expected a `PRAAx` derivation goal, got theory `{ax}`"
      return (n, Γ, ← instantiateMVars φ)
    | _, _ => throwError "expected a `Prf` goal, got `{ty}`"

private def mkPrfTy (n Γ φ : Expr) : MetaM Expr :=
  mkAppOptM ``LeanProofs.ConciseIPRA.Prf
    #[some (mkConst ``LeanProofs.ConciseIPRA.PTm), none, some (mkConst ``LeanProofs.ConciseIPRA.PRAAx),
      some n, some Γ, some φ]

private def mkFmEqTy (n lhs rhs : Expr) : MetaM Expr :=
  mkAppOptM ``LeanProofs.ConciseIPRA.Fm.eq
    #[some (mkConst ``LeanProofs.ConciseIPRA.PTm), some n, some lhs, some rhs]

private def mkPointCNExpr (n f x : Expr) : Expr :=
  mkAppN (mkConst ``LeanProofs.IPRA.Analysis.GaussianEuclideanDistanceName.pointCN) #[n, f, x]

private def mkCrossExpr (n f g x y : Expr) : Expr :=
  mkAppN (mkConst ``LeanProofs.IPRA.Analysis.GaussianNameEquivalence.crossEquivalent) #[n, f, g, x, y]

private def mkDiagExpr (n f g x y : Expr) : Expr :=
  mkAppN (mkConst ``LeanProofs.IPRA.Analysis.GaussianNameEquivalence.diagonalEquivalent) #[n, f, g, x, y]

private def userLsToSet (ls : Array (TSyntax ``Lean.Parser.Tactic.simpLemma)) : MetaM NameSet := do
  let mut s : NameSet := {}
  for stx in ls do
    match stx with
    | `(Lean.Parser.Tactic.simpLemma| $id:ident) =>
      try
        let c ← resolveGlobalConstNoOverload id
        s := s.insert c
      catch _ =>
        s := s.insert id.getId
    | _ => pure ()
  return s

private partial def weakenSuffix? (e Γ' curΓ : Expr) (fuel : Nat := 12) :
    MetaM (Option Expr) := do
  if ← isDefEqFast Γ' curΓ then
    return some e
  if fuel == 0 then return none
  let ΓW ← withTransparency .reducible (whnf curΓ)
  if ΓW.isAppOfArity ``List.cons 3 then
    let args := ΓW.getAppArgs
    let ψ := args[1]!
    let tl := args[2]!
    if let some inner ← weakenSuffix? e Γ' tl (fuel - 1) then
      return some (← mkAppM ``nt_wk #[ψ, inner])
  return none

private partial def unwrapShiftPrefix? (curΓ : Expr) (fuel : Nat := 10) :
    MetaM (Option (Expr × Array Expr)) := do
  let ΓW ← withTransparency .reducible (whnf curΓ)
  if ΓW.isAppOfArity ``List.map 4 then
    let args := ΓW.getAppArgs
    let fn := args[2]!
    if fn.isAppOfArity ``LeanProofs.ConciseIPRA.Fm.shift 2 then
      return some (args[3]!, #[])
  if fuel > 0 && ΓW.isAppOfArity ``List.cons 3 then
    let args := ΓW.getAppArgs
    let ψ := args[1]!
    let tl := args[2]!
    if let some (base, ps) ← unwrapShiftPrefix? tl (fuel - 1) then
      return some (base, ps.push ψ)
  return none

private def tryShiftProofTo? (e : Expr) (n' Γ' φ' n Γ : Expr) : MetaM (Option Expr) := do
  if let some (baseΓ, wkPs) ← unwrapShiftPrefix? Γ then
    let nSucc ← mkAppM ``Nat.succ #[n']
    if ← isDefEqFast nSucc n then
      if let some basePf ← weakenSuffix? e Γ' baseΓ then
        let shifted? : Option Expr ←
          if let some (f, x) := matchPointCN? φ' then
            pure (some (← mkAppOptM ``shift_pointCN #[some n', some baseΓ, some f, some x, some basePf]))
          else if let some (f, g, x, y) := matchCross? φ' then
            pure (some (← mkAppOptM ``shift_crossEquivalent #[some n', some baseΓ, some f, some g, some x, some y, some basePf]))
          else if let some (f, g, x, y) := matchDiag? φ' then
            pure (some (← mkAppOptM ``shift_diagonalEquivalent #[some n', some baseΓ, some f, some g, some x, some y, some basePf]))
          else pure none
        if let some sp := shifted? then
          let mut cur := sp
          for ψ in wkPs.reverse do
            cur ← mkAppM ``nt_wk #[ψ, cur]
          return some cur
  return none

private def collectHypProofs? (e : Expr) (n Γ : Expr) : MetaM (Option Expr) := do
  let ty ← instantiateMVars (← inferType e)
  let some (n', Γ', φ) ← parsePrfExpr? ty | return none
  if ← isDefEqFast n' n then
    if let some res ← weakenSuffix? e Γ' Γ then
      return some res
    if Γ'.isAppOfArity ``List.nil 1 then
      return some (← mkAppOptM ``nt_wk_nil #[some n, some φ, some Γ, some e])
    return none
  tryShiftProofTo? e n' Γ' φ n Γ

private def elabPrfTerm (label : MessageData) (stx : Term) (n Γ : Expr) : TacticM (Expr × Expr) := do
  let fmTy ← mkAppOptM ``LeanProofs.ConciseIPRA.Fm #[some (mkConst ``LeanProofs.ConciseIPRA.PTm), some n]
  let φM ← mkFreshExprMVar fmTy
  let expected ← mkPrfTy n Γ φM
  let st ← saveState
  let h ← try
      (Term.withoutErrToSorry do
        let e ← Term.elabTerm stx (some expected)
        Term.synthesizeSyntheticMVarsNoPostponing
        return e : TermElabM Expr)
    catch _ =>
      restoreState st
      elabTerm stx none
  let h ← instantiateMVars h
  let ty ← instantiateMVars (← inferType h)
  let some (n', Γ', φ) ← parsePrfExpr? ty
    | throwError "{label} is not a `PRAAx` derivation (`Prf`), got `{ty}`"
  unless ← withTransparency .reducible (isDefEq n' n) do
    throwError "{label} has variable context `{n'}`, expected `{n}`"
  let φInst ← instantiateMVars φ
  if ← withTransparency .reducible (isDefEq Γ' Γ) then
    return (h, φInst)
  if let some res ← weakenSuffix? h Γ' Γ then
    return (res, φInst)
  if Γ'.isAppOfArity ``List.nil 1 then
    let res ← mkAppOptM ``nt_wk_nil #[some n, some φInst, some Γ, some h]
    return (res, φInst)
  throwError "{label} has sequent context `{Γ'}`, expected `{Γ}`"

private partial def unpackAndHints (h hφ : Expr) (userSet : NameSet := {})
    (depth : Nat := 8) (budget : Nat := 32)
    (acc : Array (Expr × Expr) := #[]) : MetaM (Array (Expr × Expr)) := do
  let cur := acc.push (h, hφ)
  if depth == 0 || cur.size >= budget then return cur
  let w ← withTransparency .reducible (whnfCore hφ)
  let splitAnd (p1 p2 : Expr) : MetaM (Array (Expr × Expr)) := do
    let h1 ← mkAppM ``nt_andE₁ #[h]
    let h2 ← mkAppM ``nt_andE₂ #[h]
    let cur1 ← unpackAndHints h1 p1 userSet (depth - 1) budget cur
    if cur1.size >= budget then return cur1
    unpackAndHints h2 p2 userSet (depth - 1) budget cur1
  if w.isAppOfArity ``LeanProofs.ConciseIPRA.Fm.and 4 then
    let args := w.getAppArgs
    return ← splitAnd args[2]! args[3]!
  if let some (f, g, x, y) := matchInput? w then
    let n := w.getAppArgs[0]!
    return ← splitAnd (mkPointCNExpr n f x) (mkPointCNExpr n g y)
  if let some (f, g, k, x, y, z) := matchTripleInput? w then
    let n := w.getAppArgs[0]!
    let p2 ← mkAppOptM ``LeanProofs.ConciseIPRA.Fm.and
      #[some (mkConst ``LeanProofs.ConciseIPRA.PTm), some n,
        some (mkPointCNExpr n g y), some (mkPointCNExpr n k z)]
    return ← splitAnd (mkPointCNExpr n f x) p2
  if !isKnownFormulaHead w && !isFormulaConnective w then
    if let some peeled ← peelKnownFormula? w userSet 4 then
      return ← unpackAndHints h peeled userSet (depth - 1) budget acc
  return cur

private partial def harvestSequentHints (n Γ : Expr) (curΓ : Expr) (wrapWk : Expr → MetaM Expr)
    (fuel : Nat := 12) (acc : Array (Expr × Expr) := #[]) : MetaM (Array (Expr × Expr)) := do
  if fuel == 0 then return acc
  let w ← withTransparency .reducible (whnfCore curΓ)
  if w.isAppOfArity ``List.cons 3 then
    let args := w.getAppArgs
    let φ := args[1]!
    let tl := args[2]!
    let hyp0 ← mkAppOptM ``LeanProofs.ConciseIPRA.Prf.hyp0
      #[some (mkConst ``LeanProofs.ConciseIPRA.PTm), none, some (mkConst ``LeanProofs.ConciseIPRA.PRAAx),
        some n, some tl, some φ]
    let pf ← wrapWk hyp0
    let acc1 := acc.push (pf, ← instantiateMVars φ)
    let wrapNext : Expr → MetaM Expr := fun e => do
      wrapWk (← mkAppM ``nt_wk #[φ, e])
    harvestSequentHints n Γ tl wrapNext (fuel - 1) acc1
  else
    return acc

private structure NTContext where
  n : Expr
  Γ : Expr
  pointHints : Array (Expr × Expr × Expr) := #[]                     -- (f, x, pf)
  crossHints : Array (Expr × Expr × Expr × Expr × Expr) := #[]        -- (f, g, x, y, pf)
  diagHints : Array (Expr × Expr × Expr × Expr × Expr) := #[]         -- (f, g, x, y, pf)
  regularHints : Array (Expr × Expr × Expr × Expr) := #[]             -- (f, L, x, pf)
  rawDiagHints : Array (Expr × Expr × Expr × Expr × Expr × Expr) := #[] -- (f, g, x, y, K, pf)
  pwEqHints : Array (Expr × Expr × Expr × Expr × Expr) := #[]         -- (f, g, x, y, pf)
  eqHints : Array (Expr × Expr × Expr) := #[]                         -- (a, b, pf)
  explicitEqHints : Array (Expr × Expr × Expr) := #[]
  leHints : Array (Expr × Expr × Expr) := #[]                         -- (a, b, pf)
  extras : Array Expr := #[]
  userLs : Array (TSyntax ``Lean.Parser.Tactic.simpLemma) := #[]
  userSet : NameSet := {}

private def registerHint (ctx : NTContext) (h hφ : Expr) (isExplicit : Bool) :
    MetaM NTContext := do
  let mut c := ctx
  let hφEff ←
    if isKnownFormulaHead hφ || isFormulaConnective hφ then pure hφ
    else pure ((← peelKnownFormula? hφ ctx.userSet 4).getD hφ)
  if let some (f, x) := matchPointCN? hφEff then
    c := { c with pointHints := c.pointHints.push (f, x, h) }
  else if let some (f, g, x, y) := matchCross? hφEff then
    let hl ← mkAppOptM ``pointCN_of_cross_left #[some ctx.n, some ctx.Γ, some f, some g, some x, some y, some h]
    let hr ← mkAppOptM ``pointCN_of_cross_right #[some ctx.n, some ctx.Γ, some f, some g, some x, some y, some h]
    c := { c with
      crossHints := c.crossHints.push (f, g, x, y, h)
      pointHints := (c.pointHints.push (f, x, hl)).push (g, y, hr) }
  else if let some (f, g, x, y) := matchDiag? hφEff then
    c := { c with diagHints := c.diagHints.push (f, g, x, y, h) }
  else if let some (f, L, x) := matchRegular? hφEff then
    c := { c with regularHints := c.regularHints.push (f, L, x, h) }
  else if let some (f, g, x, y, K) := matchRawDiagonal? hφEff then
    c := { c with rawDiagHints := c.rawDiagHints.push (f, g, x, y, K, h) }
  else if let some (f, g, x, y) := matchPointwiseEqual? hφEff then
    c := { c with pwEqHints := c.pwEqHints.push (f, g, x, y, h) }
  else if let some (a, b) := matchFmEq? hφEff then
    c := { c with eqHints := c.eqHints.push (a, b, h) }
    if isExplicit then
      c := { c with explicitEqHints := c.explicitEqHints.push (a, b, h) }
  else if let some (a, b) := matchLe? hφEff then
    c := { c with leHints := c.leHints.push (a, b, h) }
  return c

private def buildNTContext (goal : MVarId) (withTerms? : Option (Array Term))
    (userLs : Array (TSyntax ``Lean.Parser.Tactic.simpLemma)) : TacticM NTContext := do
  let (n, Γ, _) ← parsePrfGoal goal
  let userSet ← goal.withContext (userLsToSet userLs)
  let mut ctx : NTContext := { n, Γ, userLs, userSet }
  -- 1. Explicit `with [...]` terms (highest priority).
  if let some terms := withTerms? then
    for tStx in terms do
      let (h, hφ) ← goal.withContext (elabPrfTerm m!"hypothesis `{tStx}`" tStx n Γ)
      ctx := { ctx with extras := ctx.extras.push h }
      let unpacked ← goal.withContext (unpackAndHints h hφ userSet)
      for (uh, uhφ) in unpacked do
        ctx ← goal.withContext (registerHint ctx uh uhφ true)
  -- 2. Sequent hypotheses in `Γ`.
  let seqRaw ← goal.withContext (harvestSequentHints n Γ Γ pure)
  for (sh, shφ) in seqRaw do
    let unpacked ← goal.withContext (unpackAndHints sh shφ userSet)
    for (uh, uhφ) in unpacked do
      ctx ← goal.withContext (registerHint ctx uh uhφ false)
  -- 3. Local context declarations.
  let lctx ← goal.withContext getLCtx
  for ldecl in lctx do
    if !ldecl.isImplementationDetail then
      let matched? ← goal.withContext (collectHypProofs? ldecl.toExpr n Γ)
      if let some mh := matched? then
        let some (_, _, mhφ) ← goal.withContext do parsePrfExpr? (← inferType mh) | pure ()
        let unpacked ← goal.withContext (unpackAndHints mh mhφ userSet)
        for (uh, uhφ) in unpacked do
          ctx ← goal.withContext (registerHint ctx uh uhφ false)
  return ctx

/-! ### PTm Equality Solver (`tryProvePtEq?`) -/

private def tryProvePtEq? (ctx : NTContext) (a b : Expr) : TacticM (Option Expr) := do
  if ← matchTermWithUser ctx.userSet a b then
    return some (← mkAppOptM ``nt_eq_refl #[some ctx.n, some ctx.Γ, some a])
  if ctx.eqHints.isEmpty && ctx.explicitEqHints.isEmpty then
    return none
  -- Collect nodes in `eqHints` and run BFS.
  let mut nodes : Array Expr := #[a, b]
  let intern (ns : Array Expr) (t : Expr) : MetaM (Array Expr × Nat) := do
    for i in [:ns.size] do
      if ← matchTermWithUser ctx.userSet ns[i]! t then return (ns, i)
    return (ns.push t, ns.size)
  let mut adj : Array (Array (Nat × Bool × Expr)) := #[#[], #[]]
  for (s, t, pf) in ctx.eqHints do
    let (ns1, u) ← intern nodes s
    let (ns2, v) ← intern ns1 t
    let mut adj' := adj
    while adj'.size < ns2.size do adj' := adj'.push #[]
    adj' := adj'.set! u (adj'[u]!.push (v, true, pf))
    adj' := adj'.set! v (adj'[v]!.push (u, false, pf))
    nodes := ns2
    adj := adj'
  let mut parent : Array (Option (Nat × Bool × Expr)) := Array.replicate nodes.size none
  let mut visited : Array Bool := Array.replicate nodes.size false
  visited := visited.set! 0 true
  let mut queue : Array Nat := #[0]
  let mut head : Nat := 0
  while head < queue.size && !visited[1]! do
    let u := queue[head]!
    head := head + 1
    for (v, dir, pf) in adj[u]! do
      if !visited[v]! then
        visited := visited.set! v true
        parent := parent.set! v (some (u, dir, pf))
        queue := queue.push v
  if visited[1]! then
    -- Reconstruct chain forward from `b` (1) back to `a` (0).
    let mut steps : Array (Expr × Expr × Expr) := #[]
    let mut cur := 1
    while cur != 0 do
      let some (prev, dir, pf) := parent[cur]! | break
      let ePf ←
        if dir then pure pf
        else mkAppOptM ``nt_eq_symm #[some ctx.n, some ctx.Γ, some nodes[cur]!, some nodes[prev]!, some pf]
      steps := steps.push (nodes[prev]!, nodes[cur]!, ePf)
      cur := prev
    let fwd := steps.reverse
    if _hPos : 0 < fwd.size then
      let mut accPf := fwd[0]!.2.2
      let mut curEnd := fwd[0]!.2.1
      for idx in [1:fwd.size] do
        let (_, nxt, stepPf) := fwd[idx]!
        accPf ← mkAppOptM ``nt_eq_trans #[some ctx.n, some ctx.Γ, some a, some curEnd, some nxt, some accPf, some stepPf]
        curEnd := nxt
      if ← matchTermWithUser ctx.userSet curEnd b then
        return some accPf
  -- Fallback: only try closing `Γ ⊢[PRAAx] a ≐ b` via `ipra_congr!` on matching safe heads or with explicit hints.
  let aP ← peelToHeadWith dataStopSet ctx.userSet false a 2
  let bP ← peelToHeadWith dataStopSet ctx.userSet false b 2
  let inDataStop := match aP.getAppFn.constName? with
    | some c => dataStopSet.contains c
    | none => false
  let sameSafeHead :=
    aP.isApp && bP.isApp && aP.getAppFn == bP.getAppFn && aP.getAppNumArgs == bP.getAppNumArgs &&
    (!ctx.explicitEqHints.isEmpty || inDataStop)
  if !sameSafeHead then
    return none
  let st ← saveState
  let origGoals ← getGoals
  try
    let eqTy ← mkPrfTy ctx.n ctx.Γ (← mkFmEqTy ctx.n a b)
    let m ← mkFreshExprMVar eqTy
    let mut gEq := m.mvarId!
    let mut eqIds : Array Ident := #[]
    for idx in [:ctx.explicitEqHints.size] do
      let (_, _, pfE) := ctx.explicitEqHints[idx]!
      let tyE ← gEq.withContext do instantiateMVars (← inferType pfE)
      let nm := Name.mkSimple s!"_nt_eq_{idx}"
      let g1 ← gEq.assert nm tyE pfE
      let (_, g2) ← g1.intro1P
      gEq := g2
      eqIds := eqIds.push (mkIdent nm)
    setGoals [gEq]
    if eqIds.isEmpty then
      if ctx.userLs.isEmpty then
        evalTactic (← `(tactic| ipra_congr!))
      else
        let ls := ctx.userLs
        evalTactic (← `(tactic| ipra_congr! using [$ls,*]))
    else
      if ctx.userLs.isEmpty then
        evalTactic (← `(tactic| ipra_congr! with [$eqIds,*]))
      else
        let ls := ctx.userLs
        evalTactic (← `(tactic| ipra_congr! with [$eqIds,*] using [$ls,*]))
    if (← getGoals).isEmpty then
      let pf ← instantiateMVars m
      setGoals origGoals
      return some pf
  catch _ =>
    pure ()
  restoreState st
  return none

/-! ### Algebraic Pair Classifier (`classifyNamePair?`) & `pointCN` Synthesis -/

private inductive NameNodeKind where
  | zero
  | one
  | constParam
  | add (f g x y : Expr)
  | mul (f g x y : Expr)
  | neg (f x : Expr)
  | diff (f g x y : Expr)
  | cut (f L x : Expr)

private partial def dataMatchesFn? (fnKind : Name) (data : Expr) (userSet : NameSet)
    (allowDef : Bool) (fuel : Nat := 1) : MetaM (Option Expr) := do
  let d ← peelToHeadWith dataStopSet userSet false data 2
  let ok : Bool :=
    if fnKind == ``addF then
      d.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianNameArithmetic.addData 3
    else if fnKind == ``multiplyF then
      d.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianNameArithmetic.multiplyData 5
    else if fnKind == ``negativeF then
      d.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianNameRingLaws.negativeData 2
    else if fnKind == nonImportedDiffFName then
      d.isAppOfArity nonImportedDiffDataName 3
    else if fnKind == ``GaussianFastValueCut.nameF then
      d.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianFastValueCut.nameData 3
    else false
  if ok then return some d
  if !allowDef || fuel == 0 then return none
  let d1? ← unfoldNonStopStep? dataStopSet userSet d
  if let some d1 := d1? then
    return ← dataMatchesFn? fnKind d1 userSet false (fuel - 1)
  return none

private partial def classifyNamePair? (userSet : NameSet) (allowExtraDelta : Bool)
    (f x : Expr) (fuel : Nat := 3) : MetaM (Option NameNodeKind) := do
  let fP ← peelToHeadWith prStopSet userSet false f 3
  if fP.isConstOf ``LeanProofs.IPRA.Analysis.GaussianNameRingLaws.zeroF then
    return some .zero
  if fP.isConstOf ``LeanProofs.IPRA.Analysis.GaussianNameRingLaws.oneF then
    return some .one
  if ← isConstParamF userSet fP then
    return some .constParam
  if fP.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianNameArithmetic.addF 2 then
    let fa := fP.getAppArgs
    if let some d ← dataMatchesFn? ``addF x userSet allowExtraDelta then
      let da := d.getAppArgs
      return some (.add fa[0]! fa[1]! da[1]! da[2]!)
    return none
  if fP.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianNameArithmetic.multiplyF 2 then
    let fa := fP.getAppArgs
    if let some d ← dataMatchesFn? ``multiplyF x userSet allowExtraDelta then
      let da := d.getAppArgs
      if (← matchPRFast fa[0]! da[1]!) && (← matchPRFast fa[1]! da[2]!) then
        return some (.mul fa[0]! fa[1]! da[3]! da[4]!)
    return none
  if fP.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianNameRingLaws.negativeF 1 then
    if let some d ← dataMatchesFn? ``negativeF x userSet allowExtraDelta then
      return some (.neg fP.getAppArgs[0]! d.getAppArgs[1]!)
    return none
  if fP.isAppOfArity nonImportedDiffFName 2 then
    let fa := fP.getAppArgs
    if let some d ← dataMatchesFn? nonImportedDiffFName x userSet allowExtraDelta then
      let da := d.getAppArgs
      return some (.diff fa[0]! fa[1]! da[1]! da[2]!)
    return none
  if fP.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianFastValueCut.nameF 1 then
    if let some d ← dataMatchesFn? ``GaussianFastValueCut.nameF x userSet allowExtraDelta then
      let da := d.getAppArgs
      return some (.cut fP.getAppArgs[0]! da[1]! da[2]!)
    return none
  if allowExtraDelta && fuel > 0 then
    if let some f' ← unfoldNonStopStep? prStopSet userSet fP then
      let xP ← peelToHeadWith dataStopSet userSet false x 2
      let x' := (← unfoldNonStopStep? dataStopSet userSet xP).getD xP
      return ← classifyNamePair? userSet allowExtraDelta f' x' (fuel - 1)
  return none

private partial def synthPointCN? (ctx : NTContext) (f x : Expr)
    (allowExtraDelta : Bool := true) (depth : Nat := 24) : TacticM (Option Expr) := do
  if depth == 0 then return none
  -- 1. Direct hint match in `pointHints`.
  for (hf, hx, pf) in ctx.pointHints do
    if ← matchPRFast hf f then
      if ← matchTermWithUser ctx.userSet hx x then
        return some pf
  -- 2. Data congruence from `pointHints`.
  for (hf, hx, pf) in ctx.pointHints do
    if ← matchPRFast hf f then
      if let some hEq ← tryProvePtEq? ctx hx x then
        return some (← mkAppOptM ``pointCN_data_congr
          #[some ctx.n, some ctx.Γ, some hf, some hx, some x, some hEq, some pf])
  -- 3. Structural recursion (Pass 1 without extra delta, then Pass 2 with extra delta if enabled).
  let tryPass (extra : Bool) : TacticM (Option Expr) := do
    let some kind ← classifyNamePair? ctx.userSet extra f x | return none
    match kind with
    | .zero =>
      return some (← mkAppOptM ``zero_fast #[some ctx.n, some ctx.Γ, some x])
    | .one =>
      return some (← mkAppOptM ``one_fast #[some ctx.n, some ctx.Γ, some x])
    | .constParam =>
      return some (← mkAppOptM ``constant_parameter_regular #[some ctx.n, some ctx.Γ, some x])
    | .add a b xa xb =>
      let some ha ← synthPointCN? ctx a xa extra (depth - 1) | return none
      let some hb ← synthPointCN? ctx b xb extra (depth - 1) | return none
      return some (← mkAppOptM ``add_fast
        #[some ctx.n, some ctx.Γ, some a, some b, some xa, some xb, some ha, some hb])
    | .mul a b xa xb =>
      let some ha ← synthPointCN? ctx a xa extra (depth - 1) | return none
      let some hb ← synthPointCN? ctx b xb extra (depth - 1) | return none
      return some (← mkAppOptM ``multiply_fast
        #[some ctx.n, some ctx.Γ, some a, some b, some xa, some xb, some ha, some hb])
    | .neg a xa =>
      let some ha ← synthPointCN? ctx a xa extra (depth - 1) | return none
      return some (← mkAppOptM ``negative_fast
        #[some ctx.n, some ctx.Γ, some a, some xa, some ha])
    | .diff a b xa xb =>
      let some ha ← synthPointCN? ctx a xa extra (depth - 1) | return none
      let some hb ← synthPointCN? ctx b xb extra (depth - 1) | return none
      let hneg ← mkAppOptM ``negative_fast
        #[some ctx.n, some ctx.Γ, some b, some xb, some hb]
      let negB := mkApp (mkConst ``LeanProofs.IPRA.Analysis.GaussianNameRingLaws.negativeF) b
      let negXb := mkAppN (mkConst ``LeanProofs.IPRA.Analysis.GaussianNameRingLaws.negativeData) #[ctx.n, xb]
      return some (← mkAppOptM ``add_fast
        #[some ctx.n, some ctx.Γ, some a, some negB, some xa, some negXb, some ha, some hneg])
    | .cut rf rL rx =>
      for (hf, hL, hx, hpf) in ctx.regularHints do
        if (← matchPRFast hf rf) && (← matchTermFast hL rL) && (← matchTermFast hx rx) then
          return some (← mkAppOptM ``GaussianFastValueCut.name_fast
            #[some ctx.n, some ctx.Γ, some hf, some hL, some hx, some hpf])
      return none
  if let some res ← tryPass false then return some res
  if allowExtraDelta then
    return ← tryPass true
  return none

private partial def findMissingAtom? (ctx : NTContext) (f x : Expr) (depth : Nat := 16) :
    TacticM (Option (Expr × Expr)) := do
  if depth == 0 then return some (f, x)
  if (← synthPointCN? ctx f x true depth).isSome then return none
  if let some kind ← classifyNamePair? ctx.userSet true f x then
    match kind with
    | .add a b xa xb | .mul a b xa xb | .diff a b xa xb =>
      if let some m ← findMissingAtom? ctx a xa (depth - 1) then return some m
      return ← findMissingAtom? ctx b xb (depth - 1)
    | .neg a xa => return ← findMissingAtom? ctx a xa (depth - 1)
    | _ => return some (f, x)
  return some (f, x)

/-! ### Conjunctive Goal Splitter & Tactic 1: `ipra_name_regular` -/

private partial def splitMetaAndGoals (goal : MVarId) : MetaM (Array MVarId) := do
  let ty ← goal.withContext do
    instantiateMVars (← withTransparency .reducible (whnf (← goal.getType)))
  if ty.isAppOfArity ``And 2 then
    let args := ty.getAppArgs
    let (g1, g2) ← goal.withContext do
      let g1 ← mkFreshExprMVar args[0]!
      let g2 ← mkFreshExprMVar args[1]!
      goal.assign (← mkAppOptM ``And.intro #[some args[0]!, some args[1]!, some g1, some g2])
      pure (g1, g2)
    return (← splitMetaAndGoals g1.mvarId!) ++ (← splitMetaAndGoals g2.mvarId!)
  return #[goal]

private partial def splitPrfConjGoals (ctx : NTContext) (goal : MVarId) : MetaM (Array MVarId) := do
  let (n, Γ, φ) ← parsePrfGoal goal
  let peeled ← goal.withContext (peelGoalFormula φ ctx.userSet)
  let w ← goal.withContext do withTransparency .reducible (whnfCore peeled)
  let splitBin (φ1 φ2 : Expr) : MetaM (Array MVarId) := do
    let (g1, g2) ← goal.withContext do
      let g1 ← mkFreshExprMVar (← mkPrfTy n Γ φ1)
      let g2 ← mkFreshExprMVar (← mkPrfTy n Γ φ2)
      goal.assign (← mkAppOptM ``nt_andI #[some n, some Γ, some φ1, some φ2, some g1, some g2])
      pure (g1, g2)
    return (← splitPrfConjGoals ctx g1.mvarId!) ++ (← splitPrfConjGoals ctx g2.mvarId!)
  if w.isAppOfArity ``LeanProofs.ConciseIPRA.Fm.and 4 then
    let args := w.getAppArgs
    return ← splitBin args[2]! args[3]!
  if let some (f, g, x, y) := matchInput? w then
    return ← splitBin (mkPointCNExpr n f x) (mkPointCNExpr n g y)
  if let some (f, g, h, x, y, z) := matchTripleInput? w then
    let p2 ← goal.withContext do
      mkAppOptM ``LeanProofs.ConciseIPRA.Fm.and
        #[some (mkConst ``LeanProofs.ConciseIPRA.PTm), some n,
          some (mkPointCNExpr n g y), some (mkPointCNExpr n h z)]
    return ← splitBin (mkPointCNExpr n f x) p2
  return #[goal]

private def solveRegularGoal (ctx : NTContext) (goal : MVarId) : TacticM Unit := do
  let leaves ← splitPrfConjGoals ctx goal
  for lg in leaves do
    let (_, _, φ) ← parsePrfGoal lg
    let peeled ← lg.withContext (peelGoalFormula φ ctx.userSet)
    let some (f, x) := matchPointCN? peeled
      | lg.withContext do throwError "ipra_name_regular: expected `pointCN` / `input` / `tripleInput` goal, got `{φ}`"
    let some pf ← lg.withContext (synthPointCN? ctx f x true)
      | lg.withContext do
          let miss := (← findMissingAtom? ctx f x).getD (f, x)
          throwError "ipra_name_regular: could not synthesize `pointCN ({miss.1}) ({miss.2})`"
    lg.withContext do lg.assign pf

/-! ### Tactic 2: `ipra_name_chain` / `ipra_name_eq` -/

private structure ChainNode where
  f : Expr
  x : Expr
  deriving Inhabited

private partial def proveChain? (ctx : NTContext) (f g x y : Expr)
    (nodes : Array ChainNode) (adj : Array (Array (Nat × TacticM Expr)))
    (depth : Nat := 8) : TacticM (Option Expr) := do
  -- 1. Reflexive fast path.
  if (← matchPRFast f g) && (← matchTermWithUser ctx.userSet x y) then
    if let some hf ← synthPointCN? ctx f x true then
      return some (← mkAppOptM ``nt_cross_refl #[some ctx.n, some ctx.Γ, some f, some x, some hf])
  -- 2. Locate source and target nodes, adding data-congruence edges if needed.
  let findNode? (ns : Array ChainNode) (f0 x0 : Expr) : MetaM (Option (Nat × Option Expr)) := do
    for i in [:ns.size] do
      if (← matchPRFast ns[i]!.f f0) && (← matchTermWithUser ctx.userSet ns[i]!.x x0) then
        return some (i, none)
    return none
  let mut srcIdx? : Option (Nat × Option Expr) := none
  let mut dstIdx? : Option (Nat × Option Expr) := none
  srcIdx? ← findNode? nodes f x
  dstIdx? ← findNode? nodes g y
  -- Also allow data-congruence matching against existing nodes.
  if srcIdx?.isNone then
    for i in [:nodes.size] do
      if ← matchPRFast nodes[i]!.f f then
        if let some hEq ← tryProvePtEq? ctx x nodes[i]!.x then
          if let some hf ← synthPointCN? ctx f x true then
            let hStep ← mkAppOptM ``nt_cross_data_congr
              #[some ctx.n, some ctx.Γ, some f, some f, some x, some x, some x, some nodes[i]!.x,
                some (← mkAppOptM ``nt_eq_refl #[some ctx.n, some ctx.Γ, some x]),
                some hEq, some (← mkAppOptM ``nt_cross_refl #[some ctx.n, some ctx.Γ, some f, some x, some hf])]
            srcIdx? := some (i, some hStep)
            break
  if dstIdx?.isNone then
    for i in [:nodes.size] do
      if ← matchPRFast nodes[i]!.f g then
        if let some hEq ← tryProvePtEq? ctx nodes[i]!.x y then
          if let some hni ← synthPointCN? ctx nodes[i]!.f nodes[i]!.x true then
            let hStep ← mkAppOptM ``nt_cross_data_congr
              #[some ctx.n, some ctx.Γ, some g, some g, some nodes[i]!.x, some nodes[i]!.x,
                some nodes[i]!.x, some y,
                some (← mkAppOptM ``nt_eq_refl #[some ctx.n, some ctx.Γ, some nodes[i]!.x]),
                some hEq, some (← mkAppOptM ``nt_cross_refl #[some ctx.n, some ctx.Γ, some g, some nodes[i]!.x, some hni])]
            dstIdx? := some (i, some hStep)
            break
  -- Same underlying node modulo data equality!
  if (← matchPRFast f g) && srcIdx?.isNone && dstIdx?.isNone then
    if let some hEq ← tryProvePtEq? ctx x y then
      if let some hf ← synthPointCN? ctx f x true then
        let reflPf ← mkAppOptM ``nt_cross_refl #[some ctx.n, some ctx.Γ, some f, some x, some hf]
        return some (← mkAppOptM ``nt_cross_data_congr
          #[some ctx.n, some ctx.Γ, some f, some f, some x, some x, some x, some y,
            some (← mkAppOptM ``nt_eq_refl #[some ctx.n, some ctx.Γ, some x]),
            some hEq, some reflPf])
  -- 3. BFS across graph if both endpoints sit in graph components.
  let reachableComp (startIdx : Nat) : TacticM (Array Nat × Array (Option (Nat × Expr))) := do
    let mut visited := Array.replicate nodes.size false
    let mut parent : Array (Option (Nat × Expr)) := Array.replicate nodes.size none
    visited := visited.set! startIdx true
    let mut q : Array Nat := #[startIdx]
    let mut hd := 0
    while hd < q.size do
      let u := q[hd]!
      hd := hd + 1
      for (v, mkEdge) in adj[u]! do
        if !visited[v]! then
          let epf ← mkEdge
          visited := visited.set! v true
          parent := parent.set! v (some (u, epf))
          q := q.push v
    return (q, parent)
  let buildPath (startIdx targetIdx : Nat) (parent : Array (Option (Nat × Expr)))
      (pre? post? : Option Expr) : TacticM Expr := do
    let mut rev : Array (Expr × Expr × Expr × Expr × Expr) := #[]
    let mut cur := targetIdx
    while cur != startIdx do
      let some (p, epf) := parent[cur]! | break
      rev := rev.push (nodes[p]!.f, nodes[p]!.x, nodes[cur]!.f, nodes[cur]!.x, epf)
      cur := p
    let fwd := rev.reverse
    let mut acc? : Option (Expr × Expr × Expr) := none
    if let some pre := pre? then
      acc? := some (nodes[startIdx]!.f, nodes[startIdx]!.x, pre)
    for (_, _, vf, vx, epf) in fwd do
      match acc? with
      | none => acc? := some (vf, vx, epf)
      | some (cf, cx, cpf) =>
        let comb ← mkAppOptM ``nt_cross_trans
          #[some ctx.n, some ctx.Γ, some f, some cf, some vf, some x, some cx, some vx, some cpf, some epf]
        acc? := some (vf, vx, comb)
    if let some post := post? then
      match acc? with
      | none => return post
      | some (cf, cx, cpf) =>
        return ← mkAppOptM ``nt_cross_trans
          #[some ctx.n, some ctx.Γ, some f, some cf, some g, some x, some cx, some y, some cpf, some post]
    match acc? with
    | some (_, _, res) => return res
    | none =>
      let some hf ← synthPointCN? ctx f x true
        | throwError "ipra_name_chain: unreachable reflexive failure"
      mkAppOptM ``nt_cross_refl #[some ctx.n, some ctx.Γ, some f, some x, some hf]
  if let (some (sIdx, sPre?), some (tIdx, tPost?)) := (srcIdx?, dstIdx?) then
    let (compS, parS) ← reachableComp sIdx
    if (parS[tIdx]!).isSome || sIdx == tIdx then
      return some (← buildPath sIdx tIdx parS sPre? tPost?)
    -- 4. Interleaved structural congruence across connected components.
    if depth == 0 then return none
    let (compT, _) ← reachableComp tIdx
    for u in compS do
      let nu := nodes[u]!
      let some ku ← classifyNamePair? ctx.userSet false nu.f nu.x | continue
      for v in compT do
        let nv := nodes[v]!
        let some kv ← classifyNamePair? ctx.userSet false nv.f nv.x | continue
        let bridge? : Option Expr ← match ku, kv with
          | .add a1 b1 x1 y1, .add a2 b2 x2 y2 =>
            if let some p1 ← proveChain? ctx a1 a2 x1 x2 nodes adj (depth - 1) then
              if let some p2 ← proveChain? ctx b1 b2 y1 y2 nodes adj (depth - 1) then
                pure (some (← mkAppOptM ``add_cross
                  #[some ctx.n, some ctx.Γ, some a1, some a2, some b1, some b2,
                    some x1, some x2, some y1, some y2, some p1, some p2]))
              else pure none
            else pure none
          | .mul a1 b1 x1 y1, .mul a2 b2 x2 y2 =>
            if let some p1 ← proveChain? ctx a1 a2 x1 x2 nodes adj (depth - 1) then
              if let some p2 ← proveChain? ctx b1 b2 y1 y2 nodes adj (depth - 1) then
                pure (some (← mkAppOptM ``multiply_cross
                  #[some ctx.n, some ctx.Γ, some a1, some a2, some b1, some b2,
                    some x1, some x2, some y1, some y2, some p1, some p2]))
              else pure none
            else pure none
          | .neg a1 x1, .neg a2 x2 =>
            if let some p1 ← proveChain? ctx a1 a2 x1 x2 nodes adj (depth - 1) then
              pure (some (← mkAppOptM ``negative_cross
                #[some ctx.n, some ctx.Γ, some a1, some a2, some x1, some x2, some p1]))
            else pure none
          | .diff a1 b1 x1 y1, .diff a2 b2 x2 y2 =>
            if let some p1 ← proveChain? ctx a1 a2 x1 x2 nodes adj (depth - 1) then
              if let some p2 ← proveChain? ctx b1 b2 y1 y2 nodes adj (depth - 1) then
                pure (some (← mkAppOptM ``difference_cross
                  #[some ctx.n, some ctx.Γ, some a1, some a2, some b1, some b2,
                    some x1, some x2, some y1, some y2, some p1, some p2]))
              else pure none
            else pure none
          | _, _ => pure none
        if let some br := bridge? then
          -- Link `sIdx -> u -> br -> v -> tIdx`.
          let leftPf ←
            if u == sIdx then pure (sPre?.getD (← do
              let some hf ← synthPointCN? ctx f x true | throwError "ipra_name_chain: missing left"
              mkAppOptM ``nt_cross_refl #[some ctx.n, some ctx.Γ, some f, some x, some hf]))
            else buildPath sIdx u parS sPre? none
          let leftBridge ←
            if u == sIdx && sPre?.isNone then pure br
            else (mkAppOptM ``nt_cross_trans
              #[some ctx.n, some ctx.Γ, some f, some nu.f, some nv.f,
                some x, some nu.x, some nv.x, some leftPf, some br])
          if v == tIdx && tPost?.isNone then
            return some leftBridge
          let (_, parV) ← reachableComp v
          let rightPf ← buildPath v tIdx parV none tPost?
          return some (← mkAppOptM ``nt_cross_trans
            #[some ctx.n, some ctx.Γ, some f, some nv.f, some g,
              some x, some nv.x, some y, some leftBridge, some rightPf])
  if depth == 0 then return none
  -- 5. Pure structural congruence on `(f, x)` and `(g, y)` directly.
  let some kf ← classifyNamePair? ctx.userSet true f x | return none
  let some kg ← classifyNamePair? ctx.userSet true g y | return none
  match kf, kg with
  | .zero, .zero =>
    return some (← mkAppOptM ``zero_name_cross #[some ctx.n, some ctx.Γ, some x, some y])
  | .one, .one =>
    return some (← mkAppOptM ``one_name_cross #[some ctx.n, some ctx.Γ, some x, some y])
  | .constParam, .zero =>
    if matchQZero? x then
      return some (← mkAppOptM ``constant_zero_cross #[some ctx.n, some ctx.Γ, some y])
    if let some hEq ← tryProvePtEq? ctx x (mkApp (mkConst ``LeanProofs.IPRA.Analysis.GaussianRationalHorner.qzero) ctx.n) then
      let c1 ← mkAppOptM ``constant_eq_cross #[some ctx.n, some ctx.Γ, some x,
        some (mkApp (mkConst ``LeanProofs.IPRA.Analysis.GaussianRationalHorner.qzero) ctx.n), some hEq]
      let c2 ← mkAppOptM ``constant_zero_cross #[some ctx.n, some ctx.Γ, some y]
      return some (← mkAppOptM ``nt_cross_trans
        #[some ctx.n, some ctx.Γ, some f, some f, some g, some x,
          some (mkApp (mkConst ``LeanProofs.IPRA.Analysis.GaussianRationalHorner.qzero) ctx.n), some y,
          some c1, some c2])
  | .zero, .constParam =>
    if matchQZero? y then
      let c ← mkAppOptM ``constant_zero_cross #[some ctx.n, some ctx.Γ, some x]
      return some (← mkAppOptM ``nt_cross_symm
        #[some ctx.n, some ctx.Γ, some g, some f, some y, some x, some c])
  | .constParam, .one =>
    if let some qk := matchQOne? x then
      let th := match qk with
        | .recip => ``constant_one_cross
        | .synth => ``constant_one_cross_synth
      return some (← mkAppOptM th #[some ctx.n, some ctx.Γ, some y])
  | .one, .constParam =>
    if let some qk := matchQOne? y then
      let th := match qk with
        | .recip => ``constant_one_cross
        | .synth => ``constant_one_cross_synth
      let c ← mkAppOptM th #[some ctx.n, some ctx.Γ, some x]
      return some (← mkAppOptM ``nt_cross_symm
        #[some ctx.n, some ctx.Γ, some g, some f, some y, some x, some c])
  | .add a1 b1 x1 y1, .add a2 b2 x2 y2 =>
    if let some p1 ← proveChain? ctx a1 a2 x1 x2 nodes adj (depth - 1) then
      if let some p2 ← proveChain? ctx b1 b2 y1 y2 nodes adj (depth - 1) then
        return some (← mkAppOptM ``add_cross
          #[some ctx.n, some ctx.Γ, some a1, some a2, some b1, some b2,
            some x1, some x2, some y1, some y2, some p1, some p2])
  | .mul a1 b1 x1 y1, .mul a2 b2 x2 y2 =>
    if let some p1 ← proveChain? ctx a1 a2 x1 x2 nodes adj (depth - 1) then
      if let some p2 ← proveChain? ctx b1 b2 y1 y2 nodes adj (depth - 1) then
        return some (← mkAppOptM ``multiply_cross
          #[some ctx.n, some ctx.Γ, some a1, some a2, some b1, some b2,
            some x1, some x2, some y1, some y2, some p1, some p2])
  | .neg a1 x1, .neg a2 x2 =>
    if let some p1 ← proveChain? ctx a1 a2 x1 x2 nodes adj (depth - 1) then
      return some (← mkAppOptM ``negative_cross
        #[some ctx.n, some ctx.Γ, some a1, some a2, some x1, some x2, some p1])
  | .diff a1 b1 x1 y1, .diff a2 b2 x2 y2 =>
    if let some p1 ← proveChain? ctx a1 a2 x1 x2 nodes adj (depth - 1) then
      if let some p2 ← proveChain? ctx b1 b2 y1 y2 nodes adj (depth - 1) then
        return some (← mkAppOptM ``difference_cross
          #[some ctx.n, some ctx.Γ, some a1, some a2, some b1, some b2,
            some x1, some x2, some y1, some y2, some p1, some p2])
  | _, _ => pure ()
  return none

private def buildChainGraph (ctx : NTContext) (extraPairs : Array (Expr × Expr) := #[]) :
    TacticM (Array ChainNode × Array (Array (Nat × TacticM Expr))) := do
  let mut nodes : Array ChainNode := #[]
  let mut adj : Array (Array (Nat × TacticM Expr)) := #[]
  let mut zNodes : Array Nat := #[]
  let mut oNodes : Array Nat := #[]
  let internNode (ns : Array ChainNode) (ad : Array (Array (Nat × TacticM Expr)))
      (zn on_ : Array Nat) (fn dx : Expr) :
      MetaM (Array ChainNode × Array (Array (Nat × TacticM Expr)) × Array Nat × Array Nat × Nat) := do
    for i in [:ns.size] do
      if (← matchPRFast ns[i]!.f fn) && (← matchTermWithUser ctx.userSet ns[i]!.x dx) then
        return (ns, ad, zn, on_, i)
    let idx := ns.size
    let ns' := ns.push { f := fn, x := dx }
    let ad' := ad.push #[]
    let mut zn' := zn
    let mut on' := on_
    let fnP ← peelToHeadWith prStopSet ctx.userSet false fn 2
    if fnP.isConstOf ``LeanProofs.IPRA.Analysis.GaussianNameRingLaws.zeroF ||
       ((← isConstParamF ctx.userSet fnP) && matchQZero? dx) then
      zn' := zn'.push idx
    else if fnP.isConstOf ``LeanProofs.IPRA.Analysis.GaussianNameRingLaws.oneF ||
            ((← isConstParamF ctx.userSet fnP) && (matchQOne? dx).isSome) then
      on' := on'.push idx
    return (ns', ad', zn', on', idx)
  let addEdge (ad : Array (Array (Nat × TacticM Expr))) (u v : Nat)
      (mkE : TacticM Expr) :=
    ad.set! u (ad[u]!.push (v, mkE))
  for (f, g, x, y, pf) in ctx.crossHints do
    let (n1, a1, z1, o1, u) ← internNode nodes adj zNodes oNodes f x
    let (n2, a2, z2, o2, v) ← internNode n1 a1 z1 o1 g y
    let a3 := addEdge a2 u v (pure pf)
    let a4 := addEdge a3 v u
      (mkAppOptM ``nt_cross_symm #[some ctx.n, some ctx.Γ, some f, some g, some x, some y, some pf])
    nodes := n2; adj := a4; zNodes := z2; oNodes := o2
  for (f, g, x, y, hDiag) in ctx.diagHints do
    if let (some hf, some hg) := (← synthPointCN? ctx f x true, ← synthPointCN? ctx g y true) then
      let pf ← mkAppOptM ``nt_diag_to_cross
        #[some ctx.n, some ctx.Γ, some f, some g, some x, some y, some hf, some hg, some hDiag]
      let (n1, a1, z1, o1, u) ← internNode nodes adj zNodes oNodes f x
      let (n2, a2, z2, o2, v) ← internNode n1 a1 z1 o1 g y
      let a3 := addEdge a2 u v (pure pf)
      let a4 := addEdge a3 v u
        (mkAppOptM ``nt_cross_symm #[some ctx.n, some ctx.Γ, some f, some g, some x, some y, some pf])
      nodes := n2; adj := a4; zNodes := z2; oNodes := o2
  for (f, x) in extraPairs do
    let (n1, a1, z1, o1, _) ← internNode nodes adj zNodes oNodes f x
    nodes := n1; adj := a1; zNodes := z1; oNodes := o1
  -- Connect zero cluster nodes via a hub `zeroF zero`.
  if zNodes.size > 1 then
    let zf := mkConst ``LeanProofs.IPRA.Analysis.GaussianNameRingLaws.zeroF
    let z0 := mkApp (mkConst ``LeanProofs.ConciseIPRA.PTm.zero) ctx.n
    let (n1, a1, z1, o1, hub) ← internNode nodes adj zNodes oNodes zf z0
    nodes := n1; adj := a1; zNodes := z1; oNodes := o1
    for zi in zNodes do
      if zi != hub then
        let nz := nodes[zi]!
        let nzP ← peelToHeadWith prStopSet ctx.userSet false nz.f 2
        if nzP.isConstOf ``LeanProofs.IPRA.Analysis.GaussianNameRingLaws.zeroF then
          adj := addEdge adj zi hub
            (mkAppOptM ``zero_name_cross #[some ctx.n, some ctx.Γ, some nz.x, some z0])
          adj := addEdge adj hub zi
            (mkAppOptM ``zero_name_cross #[some ctx.n, some ctx.Γ, some z0, some nz.x])
        else
          adj := addEdge adj zi hub
            (mkAppOptM ``constant_zero_cross #[some ctx.n, some ctx.Γ, some z0])
          adj := addEdge adj hub zi do
            let c ← mkAppOptM ``constant_zero_cross #[some ctx.n, some ctx.Γ, some z0]
            mkAppOptM ``nt_cross_symm #[some ctx.n, some ctx.Γ, some nz.f, some zf, some nz.x, some z0, some c]
  -- Connect one cluster nodes via a hub `oneF zero`.
  if oNodes.size > 1 then
    let of_ := mkConst ``LeanProofs.IPRA.Analysis.GaussianNameRingLaws.oneF
    let z0 := mkApp (mkConst ``LeanProofs.ConciseIPRA.PTm.zero) ctx.n
    let (n1, a1, z1, o1, hub) ← internNode nodes adj zNodes oNodes of_ z0
    nodes := n1; adj := a1; zNodes := z1; oNodes := o1
    for oi in oNodes do
      if oi != hub then
        let no_ := nodes[oi]!
        let noP ← peelToHeadWith prStopSet ctx.userSet false no_.f 2
        if noP.isConstOf ``LeanProofs.IPRA.Analysis.GaussianNameRingLaws.oneF then
          adj := addEdge adj oi hub
            (mkAppOptM ``one_name_cross #[some ctx.n, some ctx.Γ, some no_.x, some z0])
          adj := addEdge adj hub oi
            (mkAppOptM ``one_name_cross #[some ctx.n, some ctx.Γ, some z0, some no_.x])
        else if let some qk := matchQOne? no_.x then
          let th := match qk with | .recip => ``constant_one_cross | .synth => ``constant_one_cross_synth
          adj := addEdge adj oi hub
            (mkAppOptM th #[some ctx.n, some ctx.Γ, some z0])
          adj := addEdge adj hub oi do
            let c ← mkAppOptM th #[some ctx.n, some ctx.Γ, some z0]
            mkAppOptM ``nt_cross_symm #[some ctx.n, some ctx.Γ, some no_.f, some of_, some no_.x, some z0, some c]
  -- Connect data-congruent nodes sharing the same `f`.
  for i in [:nodes.size] do
    for j in [i+1:nodes.size] do
      let ni := nodes[i]!; let nj := nodes[j]!
      if ← matchPRFast ni.f nj.f then
        if let some hEq ← tryProvePtEq? ctx ni.x nj.x then
          if let some hi ← synthPointCN? ctx ni.f ni.x true then
            let reflI ← mkAppOptM ``nt_cross_refl #[some ctx.n, some ctx.Γ, some ni.f, some ni.x, some hi]
            let eij ← mkAppOptM ``nt_cross_data_congr
              #[some ctx.n, some ctx.Γ, some ni.f, some ni.f, some ni.x, some ni.x,
                some ni.x, some nj.x,
                some (← mkAppOptM ``nt_eq_refl #[some ctx.n, some ctx.Γ, some ni.x]),
                some hEq, some reflI]
            let eji ← mkAppOptM ``nt_cross_symm
              #[some ctx.n, some ctx.Γ, some ni.f, some nj.f, some ni.x, some nj.x, some eij]
            adj := addEdge adj i j (pure eij)
            adj := addEdge adj j i (pure eji)
  return (nodes, adj)

private def solveChainGoal (ctx : NTContext) (goal : MVarId) : TacticM Unit := do
  let leaves ← splitPrfConjGoals ctx goal
  for lg in leaves do
    let (_, _, φ) ← parsePrfGoal lg
    let peeled ← lg.withContext (peelGoalFormula φ ctx.userSet)
    let (isDiag, f, g, x, y) ←
      if let some q := matchCross? peeled then pure (false, q.1, q.2.1, q.2.2.1, q.2.2.2)
      else if let some q := matchDiag? peeled then pure (true, q.1, q.2.1, q.2.2.1, q.2.2.2)
      else lg.withContext do
        throwError "ipra_name_chain: expected `crossEquivalent` or `diagonalEquivalent` goal, got `{φ}`"
    lg.withContext do
      if isDiag && (← matchPRFast f g) && (← matchTermWithUser ctx.userSet x y) then
        lg.assign (← mkAppOptM ``nt_diag_refl #[some ctx.n, some ctx.Γ, some f, some x])
      else
        let (nodes, adj) ← buildChainGraph ctx #[(f, x), (g, y)]
        let some crossPf ← proveChain? ctx f g x y nodes adj
          | throwError "ipra_name_chain: could not connect `{f}` at `{x}` to `{g}` at `{y}`"
        if isDiag then
          lg.assign (← mkAppOptM ``nt_cross_to_diag #[some ctx.n, some ctx.Γ, some f, some g, some x, some y, some crossPf])
        else
          lg.assign crossPf

/-! ### Tactic 3: `ipra_name_ring` (`NameQ Γ` Commutative Ring + Gröbner Closure) -/

private inductive RingAST where
  | zero
  | one
  | atom (idx : Nat)
  | add (a b : RingAST)
  | mul (a b : RingAST)
  | neg (a : RingAST)
  | sub (a b : RingAST)
  deriving BEq, Inhabited

private def RingAST.toExpr (nameQTy : Expr) (vars : Array Expr) : RingAST → MetaM Expr
  | .zero => mkAppOptM ``OfNat.ofNat #[some nameQTy, some (mkRawNatLit 0), none]
  | .one => mkAppOptM ``OfNat.ofNat #[some nameQTy, some (mkRawNatLit 1), none]
  | .atom i => pure vars[i]!
  | .add a b => do mkAppM ``HAdd.hAdd #[← a.toExpr nameQTy vars, ← b.toExpr nameQTy vars]
  | .mul a b => do mkAppM ``HMul.hMul #[← a.toExpr nameQTy vars, ← b.toExpr nameQTy vars]
  | .neg a => do mkAppM ``Neg.neg #[← a.toExpr nameQTy vars]
  | .sub a b => do mkAppM ``HSub.hSub #[← a.toExpr nameQTy vars, ← b.toExpr nameQTy vars]

private structure AtomEntry where
  fn : Expr
  data : Expr
  reg : Expr
  mkTerm : Expr
  deriving Inhabited

private def mkNameQTy (n Γ : Expr) : Expr :=
  mkAppN (mkConst ``LeanProofs.IPRA.Analysis.NameTactics.NameQ) #[n, Γ]

private def mkNameQMk (n Γ f x reg : Expr) : Expr :=
  mkAppN (mkConst ``LeanProofs.IPRA.Analysis.NameTactics.NameQ.mk) #[n, Γ, f, x, reg]

private def internAtom (ctx : NTContext) (atoms : Array AtomEntry) (nameQTy : Expr)
    (f x reg : Expr) : TacticM (Array AtomEntry × RingAST × Expr) := do
  -- 1. Check matching `(fn, data)` directly.
  for i in [:atoms.size] do
    let a := atoms[i]!
    if (← matchPRFast a.fn f) && (← matchTermWithUser ctx.userSet a.data x) then
      let lhsTerm := mkNameQMk ctx.n ctx.Γ f x reg
      let pf ← mkAppOptM ``Eq.refl #[some nameQTy, some lhsTerm]
      return (atoms, .atom i, pf)
  -- 2. Check data congruence against existing atoms with the same `fn`.
  for i in [:atoms.size] do
    let a := atoms[i]!
    if ← matchPRFast a.fn f then
      if let some hEq ← tryProvePtEq? ctx x a.data then
        let pf ← mkAppOptM ``NameQ.mk_data_congr
          #[some ctx.n, some ctx.Γ, some a.fn, some x, some a.data, some reg, some a.reg, some hEq]
        return (atoms, .atom i, pf)
  -- 3. Intern new atom.
  let idx := atoms.size
  let mkTerm := mkNameQMk ctx.n ctx.Γ f x reg
  let atoms' := atoms.push { fn := f, data := x, reg := reg, mkTerm }
  let pf ← mkAppOptM ``Eq.refl #[some nameQTy, some mkTerm]
  return (atoms', .atom idx, pf)

private partial def translateConstPTm (ctx : NTContext) (allowExtraDelta : Bool)
    (nameQTy : Expr) (atoms : Array AtomEntry) (q : Expr) (reg : Expr) :
    TacticM (Array AtomEntry × RingAST × Expr) := do
  let qP ← peelToHeadWith dataStopSet ctx.userSet false q 2
  let cpf := mkConst ``LeanProofs.IPRA.Analysis.NameTactics.constParamF
  if matchQZero? qP then
    let pf ← mkAppOptM ``NameQ.mk_const_zero #[some ctx.n, some ctx.Γ, some reg]
    return (atoms, .zero, pf)
  if let some qk := matchQOne? qP then
    let th := match qk with | .recip => ``NameQ.mk_const_one_recip | .synth => ``NameQ.mk_const_one_synth
    let pf ← mkAppOptM th #[some ctx.n, some ctx.Γ, some reg]
    return (atoms, .one, pf)
  if let some (a, b) := matchQAdd? qP then
    let ra ← mkAppOptM ``constant_parameter_regular #[some ctx.n, some ctx.Γ, some a]
    let rb ← mkAppOptM ``constant_parameter_regular #[some ctx.n, some ctx.Γ, some b]
    let (at1, astA, pfA) ← translateConstPTm ctx allowExtraDelta nameQTy atoms a ra
    let (at2, astB, pfB) ← translateConstPTm ctx allowExtraDelta nameQTy at1 b rb
    let mks := at2.map (·.mkTerm)
    let eA ← astA.toExpr nameQTy mks
    let eB ← astB.toExpr nameQTy mks
    let pf ← mkAppOptM ``NameQ.mk_const_add_eval
      #[some ctx.n, some ctx.Γ, some a, some b, some reg, some eA, some eB, some pfA, some pfB]
    return (at2, .add astA astB, pf)
  if let some (a, b) := matchQMul? qP then
    let ra ← mkAppOptM ``constant_parameter_regular #[some ctx.n, some ctx.Γ, some a]
    let rb ← mkAppOptM ``constant_parameter_regular #[some ctx.n, some ctx.Γ, some b]
    let (at1, astA, pfA) ← translateConstPTm ctx allowExtraDelta nameQTy atoms a ra
    let (at2, astB, pfB) ← translateConstPTm ctx allowExtraDelta nameQTy at1 b rb
    let mks := at2.map (·.mkTerm)
    let eA ← astA.toExpr nameQTy mks
    let eB ← astB.toExpr nameQTy mks
    let pf ← mkAppOptM ``NameQ.mk_const_mul_eval
      #[some ctx.n, some ctx.Γ, some a, some b, some reg, some eA, some eB, some pfA, some pfB]
    return (at2, .mul astA astB, pf)
  if let some a := matchQNeg? qP then
    let ra ← mkAppOptM ``constant_parameter_regular #[some ctx.n, some ctx.Γ, some a]
    let (at1, astA, pfA) ← translateConstPTm ctx allowExtraDelta nameQTy atoms a ra
    let mks := at1.map (·.mkTerm)
    let eA ← astA.toExpr nameQTy mks
    let pf ← mkAppOptM ``NameQ.mk_const_neg_eval
      #[some ctx.n, some ctx.Γ, some a, some reg, some eA, some pfA]
    return (at1, .neg astA, pf)
  if let some (a, b) := matchQSub? qP then
    let ra ← mkAppOptM ``constant_parameter_regular #[some ctx.n, some ctx.Γ, some a]
    let rb ← mkAppOptM ``constant_parameter_regular #[some ctx.n, some ctx.Γ, some b]
    let (at1, astA, pfA) ← translateConstPTm ctx allowExtraDelta nameQTy atoms a ra
    let (at2, astB, pfB) ← translateConstPTm ctx allowExtraDelta nameQTy at1 b rb
    let mks := at2.map (·.mkTerm)
    let eA ← astA.toExpr nameQTy mks
    let eB ← astB.toExpr nameQTy mks
    let pf ← mkAppOptM ``NameQ.mk_const_sub_eval
      #[some ctx.n, some ctx.Γ, some a, some b, some reg, some eA, some eB, some pfA, some pfB]
    return (at2, .sub astA astB, pf)
  if allowExtraDelta then
    if let some q1 ← unfoldNonStopStep? dataStopSet ctx.userSet qP then
      let q1P ← peelToHeadWith dataStopSet ctx.userSet false q1 2
      if matchQZero? q1P || (matchQOne? q1P).isSome || (matchQAdd? q1P).isSome ||
         (matchQMul? q1P).isSome || (matchQNeg? q1P).isSome || (matchQSub? q1P).isSome then
        return ← translateConstPTm ctx false nameQTy atoms q1P reg
  internAtom ctx atoms nameQTy cpf qP reg

private partial def translateName (ctx : NTContext) (allowExtraDelta : Bool)
    (nameQTy : Expr) (atoms : Array AtomEntry) (f x reg : Expr) (depth : Nat := 32) :
    TacticM (Array AtomEntry × RingAST × Expr) := do
  if depth == 0 then
    return ← internAtom ctx atoms nameQTy f x reg
  -- Pass 1 first (preserving opaque definitions whenever children aren't regular).
  let tryClassified? (extra : Bool) : TacticM (Option (Array AtomEntry × RingAST × Expr)) := do
    let some kind ← classifyNamePair? ctx.userSet extra f x | return none
    match kind with
    | .zero =>
      let pf ← mkAppOptM ``NameQ.mk_zero #[some ctx.n, some ctx.Γ, some x, some reg]
      return some (atoms, .zero, pf)
    | .one =>
      let pf ← mkAppOptM ``NameQ.mk_one #[some ctx.n, some ctx.Γ, some x, some reg]
      return some (atoms, .one, pf)
    | .constParam =>
      return some (← translateConstPTm ctx allowExtraDelta nameQTy atoms x reg)
    | .add a b xa xb =>
      let some ha ← synthPointCN? ctx a xa allowExtraDelta | return none
      let some hb ← synthPointCN? ctx b xb allowExtraDelta | return none
      let (at1, astA, pfA) ← translateName ctx allowExtraDelta nameQTy atoms a xa ha (depth - 1)
      let (at2, astB, pfB) ← translateName ctx allowExtraDelta nameQTy at1 b xb hb (depth - 1)
      let mks := at2.map (·.mkTerm)
      let eA ← astA.toExpr nameQTy mks
      let eB ← astB.toExpr nameQTy mks
      let pf ← mkAppOptM ``NameQ.mk_add_eval
        #[some ctx.n, some ctx.Γ, some a, some b, some xa, some xb,
          some ha, some hb, some reg, some eA, some eB, some pfA, some pfB]
      return some (at2, .add astA astB, pf)
    | .mul a b xa xb =>
      let some ha ← synthPointCN? ctx a xa allowExtraDelta | return none
      let some hb ← synthPointCN? ctx b xb allowExtraDelta | return none
      let (at1, astA, pfA) ← translateName ctx allowExtraDelta nameQTy atoms a xa ha (depth - 1)
      let (at2, astB, pfB) ← translateName ctx allowExtraDelta nameQTy at1 b xb hb (depth - 1)
      let mks := at2.map (·.mkTerm)
      let eA ← astA.toExpr nameQTy mks
      let eB ← astB.toExpr nameQTy mks
      let pf ← mkAppOptM ``NameQ.mk_mul_eval
        #[some ctx.n, some ctx.Γ, some a, some b, some xa, some xb,
          some ha, some hb, some reg, some eA, some eB, some pfA, some pfB]
      return some (at2, .mul astA astB, pf)
    | .neg a xa =>
      let some ha ← synthPointCN? ctx a xa allowExtraDelta | return none
      let (at1, astA, pfA) ← translateName ctx allowExtraDelta nameQTy atoms a xa ha (depth - 1)
      let mks := at1.map (·.mkTerm)
      let eA ← astA.toExpr nameQTy mks
      let pf ← mkAppOptM ``NameQ.mk_neg_eval
        #[some ctx.n, some ctx.Γ, some a, some xa, some ha, some reg, some eA, some pfA]
      return some (at1, .neg astA, pf)
    | .diff a b xa xb =>
      let some ha ← synthPointCN? ctx a xa allowExtraDelta | return none
      let some hb ← synthPointCN? ctx b xb allowExtraDelta | return none
      let (at1, astA, pfA) ← translateName ctx allowExtraDelta nameQTy atoms a xa ha (depth - 1)
      let (at2, astB, pfB) ← translateName ctx allowExtraDelta nameQTy at1 b xb hb (depth - 1)
      let mks := at2.map (·.mkTerm)
      let eA ← astA.toExpr nameQTy mks
      let eB ← astB.toExpr nameQTy mks
      let pf ← mkAppOptM ``NameQ.mk_diff_eval
        #[some ctx.n, some ctx.Γ, some a, some b, some xa, some xb,
          some ha, some hb, some reg, some eA, some eB, some pfA, some pfB]
      return some (at2, .sub astA astB, pf)
    | .cut .. => return none
  if let some res ← tryClassified? false then
    return res
  if allowExtraDelta then
    if let some res ← tryClassified? true then
      return res
  -- Keep partial/unexpanded node as an opaque `NameQ` atom.
  internAtom ctx atoms nameQTy f x reg

private def isRatOrKnownConst (ctx : NTContext) (atoms : Array AtomEntry) (t : Expr) :
    MetaM Bool := do
  let tP ← peelToHeadWith dataStopSet ctx.userSet false t 2
  if matchQZero? tP || (matchQOne? tP).isSome || (matchQAdd? tP).isSome ||
     (matchQMul? tP).isSome || (matchQNeg? tP).isSome || (matchQSub? tP).isSome then
    return true
  let cpf := mkConst ``LeanProofs.IPRA.Analysis.NameTactics.constParamF
  for a in atoms do
    if (← matchPRFast a.fn cpf) && (← matchTermWithUser ctx.userSet a.data tP) then
      return true
  return false

private def trySolveCleanNameQ (numAtoms : Nat)
    (eqAsts : Array (RingAST × RingAST × Expr)) (lhsAst rhsAst : RingAST) :
    TacticM (Option Expr) := do
  let origGoals ← getGoals
  let st ← saveState
  try
    let propTy ← withLocalDeclD `_nR (mkSort Level.one) fun R => do
      let crTy ← mkAppM ``CommRing #[R]
      withLocalDecl `_nCR .instImplicit crTy fun cr => do
        let rec buildForall (i : Nat) (fvars : Array Expr) : MetaM Expr := do
          if i < numAtoms then
            withLocalDeclD (Name.mkSimple s!"_nx{i}") R fun x => do
              mkForallFVars #[x] (← buildForall (i + 1) (fvars.push x))
          else
            let lhsE ← lhsAst.toExpr R fvars
            let rhsE ← rhsAst.toExpr R fvars
            let body ← mkEq lhsE rhsE
            let mut acc := body
            for revIdx in [:eqAsts.size] do
              let idx := eqAsts.size - 1 - revIdx
              let (eL_ast, eR_ast, _) := eqAsts[idx]!
              let eqTy ← mkEq (← eL_ast.toExpr R fvars) (← eR_ast.toExpr R fvars)
              let hNm := Name.mkSimple s!"_nh{idx}"
              acc := mkForall hNm .default eqTy acc
            pure acc
        mkForallFVars #[R, cr] (← buildForall 0 #[])
    let auxM ← mkFreshExprMVar propTy
    let (_, innerG) ← auxM.mvarId!.intros
    setGoals [innerG]
    if lhsAst == rhsAst then
      try
        evalTactic (← `(tactic| with_reducible rfl))
        if (← getGoals).isEmpty then
          let res ← instantiateMVars auxM
          setGoals origGoals
          return some res
      catch _ => pure ()
    let st2 ← saveState
    try
      evalTactic (← `(tactic| ring1))
      if (← getGoals).isEmpty then
        let res ← instantiateMVars auxM
        setGoals origGoals
        return some res
    catch _ => pure ()
    restoreState st2
    -- Clean context: keep only `NameQ` atom vars, `InstImplicit`, and our `_nh*` equations.
    let cleanG ← innerG.withContext do
      let lctx ← getLCtx
      let mut dropIds : Array FVarId := #[]
      for ldecl in lctx do
        if !ldecl.isImplementationDetail && !ldecl.binderInfo.isInstImplicit then
          let keepHyp := eqAsts.size > 0 && ldecl.userName.toString.startsWith "_nh"
          if !keepHyp then
            if (← isProp ldecl.type) && (← isClass? ldecl.type).isNone then
              dropIds := dropIds.push ldecl.fvarId
      innerG.tryClearMany dropIds
    setGoals [cleanG]
    evalTactic (← `(tactic|
      grind (ematch := 0) (splits := 0) (linarith := false) (lia := false)
        (order := false) (ac := false) (ringSteps := 20000)))
    if (← getGoals).isEmpty then
      let res ← instantiateMVars auxM
      setGoals origGoals
      return some res
  catch _ =>
    pure ()
  restoreState st
  setGoals origGoals
  return none

private def solveNameRingAttempt (ctx : NTContext) (goal : MVarId) (isDiag : Bool)
    (F G x y : Expr) (hf hg : Expr) (allowExtraDelta : Bool) : TacticM Bool := do
  let nameQTy := mkNameQTy ctx.n ctx.Γ
  let mut atoms : Array AtomEntry := #[]
  let (at1, lhsAst, lhsPf) ← translateName ctx allowExtraDelta nameQTy atoms F x hf
  atoms := at1
  let (at2, rhsAst, rhsPf) ← translateName ctx allowExtraDelta nameQTy atoms G y hg
  atoms := at2
  let mut eqAsts : Array (RingAST × RingAST × Expr) := #[]
  -- Lift `crossHints`.
  for (f1, f2, x1, x2, pfCross) in ctx.crossHints do
    let pfL ← mkAppOptM ``pointCN_of_cross_left
      #[some ctx.n, some ctx.Γ, some f1, some f2, some x1, some x2, some pfCross]
    let pfR ← mkAppOptM ``pointCN_of_cross_right
      #[some ctx.n, some ctx.Γ, some f1, some f2, some x1, some x2, some pfCross]
    let (aA, ast1, eq1) ← translateName ctx allowExtraDelta nameQTy atoms f1 x1 pfL
    atoms := aA
    let (aB, ast2, eq2) ← translateName ctx allowExtraDelta nameQTy atoms f2 x2 pfR
    atoms := aB
    if ast1 != ast2 then
      let mks := atoms.map (·.mkTerm)
      let e1 ← ast1.toExpr nameQTy mks
      let e2 ← ast2.toExpr nameQTy mks
      let qEq ← mkAppOptM ``NameQ.mk_eq_of_cross
        #[some ctx.n, some ctx.Γ, some f1, some f2, some x1, some x2,
          some pfL, some pfR, some pfCross, some e1, some e2, some eq1, some eq2]
      eqAsts := eqAsts.push (ast1, ast2, qEq)
  -- Lift `diagHints` whose endpoints are regular.
  for (f1, f2, x1, x2, pfDiag) in ctx.diagHints do
    if let (some pfL, some pfR) :=
        (← synthPointCN? ctx f1 x1 allowExtraDelta, ← synthPointCN? ctx f2 x2 allowExtraDelta) then
      let pfCross ← mkAppOptM ``nt_diag_to_cross
        #[some ctx.n, some ctx.Γ, some f1, some f2, some x1, some x2, some pfL, some pfR, some pfDiag]
      let (aA, ast1, eq1) ← translateName ctx allowExtraDelta nameQTy atoms f1 x1 pfL
      atoms := aA
      let (aB, ast2, eq2) ← translateName ctx allowExtraDelta nameQTy atoms f2 x2 pfR
      atoms := aB
      if ast1 != ast2 then
        let mks := atoms.map (·.mkTerm)
        let e1 ← ast1.toExpr nameQTy mks
        let e2 ← ast2.toExpr nameQTy mks
        let qEq ← mkAppOptM ``NameQ.mk_eq_of_cross
          #[some ctx.n, some ctx.Γ, some f1, some f2, some x1, some x2,
            some pfL, some pfR, some pfCross, some e1, some e2, some eq1, some eq2]
        eqAsts := eqAsts.push (ast1, ast2, qEq)
  -- Lift relevant `PTm` equalities into `constParamF` `NameQ` equations.
  for (s, t, hEq) in ctx.eqHints do
    let isExplicit := ctx.explicitEqHints.any fun (es, et, _) => es == s && et == t
    if isExplicit || (← isRatOrKnownConst ctx atoms s) || (← isRatOrKnownConst ctx atoms t) then
      let rS ← mkAppOptM ``constant_parameter_regular #[some ctx.n, some ctx.Γ, some s]
      let rT ← mkAppOptM ``constant_parameter_regular #[some ctx.n, some ctx.Γ, some t]
      let (aA, ast1, eq1) ← translateConstPTm ctx allowExtraDelta nameQTy atoms s rS
      atoms := aA
      let (aB, ast2, eq2) ← translateConstPTm ctx allowExtraDelta nameQTy atoms t rT
      atoms := aB
      if ast1 != ast2 then
        let mks := atoms.map (·.mkTerm)
        let e1 ← ast1.toExpr nameQTy mks
        let e2 ← ast2.toExpr nameQTy mks
        let qEq ← mkAppOptM ``NameQ.mk_eq_of_const_eq
          #[some ctx.n, some ctx.Γ, some s, some t, some hEq, some e1, some e2, some eq1, some eq2]
        eqAsts := eqAsts.push (ast1, ast2, qEq)
  let some lamPf ← trySolveCleanNameQ atoms.size eqAsts lhsAst rhsAst | return false
  let mks := atoms.map (·.mkTerm)
  let crInst ← mkAppOptM ``LeanProofs.IPRA.Analysis.NameTactics.NameQ.instCommRing #[some ctx.n, some ctx.Γ]
  let mut applied := mkAppN lamPf (#[nameQTy, crInst] ++ mks)
  applied := mkAppN applied (eqAsts.map (·.2.2))
  let lhsE ← lhsAst.toExpr nameQTy mks
  let rhsE ← rhsAst.toExpr nameQTy mks
  let finalCross ← mkAppOptM ``NameQ.cross_of_eval
    #[some ctx.n, some ctx.Γ, some F, some G, some x, some y,
      some hf, some hg, some lhsE, some rhsE, some lhsPf, some rhsPf, some applied]
  if isDiag then
    goal.assign (← mkAppOptM ``nt_cross_to_diag
      #[some ctx.n, some ctx.Γ, some F, some G, some x, some y, some finalCross])
  else
    goal.assign finalCross
  return true

private def solveNameRingGoal (ctx : NTContext) (goal : MVarId) : TacticM Unit := do
  let leaves ← splitPrfConjGoals ctx goal
  for lg in leaves do
    let (_, _, φ) ← parsePrfGoal lg
    let peeled ← lg.withContext (peelGoalFormula φ ctx.userSet)
    let (isDiag, F, G, x, y) ←
      if let some q := matchCross? peeled then pure (false, q.1, q.2.1, q.2.2.1, q.2.2.2)
      else if let some q := matchDiag? peeled then pure (true, q.1, q.2.1, q.2.2.1, q.2.2.2)
      else lg.withContext do
        throwError "ipra_name_ring: expected `crossEquivalent` or `diagonalEquivalent` goal, got `{φ}`"
    lg.withContext do
      if isDiag && (← matchPRFast F G) && (← matchTermWithUser ctx.userSet x y) then
        lg.assign (← mkAppOptM ``nt_diag_refl #[some ctx.n, some ctx.Γ, some F, some x])
      else
        let mut solvedSame := false
        if (← matchPRFast F G) && (← matchTermWithUser ctx.userSet x y) then
          if let some hf ← synthPointCN? ctx F x true then
            lg.assign (← mkAppOptM ``nt_cross_refl #[some ctx.n, some ctx.Γ, some F, some x, some hf])
            solvedSame := true
        if !solvedSame then
          let some hf ← synthPointCN? ctx F x true
            | do
                let miss := (← findMissingAtom? ctx F x).getD (F, x)
                throwError "ipra_name_ring: could not synthesize left `pointCN ({miss.1}) ({miss.2})`"
          let some hg ← synthPointCN? ctx G y true
            | do
                let miss := (← findMissingAtom? ctx G y).getD (G, y)
                throwError "ipra_name_ring: could not synthesize right `pointCN ({miss.1}) ({miss.2})`"
          if ← solveNameRingAttempt ctx lg isDiag F G x y hf hg false then
            pure ()
          else if ← solveNameRingAttempt ctx lg isDiag F G x y hf hg true then
            pure ()
          else
            throwError "ipra_name_ring: failed to derive ring equivalence between `{F}` at `{x}` and `{G}` at `{y}`"

/-! ### Tactic 4: `ipra_name_envelope` & `ipra_name_samples` -/

private def tryAutoCloseSampleEq (ctx : NTContext) (subG : MVarId) : TacticM Bool := do
  let st ← saveState
  let origGoals ← getGoals
  try
    let (sn, sΓ, sφ) ← parsePrfGoal subG
    let some (lhs, rhs) := matchFmEq? sφ | return false
    let simplifySample (e : Expr) : TacticM (Option (Expr × Expr)) := do
      if let some (fn, p, ax) := matchAp2? e then
        let fnP ← peelToHeadWith prStopSet ctx.userSet false fn 2
        if fnP.isConstOf ``LeanProofs.IPRA.Analysis.GaussianNameRingLaws.zeroF then
          let qz := mkApp (mkConst ``LeanProofs.IPRA.Analysis.GaussianRationalHorner.qzero) sn
          return some (qz, ← mkAppOptM ``zero_at #[some sn, some sΓ, some p, some ax])
        if fnP.isConstOf ``LeanProofs.IPRA.Analysis.GaussianNameRingLaws.oneF then
          let qo := mkApp (mkConst ``LeanProofs.IPRA.Analysis.GaussianRationalReciprocal.qone) sn
          return some (qo, ← mkAppOptM ``one_at #[some sn, some sΓ, some p, some ax])
        if ← isConstParamF ctx.userSet fnP then
          return some (ax, ← mkAppOptM ``constant_parameter_at #[some sn, some sΓ, some p, some ax])
      return none
    let lRed? ← subG.withContext (simplifySample lhs)
    let rRed? ← subG.withContext (simplifySample rhs)
    let lT := match lRed? with | some (t, _) => t | none => lhs
    let rT := match rRed? with | some (t, _) => t | none => rhs
    let pfMid? : Option Expr ← subG.withContext do
      let innerCtx := { ctx with n := sn, Γ := sΓ }
      if ← matchTermFast lT rT then
        return some (← mkAppOptM ``nt_eq_refl #[some sn, some sΓ, some lT])
      let origG ← getGoals
      let mEq ← mkFreshExprMVar (← mkPrfTy sn sΓ (← mkFmEqTy sn lT rT))
      let mut gEq := mEq.mvarId!
      let mut eqIds : Array Ident := #[]
      for idx in [:ctx.explicitEqHints.size] do
        let (_, _, pfE) := ctx.explicitEqHints[idx]!
        let pfE' := (← collectHypProofs? pfE sn sΓ).getD pfE
        let tyE ← gEq.withContext do instantiateMVars (← inferType pfE')
        if (← parsePrfExpr? tyE).isSome then
          let nm := Name.mkSimple s!"_nt_seq_{idx}"
          let g1 ← gEq.assert nm tyE pfE'
          let (_, g2) ← g1.intro1P
          gEq := g2
          eqIds := eqIds.push (mkIdent nm)
      setGoals [gEq]
      try
        if eqIds.isEmpty then
          if ctx.userLs.isEmpty then
            evalTactic (← `(tactic| ipra_congr!))
          else
            let ls := ctx.userLs
            evalTactic (← `(tactic| ipra_congr! using [$ls,*]))
        else
          if ctx.userLs.isEmpty then
            evalTactic (← `(tactic| ipra_congr! with [$eqIds,*]))
          else
            let ls := ctx.userLs
            evalTactic (← `(tactic| ipra_congr! with [$eqIds,*] using [$ls,*]))
        if (← getGoals).isEmpty then
          setGoals origG
          return some (← instantiateMVars mEq)
      catch _ => pure ()
      setGoals origG
      if (lRed?.isNone && rRed?.isNone) then
        return ← tryProvePtEq? innerCtx lT rT
      return none
    if let some pfMid := pfMid? then
      let pf ← subG.withContext do
        let pL ← match lRed? with
          | some (_, pfL) => pure pfL
          | none => mkAppOptM ``nt_eq_refl #[some sn, some sΓ, some lhs]
        let pR ← match rRed? with
          | some (_, pfR) => mkAppOptM ``nt_eq_symm #[some sn, some sΓ, some rhs, some rT, some pfR]
          | none => mkAppOptM ``nt_eq_refl #[some sn, some sΓ, some rhs]
        let p1 ← mkAppOptM ``nt_eq_trans #[some sn, some sΓ, some lhs, some lT, some rT, some pL, some pfMid]
        mkAppOptM ``nt_eq_trans #[some sn, some sΓ, some lhs, some rT, some rhs, some p1, some pR]
      subG.withContext do subG.assign pf
      setGoals origGoals
      return true
  catch _ =>
    pure ()
  restoreState st
  setGoals origGoals
  return false

private def solveEnvelopeGoal (ctx : NTContext) (goal : MVarId) (kOpt? : Option Term)
    (samplesOnly : Bool) : TacticM (Array MVarId) := do
  let (n, Γ, φ) ← parsePrfGoal goal
  let peeled ← goal.withContext (peelGoalFormula φ ctx.userSet)
  let some (f, g, x, y) := matchCross? peeled
    | goal.withContext do throwError "ipra_name_envelope: expected `crossEquivalent` goal, got `{φ}`"
  let (hf, hg) ← goal.withContext do
    let some hf ← synthPointCN? ctx f x true
      | do
          let miss := (← findMissingAtom? ctx f x).getD (f, x)
          throwError "ipra_name_envelope: could not synthesize left `pointCN ({miss.1}) ({miss.2})`"
    let some hg ← synthPointCN? ctx g y true
      | do
          let miss := (← findMissingAtom? ctx g y).getD (g, y)
          throwError "ipra_name_envelope: could not synthesize right `pointCN ({miss.1}) ({miss.2})`"
    pure (hf, hg)
  if let some kStx := kOpt? then
    let K ← goal.withContext do
      let ptmTy ← mkAppOptM ``LeanProofs.ConciseIPRA.PTm #[some n]
      elabTerm kStx (some ptmTy)
    let subG ← goal.withContext do
      let pfHead ← mkAppOptM ``cross_of_diagonal_envelope
        #[some n, some Γ, some f, some g, some x, some y, some K, some hf, some hg]
      let .forallE _ subTy _ _ ← inferType pfHead
        | throwError "ipra_name_envelope: internal error constructing envelope subgoal"
      let subM ← mkFreshExprMVar subTy
      goal.assign (mkApp pfHead subM)
      pure subM.mvarId!
    return #[subG]
  -- If `ipra_name_envelope` (no `K`), first check diagonal / pointwise hypotheses in context.
  if !samplesOnly then
    for (hf0, hg0, hx0, hy0, K0, pf0) in ctx.rawDiagHints do
      if (← goal.withContext (matchPRFast hf0 f)) && (← goal.withContext (matchPRFast hg0 g)) &&
         (← goal.withContext (matchTermFast hx0 x)) && (← goal.withContext (matchTermFast hy0 y)) then
        goal.withContext do
          goal.assign (← mkAppOptM ``nt_cross_of_rawDiagonal
            #[some n, some Γ, some f, some g, some x, some y, some K0, some hf, some hg, some pf0])
        return #[]
    for (hf0, hg0, hx0, hy0, pf0) in ctx.diagHints do
      if (← goal.withContext (matchPRFast hf0 f)) && (← goal.withContext (matchPRFast hg0 g)) &&
         (← goal.withContext (matchTermFast hx0 x)) && (← goal.withContext (matchTermFast hy0 y)) then
        goal.withContext do
          goal.assign (← mkAppOptM ``nt_diag_to_cross
            #[some n, some Γ, some f, some g, some x, some y, some hf, some hg, some pf0])
        return #[]
    for (hf0, hg0, hx0, hy0, pf0) in ctx.pwEqHints do
      if (← goal.withContext (matchPRFast hf0 f)) && (← goal.withContext (matchPRFast hg0 g)) &&
         (← goal.withContext (matchTermFast hx0 x)) && (← goal.withContext (matchTermFast hy0 y)) then
        goal.withContext do
          goal.assign (← mkAppOptM ``nt_cross_of_all_sample_eq
            #[some n, some Γ, some f, some g, some x, some y, some hf, some hg, some pf0])
        return #[]
  -- Otherwise reduce via `cross_of_sample_eq` and attempt sample-equality closure.
  let subG ← goal.withContext do
    let pfHead ← mkAppOptM ``cross_of_sample_eq
      #[some n, some Γ, some f, some g, some x, some y, some hf, some hg]
    let .forallE _ subTy _ _ ← inferType pfHead
      | throwError "ipra_name_envelope: internal error constructing sample-equality subgoal"
    let subM ← mkFreshExprMVar subTy
    goal.assign (mkApp pfHead subM)
    pure subM.mvarId!
  if ← tryAutoCloseSampleEq ctx subG then
    return #[]
  return #[subG]

/-! ### Tactic 5: `ipra_name_eval` -/

private def matchTwoExpr? (e : Expr) : MetaM (Option Unit) := do
  let eW ← withTransparency .reducible (whnfCore (← instantiateMVars e))
  if eW.isAppOfArity ``LeanProofs.IPRA.two 1 || natLitVal? eW == some 2 then
    return some ()
  return none

private def matchAddOfUnits? (ctx : NTContext) (e s t : Expr) : MetaM Bool := do
  let eW ← withTransparency .reducible (whnfCore (← instantiateMVars e))
  if eW.isAppOfArity ``HAdd.hAdd 6 then
    let args := eW.getAppArgs
    if let (some s', some t') := (matchUnit? args[4]!, matchUnit? args[5]!) then
      if (← matchTermFast s' s) && (← matchTermFast t' t) then
        return true
  let us ← mkAppOptM ``LeanProofs.IPRA.Analysis.GaussianCoefficientNameBounds.unit #[some ctx.n, some s]
  let ut ← mkAppOptM ``LeanProofs.IPRA.Analysis.GaussianCoefficientNameBounds.unit #[some ctx.n, some t]
  let sumU ← mkAppM ``HAdd.hAdd #[us, ut]
  matchTermFast e sumU

private def matchMulOfUnits? (ctx : NTContext) (e s t : Expr) : MetaM Bool := do
  let eW ← withTransparency .reducible (whnfCore (← instantiateMVars e))
  if eW.isAppOfArity ``HMul.hMul 6 then
    let args := eW.getAppArgs
    if let (some s', some t') := (matchUnit? args[4]!, matchUnit? args[5]!) then
      if (← matchTermFast s' s) && (← matchTermFast t' t) then
        return true
  let us ← mkAppOptM ``LeanProofs.IPRA.Analysis.GaussianCoefficientNameBounds.unit #[some ctx.n, some s]
  let ut ← mkAppOptM ``LeanProofs.IPRA.Analysis.GaussianCoefficientNameBounds.unit #[some ctx.n, some t]
  let mulU ← mkAppM ``HMul.hMul #[us, ut]
  matchTermFast e mulU

private def synthesizeCrossForEval? (ctx : NTContext) (f g x y : Expr) : TacticM (Option Expr) := do
  let (nodes, adj) ← buildChainGraph ctx #[(f, x), (g, y)]
  if let some res ← proveChain? ctx f g x y nodes adj then
    return some res
  let some hf ← synthPointCN? ctx f x true | return none
  let some hg ← synthPointCN? ctx g y true | return none
  let tempM ← mkFreshExprMVar (← mkPrfTy ctx.n ctx.Γ (mkCrossExpr ctx.n f g x y))
  if ← solveNameRingAttempt ctx tempM.mvarId! false f g x y hf hg false then
    return some (← instantiateMVars tempM)
  if ← solveNameRingAttempt ctx tempM.mvarId! false f g x y hf hg true then
    return some (← instantiateMVars tempM)
  return none

private def solveEvalGoal (ctx : NTContext) (goal : MVarId) : TacticM Unit := do
  let (n, Γ, φ) ← parsePrfGoal goal
  let peeled ← goal.withContext (peelGoalFormula φ ctx.userSet)
  goal.withContext do
    -- Case 1: `distanceBounded ...`
    if let some (lhs, rhs, A, B) := matchDistanceBounded? peeled then
      if let (some (f, s, x), some (g, t, y)) := (matchAp2? lhs, matchAp2? rhs) then
        -- 1a. `cross_at` / `point_at` with `(unit s + unit t, unit s * unit t)`
        if (← matchAddOfUnits? ctx A s t) && (← matchMulOfUnits? ctx B s t) then
          if (← matchPRFast f g) && (← matchTermFast x y) then
            if let some hf ← synthPointCN? ctx f x true then
              goal.assign (← mkAppOptM ``point_at #[some n, some Γ, some f, some x, some s, some t, some hf])
              return ()
          if let some hCross ← synthesizeCrossForEval? ctx f g x y then
            goal.assign (← mkAppOptM ``cross_at
              #[some n, some Γ, some f, some g, some x, some y, some s, some t, some hCross])
            return ()
        -- 1b. Same-clock `diagonal_at` / `cross_diagonal_at` / `point_at_later` (`two`, `unit t`)
        if (← matchTwoExpr? A).isSome then
          if let some bUnit := matchUnit? B then
            if ← matchTermFast bUnit t then
              if (← matchTermFast s t) then
                for (df, dg, dx, dy, hDiag) in ctx.diagHints do
                  if (← matchPRFast df f) && (← matchPRFast dg g) &&
                     (← matchTermFast dx x) && (← matchTermFast dy y) then
                    goal.assign (← mkAppOptM ``diagonal_at
                      #[some n, some Γ, some f, some g, some x, some y, some t, some hDiag])
                    return ()
                if let some hCross ← synthesizeCrossForEval? ctx f g x y then
                  goal.assign (← mkAppOptM ``cross_diagonal_at
                    #[some n, some Γ, some f, some g, some x, some y, some t, some hCross])
                  return ()
              if (← matchPRFast f g) && (← matchTermFast x y) then
                if let some hf ← synthPointCN? ctx f x true then
                  for (la, lb, hle) in ctx.leHints do
                    if (← matchTermFast la t) && (← matchTermFast lb s) then
                      goal.assign (← mkAppOptM ``point_at_later
                        #[some n, some Γ, some f, some x, some t, some s, some hf, some hle])
                      return ()
      -- 1c. Operation sample errors (`add_sample_error`, `multiply_sample_error`, `negative_sample_error`, `diff_sample_error`)
      if let some (fn, k, d) := matchAp2? lhs then
        if let some bUnit := matchUnit? B then
          if ← matchTermFast bUnit k then
            if let some kind ← classifyNamePair? ctx.userSet true fn d then
              match kind with
              | .add f1 f2 x1 x2 =>
                if (matchQSub? rhs).isSome then
                  let f2P ← peelToHeadWith prStopSet ctx.userSet false f2 2
                  let x2P ← peelToHeadWith dataStopSet ctx.userSet false x2 2
                  if f2P.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianNameRingLaws.negativeF 1 &&
                     x2P.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianNameRingLaws.negativeData 2 then
                    let g2 := f2P.getAppArgs[0]!
                    let y2 := x2P.getAppArgs[1]!
                    let h1? ← synthPointCN? ctx f1 x1 true
                    let h2? ← synthPointCN? ctx g2 y2 true
                    if let (some h1, some h2) := (h1?, h2?) then
                      goal.assign (← mkAppOptM ``diff_sample_error
                        #[some n, some Γ, some f1, some g2, some x1, some y2, some k, some h1, some h2])
                      return ()
                let some h1 ← synthPointCN? ctx f1 x1 true
                  | throwError "ipra_name_eval: missing input regularity for `add_sample_error`"
                let some h2 ← synthPointCN? ctx f2 x2 true
                  | throwError "ipra_name_eval: missing input regularity for `add_sample_error`"
                goal.assign (← mkAppOptM ``add_sample_error
                  #[some n, some Γ, some f1, some f2, some x1, some x2, some k, some h1, some h2])
                return ()
              | .mul f1 f2 x1 x2 =>
                let some h1 ← synthPointCN? ctx f1 x1 true
                  | throwError "ipra_name_eval: missing input regularity for `multiply_sample_error`"
                let some h2 ← synthPointCN? ctx f2 x2 true
                  | throwError "ipra_name_eval: missing input regularity for `multiply_sample_error`"
                goal.assign (← mkAppOptM ``multiply_sample_error
                  #[some n, some Γ, some f1, some f2, some x1, some x2, some k, some h1, some h2])
                return ()
              | .neg f1 x1 =>
                let some h1 ← synthPointCN? ctx f1 x1 true
                  | throwError "ipra_name_eval: missing input regularity for `negative_sample_error`"
                goal.assign (← mkAppOptM ``negative_sample_error
                  #[some n, some Γ, some f1, some x1, some k, some h1])
                return ()
              | .diff f1 f2 x1 x2 =>
                let some h1 ← synthPointCN? ctx f1 x1 true
                  | throwError "ipra_name_eval: missing input regularity for `diff_sample_error`"
                let some h2 ← synthPointCN? ctx f2 x2 true
                  | throwError "ipra_name_eval: missing input regularity for `diff_sample_error`"
                goal.assign (← mkAppOptM ``diff_sample_error
                  #[some n, some Γ, some f1, some f2, some x1, some x2, some k, some h1, some h2])
                return ()
              | _ => pure ()
    -- Case 2: `bounded (ap2 f s x) (U f x) one`
    if let some (q, A, _) := matchBounded? peeled then
      if let some (f, s, x) := matchAp2? q then
        if A.isAppOfArity ``LeanProofs.IPRA.Analysis.GaussianNameBounds.U 3 then
          let ua := A.getAppArgs
          if (← matchPRFast ua[1]! f) && (← matchTermFast ua[2]! x) then
            let some hf ← synthPointCN? ctx f x true
              | throwError "ipra_name_eval: missing `pointCN` for `sample_bound`"
            goal.assign (← mkAppOptM ``sample_bound
              #[some n, some Γ, some f, some x, some s, some hf])
            return ()
    -- Case 3: `canonical (ap2 ...)`
    if let some q := matchCanonical? peeled then
      if let some (fn, k, d) := matchAp2? q then
        if let some kind ← classifyNamePair? ctx.userSet true fn d then
          match kind with
          | .add f1 f2 x1 x2 =>
            goal.assign (← mkAppOptM ``add_canonical
              #[some n, some Γ, some f1, some f2, some x1, some x2, some k])
            return ()
          | .mul f1 f2 x1 x2 =>
            goal.assign (← mkAppOptM ``multiply_canonical
              #[some n, some Γ, some f1, some f2, some x1, some x2, some k])
            return ()
          | .neg f1 x1 =>
            goal.assign (← mkAppOptM ``negative_canonical
              #[some n, some Γ, some f1, some x1, some k])
            return ()
          | .diff f1 f2 x1 x2 =>
            let negF2 := mkApp (mkConst ``LeanProofs.IPRA.Analysis.GaussianNameRingLaws.negativeF) f2
            let negX2 := mkAppN (mkConst ``LeanProofs.IPRA.Analysis.GaussianNameRingLaws.negativeData) #[n, x2]
            goal.assign (← mkAppOptM ``add_canonical
              #[some n, some Γ, some f1, some negF2, some x1, some negX2, some k])
            return ()
          | .cut f1 l1 x1 =>
            goal.assign (← mkAppOptM ``GaussianFastValueCut.name_canonical
              #[some n, some Γ, some f1, some l1, some x1, some k])
            return ()
          | _ => pure ()
    -- Case 4: `ap2 zeroF/oneF/constParamF k x ≐ q`
    if let some (lhs, _) := matchFmEq? peeled then
      if let some (fn, k, d) := matchAp2? lhs then
        let fnP ← peelToHeadWith prStopSet ctx.userSet false fn 2
        if fnP.isConstOf ``LeanProofs.IPRA.Analysis.GaussianNameRingLaws.zeroF then
          goal.assign (← mkAppOptM ``zero_at #[some n, some Γ, some k, some d])
          return ()
        if fnP.isConstOf ``LeanProofs.IPRA.Analysis.GaussianNameRingLaws.oneF then
          goal.assign (← mkAppOptM ``one_at #[some n, some Γ, some k, some d])
          return ()
        if ← isConstParamF ctx.userSet fnP then
          goal.assign (← mkAppOptM ``constant_parameter_at #[some n, some Γ, some k, some d])
          return ()
    throwError "ipra_name_eval: goal `{φ}` did not match any supported evaluation bridge"

end MetaEngine

end LeanProofs.IPRA.Analysis.NameTactics

/-! ## Section 3: Public User-Facing Tactics -/

open Lean Elab Tactic Meta
open LeanProofs.IPRA.Analysis.NameTactics

/-- `ipra_name_regular (with [h₁, …])? (using [d₁, …])?`:
derive `Γ ⊢[PRAAx] pointCN f x` (and `input`, `tripleInput`, `⋏`/`∧` conjunctions)
structurally across name arithmetic, differences, cuts, `crossEquivalent` endpoints,
and data congruence. -/
syntax "ipra_name_regular" (" with " "[" term,* "]")? (" using " "[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

/-- `ipra_name_chain (with [h₁, …])? (using [d₁, …])?` (alias `ipra_name_eq`):
derive `crossEquivalent f g x y` and `diagonalEquivalent f g x y` via BFS equivalence
closure, `0`/`1` clusters, `cross_data_congr`, and premise-free structural congruence. -/
syntax "ipra_name_chain" (" with " "[" term,* "]")? (" using " "[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
syntax "ipra_name_eq" (" with " "[" term,* "]")? (" using " "[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

/-- `ipra_name_ring (with [h₁, …])? (using [d₁, …])?`:
derive `crossEquivalent f g x y` and `diagonalEquivalent f g x y` modulo the commutative
ring quotient `NameQ Γ` and harvested name/rational ideal-membership equations. -/
syntax "ipra_name_ring" (" with " "[" term,* "]")? (" using " "[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

/-- `ipra_name_envelope (K)? (with [h₁, …])? (using [d₁, …])?` (alias `ipra_name_samples`):
close `crossEquivalent f g x y` from harvested `rawDiagonal`/`diagonalRate`/
`diagonalEquivalent`/`pointwiseEqual`, or discharge both `pointCN` premises and
reduce to a single clean shifted distance envelope (`K`) or sample equality subgoal. -/
syntax "ipra_name_envelope" (term)? (" with " "[" term,* "]")? (" using " "[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
syntax "ipra_name_samples" (" with " "[" term,* "]")? (" using " "[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

/-- `ipra_name_eval (with [h₁, …])? (using [d₁, …])?`:
discharge observation and sample-error bridges (`cross_at`, `point_at`,
`cross_diagonal_at`, `diagonal_at`, `point_at_later`, `add_sample_error`,
`multiply_sample_error`, `negative_sample_error`, `diff_sample_error`, `sample_bound`,
`*_canonical`, `zero_at`, `one_at`, `constant_parameter_at`). -/
syntax "ipra_name_eval" (" with " "[" term,* "]")? (" using " "[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

elab_rules : tactic
  | `(tactic| ipra_name_regular $[with [$hs,*]]? $[using [$ls,*]]?) => do
    let w := hs.map (·.getElems)
    let simpLs := match ls with | some ls => ls.getElems | none => #[]
    let goal :: rest ← getGoals | throwNoGoalsToBeSolved
    let leaves ← splitMetaAndGoals goal
    for g in leaves do
      let ctx ← buildNTContext g w simpLs
      solveRegularGoal ctx g
    setGoals rest

  | `(tactic| ipra_name_chain $[with [$hs,*]]? $[using [$ls,*]]?) => do
    let w := hs.map (·.getElems)
    let simpLs := match ls with | some ls => ls.getElems | none => #[]
    let goal :: rest ← getGoals | throwNoGoalsToBeSolved
    let leaves ← splitMetaAndGoals goal
    for g in leaves do
      let ctx ← buildNTContext g w simpLs
      solveChainGoal ctx g
    setGoals rest

  | `(tactic| ipra_name_eq $[with [$hs,*]]? $[using [$ls,*]]?) => do
    evalTactic (← `(tactic| ipra_name_chain $[with [$hs,*]]? $[using [$ls,*]]?))

  | `(tactic| ipra_name_ring $[with [$hs,*]]? $[using [$ls,*]]?) => do
    let w := hs.map (·.getElems)
    let simpLs := match ls with | some ls => ls.getElems | none => #[]
    let goal :: rest ← getGoals | throwNoGoalsToBeSolved
    let leaves ← splitMetaAndGoals goal
    for g in leaves do
      let ctx ← buildNTContext g w simpLs
      solveNameRingGoal ctx g
    setGoals rest

  | `(tactic| ipra_name_envelope $[$k?]? $[with [$hs,*]]? $[using [$ls,*]]?) => do
    let w := hs.map (·.getElems)
    let simpLs := match ls with | some ls => ls.getElems | none => #[]
    let goal :: rest ← getGoals | throwNoGoalsToBeSolved
    let ctx ← buildNTContext goal w simpLs
    let rem ← solveEnvelopeGoal ctx goal k? false
    setGoals (rem.toList ++ rest)

  | `(tactic| ipra_name_samples $[with [$hs,*]]? $[using [$ls,*]]?) => do
    let w := hs.map (·.getElems)
    let simpLs := match ls with | some ls => ls.getElems | none => #[]
    let goal :: rest ← getGoals | throwNoGoalsToBeSolved
    let ctx ← buildNTContext goal w simpLs
    let rem ← solveEnvelopeGoal ctx goal none true
    setGoals (rem.toList ++ rest)

  | `(tactic| ipra_name_eval $[with [$hs,*]]? $[using [$ls,*]]?) => do
    let w := hs.map (·.getElems)
    let simpLs := match ls with | some ls => ls.getElems | none => #[]
    let goal :: rest ← getGoals | throwNoGoalsToBeSolved
    let leaves ← splitMetaAndGoals goal
    for g in leaves do
      let ctx ← buildNTContext g w simpLs
      solveEvalGoal ctx g
    setGoals rest
