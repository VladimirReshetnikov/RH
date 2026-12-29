import IPRADerivations.Combinatorics.FiniteQuotients.CompletedLabelModels
import IPRADerivations.Combinatorics.FiniteQuotients.UniformFiberCardinality
import IPRADerivations.Combinatorics.InjectionSum
import IPRADerivations.Foundations.GeneratedModels.Membership

/-! # Lagrange divisibility and permutation-sum invariance for completion tables

For any finite completion table `T` on `[0, N)` (`completion T N x`), each row
`k ↦ T(a, k, x)` (`rowMove T`) is an embedding of `[0, N)` into itself with left
inverse `z ↦ T(z, a, x)` (`colMove T`). This gives:

1. Forward reindexing of natural sums along bounded injections (`sum_comp_injection`)
   and along completion rows (`sum_rowMove_eq`), plus a three-term affine-pair sum
   identity (`sum_affinePairSummand`).
2. Exact Lagrange divisibility `dvd R N` (`size_eq_of_completion`, `dvd_size_of_completion`,
   and the model-point wrapper `dvd_size_of_completion_model`) for any surjective
   homomorphism from a completion table `(T, N)` to a completion table `(g, R)`.

Placed in `Combinatorics/FiniteQuotients/` with zero `AnalyticNumberTheory/` or `GRH/`
imports. -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.Combinatorics.TranslationLabels

open_ipra
open LeanProofs.IPRA.Combinatorics.FiniteRetraction
  (embeds natural_sum preimage)
open LeanProofs.IPRA.Combinatorics.UniformFiberCardinality
  (allPairs allTargets count_eq dvd_of_injections hasInjection hasInjection_of_injects
   injects mapsFiber separatesFrom size_of_counts subst_allPairs subst_allTargets
   subst_hasInjection subst_injects)
open LeanProofs.IPRA.Foundations.BoundedInverse
  (boundedInjective boundedInto boundedRange bounded_injective_at bounded_into_at
   subst_boundedInjective subst_boundedInto)
open LeanProofs.IPRA.Foundations.FiniteLargestFiber (count subst_count)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.PairedSum (inst2_sndB sndB)

variable {n : ℕ} {Γ : List (Fm PTm n)}

-- ============================================================================
-- Section 1: Row and column moves of a completion table
-- ============================================================================

/-- Row translation `k ↦ T(a, k, x)` packaged as a binary term with parameter `pairT a x`. -/
def rowMove (T : PTm 3) : PTm 2 :=
  inst3 T (fstT (var 1)) (var 0) (sndT (var 1))

/-- Column translation `z ↦ T(z, a, x)` packaged as a binary term with parameter `pairT a x`. -/
def colMove (T : PTm 3) : PTm 2 :=
  inst3 T (var 0) (fstT (var 1)) (sndT (var 1))

theorem rowMove_at (T : PTm 3) (a x k : PTm n) :
    Γ ⊢[PRAAx] inst2 (rowMove T) k (pairT a x) ≐ inst3 T a k x := by
  ipra_eval! [rowMove, subst_inst3]

theorem colMove_at (T : PTm 3) (a x z : PTm n) :
    Γ ⊢[PRAAx] inst2 (colMove T) z (pairT a x) ≐ inst3 T z a x := by
  ipra_eval! [colMove, subst_inst3]

/-- Every row `k ↦ T(a, k, x)` of a completion table embeds `[0, N)` into `[0, N)`
with left inverse `colMove T`. -/
theorem rowMove_embeds (T : PTm 3) {N a x : PTm n}
    (law : Γ ⊢[PRAAx] completion T N x) (ha : Γ ⊢[PRAAx] lt a N) :
    Γ ⊢[PRAAx] embeds (rowMove T) (colMove T) N N (pairT a x) := by
  unfold embeds
  ipra_enter [hk] with [law, ha] using [subst_completion, subst_pairT, subst_inst2]
  have step := completion_at T law ha hk
  have hr := rowMove_at (Γ := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift)
    T (Syn.shift a) (Syn.shift x) (var 0)
  have hc := colMove_at (Γ := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift)
    T (Syn.shift a) (Syn.shift x) (inst3 T (Syn.shift a) (var 0) (Syn.shift x))
  exact .andI
    (lt_congr hr.eqSymm (.eqRefl _) step.andE₁)
    ((congrInst2 (colMove T) hr (.eqRefl _)).eqTrans (hc.eqTrans step.andE₂))

/-- Every row of a completion table maps `[0, N)` into `[0, N)`. -/
theorem rowMove_boundedRange (T : PTm 3) {N a x : PTm n}
    (law : Γ ⊢[PRAAx] completion T N x) (ha : Γ ⊢[PRAAx] lt a N) :
    Γ ⊢[PRAAx] boundedRange (rowMove T) N (pairT a x) := by
  unfold boundedRange boundedInto
  ipra_enter [hk] with [law, ha] using [subst_completion, subst_pairT, subst_inst2]
  have step := completion_at T law ha hk
  have hr := rowMove_at (Γ := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift)
    T (Syn.shift a) (Syn.shift x) (var 0)
  exact lt_congr hr.eqSymm (.eqRefl _) step.andE₁

/-- Every row of a completion table is injective on `[0, N)`. -/
theorem rowMove_boundedInjective (T : PTm 3) {N a x : PTm n}
    (law : Γ ⊢[PRAAx] completion T N x) (ha : Γ ⊢[PRAAx] lt a N) :
    Γ ⊢[PRAAx] boundedInjective (rowMove T) N (pairT a x) :=
  Foundations.BoundedInverse.bounded_injective_of_left_inv (rowMove T) (colMove T) N
    (pairT a x) (pairT a x)
    (by
      unfold Foundations.BoundedInverse.boundedLeftInv
      ipra_enter [hk] with [law, ha] using [subst_completion, subst_pairT, subst_inst2]
      have step := completion_at T law ha hk
      have hr := rowMove_at (Γ := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift)
        T (Syn.shift a) (Syn.shift x) (var 0)
      have hc := colMove_at (Γ := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift)
        T (Syn.shift a) (Syn.shift x) (inst3 T (Syn.shift a) (var 0) (Syn.shift x))
      exact (congrInst2 (colMove T) hr (.eqRefl _)).eqTrans (hc.eqTrans step.andE₂))

-- ============================================================================
-- Section 2: Forward reindexing of natural sums and affine-pair sum helper
-- ============================================================================

/-- Summand `k ↦ F(p(k, z), y)` packaged with parameter `pairT z y`. -/
def compSummand (F p : PTm 2) : PTm 2 :=
  inst2 F (inst2 p (var 0) (fstT (var 1))) (sndT (var 1))

theorem compSummand_at (F p : PTm 2) (z y k : PTm n) :
    Γ ⊢[PRAAx] inst2 (compSummand F p) k (pairT z y) ≐ inst2 F (inst2 p k z) y := by
  ipra_eval! [compSummand, subst_inst2]

/-- A bounded injection `p : [0, N) → [0, N)` embeds with left inverse `preimage p`. -/
theorem forward_embeds {p : PTm 2} {N z : PTm n}
    (range : Γ ⊢[PRAAx] boundedRange p N z) (inj : Γ ⊢[PRAAx] boundedInjective p N z) :
    Γ ⊢[PRAAx] embeds (sndB p) (preimage p) N N (pairT N z) := by
  unfold embeds
  ipra_enter [hk] with [range, inj] using [boundedRange, subst_boundedInto, subst_boundedInjective,
    subst_pairT, subst_inst2]
  have hpk : _ ⊢[PRAAx] lt (inst2 p (var 0) (Syn.shift z)) (Syn.shift N) :=
    bounded_into_at p (Syn.shift N) (Syn.shift N) (Syn.shift z) (var 0) range hk
  have ok := Foundations.BoundedInverse.bounded_preimage_spec p (Syn.shift N) (Syn.shift z)
    (inst2 p (var 0) (Syn.shift z)) range inj hpk
  rw [inst2_sndB]
  let Δ := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift
  have hpre_at : Δ ⊢[PRAAx]
      inst2 (preimage p) (inst2 p (var 0) (Syn.shift z)) (pairT (Syn.shift N) (Syn.shift z)) ≐
      Foundations.BoundedInverse.boundedPreimage p (Syn.shift N) (Syn.shift z)
        (inst2 p (var 0) (Syn.shift z)) :=
    FiniteRetraction.preimage_at p (Syn.shift N) (Syn.shift z) (inst2 p (var 0) (Syn.shift z))
  have hsnd : Δ ⊢[PRAAx]
      inst2 p (var 0) (sndT (pairT (Syn.shift N) (Syn.shift z))) ≐
      inst2 p (var 0) (Syn.shift z) :=
    congrInst2 p (.eqRefl (var 0)) (snd_pair (Syn.shift N) (Syn.shift z))
  have heq : Δ ⊢[PRAAx]
      Foundations.BoundedInverse.boundedPreimage p (Syn.shift N) (Syn.shift z)
        (inst2 p (var 0) (Syn.shift z)) ≐ var 0 :=
    bounded_injective_at p (Syn.shift N) (Syn.shift z) _ (var 0) inj ok.andE₁ hk ok.andE₂
  exact .andI (lt_congr hsnd.eqSymm (.eqRefl _) hpk)
    ((congrInst2 (preimage p) hsnd (.eqRefl _)).eqTrans (hpre_at.eqTrans heq))

/-- Forward reindexing of a bounded natural sum along any bounded injection on `[0, N)`. -/
theorem sum_comp_injection (F p : PTm 2) {N z : PTm n} (y : PTm n)
    (range : Γ ⊢[PRAAx] boundedRange p N z) (inj : Γ ⊢[PRAAx] boundedInjective p N z) :
    Γ ⊢[PRAAx] ap2 (sumF (compSummand F p)) N (pairT z y) ≐ ap2 (sumF F) N y := by
  refine natural_sum (compSummand F p) F (pairT z y) y (forward_embeds range inj) ?_
  ipra_enter [_hk] using [subst_pairT, subst_inst2]
  rw [inst2_sndB]
  exact (compSummand_at F p (Syn.shift z) (Syn.shift y) (var 0)).eqTrans
    (congrInst2 F (congrInst2 p (.eqRefl _) (snd_pair _ _)).eqSymm (.eqRefl _))

/-- Summing `F(T(a, k, x), y)` over `k < N` equals summing `F(k, y)` over `k < N`. -/
theorem sum_rowMove_eq (T : PTm 3) (F : PTm 2) {N a x : PTm n} (y : PTm n)
    (law : Γ ⊢[PRAAx] completion T N x) (ha : Γ ⊢[PRAAx] lt a N) :
    Γ ⊢[PRAAx] ap2 (sumF (compSummand F (rowMove T))) N (pairT (pairT a x) y) ≐
      ap2 (sumF F) N y := by
  refine natural_sum (compSummand F (rowMove T)) F (pairT (pairT a x) y) y
    (rowMove_embeds T law ha) ?_
  ipra_enter [_hk] using [subst_pairT, subst_inst2]
  exact compSummand_at F (rowMove T) (pairT (Syn.shift a) (Syn.shift x)) (Syn.shift y) (var 0)

/-- Three-term summand `k ↦ C + (F(k, x) + G(k, y))` with parameter `pairT C (pairT x y)`. -/
def affinePairSummand (F G : PTm 2) : PTm 2 :=
  fstT (var 1) + (inst2 F (var 0) (fstT (sndT (var 1))) + inst2 G (var 0) (sndT (sndT (var 1))))

theorem affinePairSummand_at (F G : PTm 2) (C x y k : PTm n) :
    Γ ⊢[PRAAx] inst2 (affinePairSummand F G) k (pairT C (pairT x y)) ≐
      C + (inst2 F k x + inst2 G k y) := by
  ipra_eval! [affinePairSummand, subst_inst2]

/-- Exact linearity identity for `affinePairSummand`. -/
theorem sum_affinePairSummand (F G : PTm 2) (N C x y : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF (affinePairSummand F G)) N (pairT C (pairT x y)) ≐
      N * C + (ap2 (sumF F) N x + ap2 (sumF G) N y) := by
  let p := pairT C (pairT x y)
  let P : Fm PTm (n + 1) :=
    ap2 (sumF (affinePairSummand F G)) (var 0) (Syn.shift p) ≐
      var 0 * Syn.shift C + (ap2 (sumF F) (var 0) (Syn.shift x) + ap2 (sumF G) (var 0) (Syn.shift y))
  have hP_inst : ∀ t : PTm n,
      P.subst (Syn.inst t) =
        (ap2 (sumF (affinePairSummand F G)) t p ≐
          t * C + (ap2 (sumF F) t x + ap2 (sumF G) t y)) := fun t => by
    simp only [P, Fm.subst_eq, subst_ap2, PTm.subst_add, PTm.subst_mul,
      Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift]
  have hzero : Γ ⊢[PRAAx] P.subst (Syn.inst zero) := by
    rw [hP_inst zero]
    have hrhs : Γ ⊢[PRAAx] zero * C + (ap2 (sumF F) zero x + ap2 (sumF G) zero y) ≐ zero :=
      (congrAdd (zero_mul C) ((congrAdd (sum_zero F x) (sum_zero G y)).eqTrans (add_zero zero))).eqTrans
        (add_zero zero)
    exact (sum_zero (affinePairSummand F G) p).eqTrans hrhs.eqSymm
  refine qfIndUpTo_of_eq N P trivial (hP_inst N) hzero ?_
  have hP_repl :
      P.subst (Syn.repl (succ (var 0))) =
        (ap2 (sumF (affinePairSummand F G)) (succ (var 0)) (Syn.shift p) ≐
          succ (var 0) * Syn.shift C +
            (ap2 (sumF F) (succ (var 0)) (Syn.shift x) +
              ap2 (sumF G) (succ (var 0)) (Syn.shift y))) := by
    simp only [P, Fm.subst_eq, subst_ap2, PTm.subst_add, PTm.subst_mul,
      Syn.subst_var, Syn.repl_zero, Syn.subst_repl_shift]
  rw [hP_repl]
  have h1 := sum_succ' (Γ := lt (var 0) (Syn.shift N) :: P :: Γ.map Fm.shift)
    (affinePairSummand F G) (var 0) (Syn.shift p)
  have h2 := sum_succ' (Γ := lt (var 0) (Syn.shift N) :: P :: Γ.map Fm.shift)
    F (var 0) (Syn.shift x)
  have h3 := sum_succ' (Γ := lt (var 0) (Syn.shift N) :: P :: Γ.map Fm.shift)
    G (var 0) (Syn.shift y)
  have ha : (lt (var 0) (Syn.shift N) :: P :: Γ.map Fm.shift) ⊢[PRAAx]
      inst2 (affinePairSummand F G) (var 0) (Syn.shift p) ≐
        Syn.shift C + (inst2 F (var 0) (Syn.shift x) + inst2 G (var 0) (Syn.shift y)) := by
    have heq : Syn.shift p = pairT (Syn.shift C) (pairT (Syn.shift x) (Syn.shift y)) := by
      simp only [p, Syn.shift, subst_pairT]
    rw [heq]
    exact affinePairSummand_at F G (Syn.shift C) (Syn.shift x) (Syn.shift y) (var 0)
  have hih : (lt (var 0) (Syn.shift N) :: P :: Γ.map Fm.shift) ⊢[PRAAx]
      ap2 (sumF (affinePairSummand F G)) (var 0) (Syn.shift p) ≐
        var 0 * Syn.shift C +
          (ap2 (sumF F) (var 0) (Syn.shift x) + ap2 (sumF G) (var 0) (Syn.shift y)) :=
    Prf.hyp1
  have hsucc : (lt (var 0) (Syn.shift N) :: P :: Γ.map Fm.shift) ⊢[PRAAx]
      succ (var 0) * Syn.shift C ≐ var 0 * Syn.shift C + Syn.shift C := by ipra_ring
  exact h1.eqTrans
    ((congrAdd hih ha).eqTrans
      ((by ipra_ring : _ ⊢[PRAAx]
          (var 0 * Syn.shift C +
            (ap2 (sumF F) (var 0) (Syn.shift x) + ap2 (sumF G) (var 0) (Syn.shift y))) +
          (Syn.shift C +
            (inst2 F (var 0) (Syn.shift x) + inst2 G (var 0) (Syn.shift y))) ≐
          (var 0 * Syn.shift C + Syn.shift C) +
            ((ap2 (sumF F) (var 0) (Syn.shift x) + inst2 F (var 0) (Syn.shift x)) +
              (ap2 (sumF G) (var 0) (Syn.shift y) + inst2 G (var 0) (Syn.shift y)))).eqTrans
        (congrAdd hsucc.eqSymm (congrAdd h2.eqSymm h3.eqSymm))))

-- ============================================================================
-- Section 3: Exact Lagrange divisibility from a completion homomorphism
-- ============================================================================

/-- Any witness `a < N` with `f(a, y) = g(i, j, y)` yields a fiber injection from
fiber `i` to fiber `j` via `rowMove T` at parameter `pairT a x`. -/
theorem injects_of_completion_witness (T : PTm 3) (f : PTm 2) (g : PTm 3)
    {N x y a i j : PTm n}
    (lawT : Γ ⊢[PRAAx] completion T N x)
    (real : Γ ⊢[PRAAx] realizes T f g N x y)
    (ha : Γ ⊢[PRAAx] lt a N)
    (pre : Γ ⊢[PRAAx] inst2 f a y ≐ inst3 g i j y)
    (back : Γ ⊢[PRAAx] inst3 g (inst3 g i j y) i y ≐ j) :
    Γ ⊢[PRAAx] injects f (rowMove T) N y i j (pairT a x) := by
  refine .andI ?_ ?_
  · unfold mapsFiber
    ipra_enter [hk, hf] with [real, ha, pre, back] using [subst_realizes, subst_pairT, subst_inst2,
      subst_inst3]
    have step := realizes_at T f g real ha hk
    refine .andI
      (lt_congr (rowMove_at T (Syn.shift a) (Syn.shift x) (var 0)).eqSymm (.eqRefl _) step.andE₁)
      ((congrInst2 f (rowMove_at T (Syn.shift a) (Syn.shift x) (var 0)) (.eqRefl _)).eqTrans
        (step.andE₂.eqTrans ((congrInst3 g pre hf (.eqRefl _)).eqTrans back)))
  · ipra_enter [hk, _hf] with [lawT, ha] using [subst_completion, subst_pairT, subst_inst2]
    unfold separatesFrom
    ipra_enter [hl, _hf', heq] with [lawT, ha, hk] using [subst_completion, subst_pairT,
      subst_inst2]
    have bk := (completion_at T lawT ha hk).andE₂
    have bl := (completion_at T lawT ha hl).andE₂
    have hraw :=
      (rowMove_at T (Syn.shift (Syn.shift a)) (Syn.shift (Syn.shift x))
        (Syn.shift (var 0))).eqSymm.eqTrans
        (heq.eqTrans (rowMove_at T (Syn.shift (Syn.shift a)) (Syn.shift (Syn.shift x)) (var 0)))
    exact bk.eqSymm.eqTrans ((congrInst3 T hraw (.eqRefl _) (.eqRefl _)).eqTrans bl)

/-- A surjective homomorphism between completion tables provides injections between every
ordered pair of fibers. -/
theorem allPairs_of_completion (T : PTm 3) (f : PTm 2) (g : PTm 3)
    {N R x y : PTm n}
    (lawT : Γ ⊢[PRAAx] completion T N x)
    (sur : Γ ⊢[PRAAx] onto f N R y)
    (lawG : Γ ⊢[PRAAx] completion g R y)
    (real : Γ ⊢[PRAAx] realizes T f g N x y) :
    Γ ⊢[PRAAx] allPairs f (rowMove T) N R y := by
  unfold allPairs allTargets
  ipra_enter [hi, hj] with [lawT, sur, lawG, real] using
    [subst_completion, subst_onto, subst_realizes, subst_hasInjection]
  have pair := completion_at g lawG hi hj
  ipra_obtain ⟨ha, pre⟩ := onto_at f sur pair.andE₁
    with [lawT, real, back := pair.andE₂]
    using [subst_completion, subst_realizes, subst_hasInjection, subst_inst2, subst_inst3]
  exact hasInjection_of_injects (injects_of_completion_witness T f g lawT real ha pre back)

/-- Exact uniform-fiber identity `N ≐ R * count f N y zero` for a surjective homomorphism
between completion tables. -/
theorem size_eq_of_completion (T : PTm 3) (f : PTm 2) (g : PTm 3)
    {N R x y : PTm n}
    (lawT : Γ ⊢[PRAAx] completion T N x)
    (hf : Γ ⊢[PRAAx] boundedInto f N R y)
    (sur : Γ ⊢[PRAAx] onto f N R y)
    (lawG : Γ ⊢[PRAAx] completion g R y)
    (real : Γ ⊢[PRAAx] realizes T f g N x y) :
    Γ ⊢[PRAAx] N ≐ R * count f N y zero := by
  have maps := allPairs_of_completion T f g lawT sur lawG real
  refine size_of_counts f N R y (count f N y zero) hf ?_
  ipra_enter [hi] with [maps] using [subst_allPairs, subst_count]
  exact count_eq maps hi (lt_of_le_of_lt (zero_le _) hi)

/-- Exact Lagrange divisibility `R ∣ N` for any surjective homomorphism from a completion
table `(T, N)` to a completion table `(g, R)`. -/
theorem dvd_size_of_completion (T : PTm 3) (f : PTm 2) (g : PTm 3)
    {N R x y : PTm n}
    (lawT : Γ ⊢[PRAAx] completion T N x)
    (hf : Γ ⊢[PRAAx] boundedInto f N R y)
    (sur : Γ ⊢[PRAAx] onto f N R y)
    (lawG : Γ ⊢[PRAAx] completion g R y)
    (real : Γ ⊢[PRAAx] realizes T f g N x y) :
    Γ ⊢[PRAAx] dvd R N :=
  dvd_of_injections f (rowMove T) N R y hf (allPairs_of_completion T f g lawT sur lawG real)

/-- Model-point wrapper for `dvd_size_of_completion`: surjectivity is verified only on
named unary terms via `onto_of_named`. -/
theorem dvd_size_of_completion_model {M : PRAModel} {pt : M.V}
    (T : PTm 3) (f : PTm 2) (g : PTm 3) {N R x y : PTm 1}
    (lawT : completion T N x ∈ theory M pt)
    (hf : boundedInto f N R y ∈ theory M pt)
    (named : ∀ i : PTm 1, lt i R ∈ theory M pt → hasLabel f N y i ∈ theory M pt)
    (lawG : completion g R y ∈ theory M pt)
    (real : realizes T f g N x y ∈ theory M pt) :
    dvd R N ∈ theory M pt := by
  have sur := onto_of_named f named
  exact ipra_fact [lawT, hf, sur, lawG, real] =>
    dvd_size_of_completion T f g lawT hf sur lawG real

#print axioms rowMove_at
#print axioms colMove_at
#print axioms rowMove_embeds
#print axioms rowMove_boundedRange
#print axioms rowMove_boundedInjective
#print axioms compSummand_at
#print axioms forward_embeds
#print axioms sum_comp_injection
#print axioms sum_rowMove_eq
#print axioms affinePairSummand_at
#print axioms sum_affinePairSummand
#print axioms injects_of_completion_witness
#print axioms allPairs_of_completion
#print axioms size_eq_of_completion
#print axioms dvd_size_of_completion
#print axioms dvd_size_of_completion_model

end LeanProofs.IPRA.Combinatorics.TranslationLabels
