import IPRADerivations.AnalyticNumberTheory.GRH.Completion.FarRightSums
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrimeWindowTowerCharactersSum
import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.Estimates.GaussianRationalFiniteLowerProduct
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics
import IPRADerivations.Core.CongruenceTactic

/-!
# Finite sums and products from a bound at one computed index

Generic statements about bodies `t : PTm 2` with Gaussian rational values, for arbitrary terms in an
arbitrary context. A bound that is available for an arbitrary index term `o`, as a derivation in
the context extended by `o < N`, is summed or multiplied without transporting its hypotheses under
a quantifier: it is applied at one computed index (a bounded search, as in
`PrimeWindowTowerCharactersPointwise.sum_distance_of_counterexample`).

* `lowerBit U A B`: the term whose vanishing is `|U| ≥ A/B` (`lower_eq`, by definition);
* `lowWitness t N x B`: the least index `i < N` at which `|t(i, x)| ≥ 1/B` fails (and `N` if there
  is none);
* `factors_lower_of_witness`: if `|t(w, x)| ≥ 1/B` at `w = lowWitness t N x B` under the hypothesis
  `w < N`, then it holds at every `i < N` (`GaussianRationalFiniteLowerProduct.factorsLower`);
* `product_lower_of_witness`: then `|∏_{i<N} t(i, x)| ≥ 1/B^N`;
* `diffBody g h`: the body with value `g(i, a) − h(i, b)` at the datum `(a, b)` (`diff_body_at`);
  `sum_diff`: `Σ_{i<N} (g(i, a) − h(i, b)) = Σ_{i<N} g(i, a) − Σ_{i<N} h(i, b)`;
* `sum_against_difference`: if `|f(o, x) − (g(o, a) − h(o, b))| ≤ ε/D` for every `o < N`, then
  `|Σ f − (Σ g − Σ h)| ≤ N·ε/D`;
* `sum_bounded_of_terms`: if `|f(o, x)| ≤ A/D` for every `o < N`, then `|Σ_{i<N} f(i, x)| ≤ N·A/D`.

Not proved here: nothing beyond the displayed hypotheses (`1 ≤ B`, `1 ≤ D` and the bound at an
arbitrary index).
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.KappaLinkSearch

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BoundedReflection (exB wit ex_cases ex_none ex_elim)
open GaussianRationalHorner (qzero qadd)
open GaussianRationalMetric (bounded distanceBounded qsub qnormSq squaredTolerance subst_qsub
  subst_qnormSq subst_squaredTolerance)
open GaussianRationalLowerBounds (lower)
open GaussianRationalFiniteSum (sum)
open GaussianRationalFiniteProduct (qprod)
open GaussianRationalFiniteLowerProduct (factorsLower uniform_product_lower)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalSyntheticDivision (qsub_congr qadd_congr)
open GaussianRationalFubini (zero_body_sum)
open GaussianReconstructionRoots (distance_zero_iff)
open PrimeWindowTowerCharactersPointwise (counterexample sum_distance_of_counterexample)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### A lower bound at every index from one computed index -/

/-- The term whose vanishing is the statement `|U| ≥ A/B`. -/
def lowerBit (U A B : PTm n) : PTm n :=
  monus (RationalArgmin.left (squaredTolerance A B) (qnormSq U))
    (RationalArgmin.left (qnormSq U) (squaredTolerance A B))

ipra_subst lowerBit [RationalArgmin.subst_left]

/-- The lower bound is the vanishing of `lowerBit`. -/
theorem lower_eq (U A B : PTm n) : lower U A B = (lowerBit U A B ≐ zero) := rfl

theorem lower_bit_congr {U U' A A' B B' : PTm n} (hU : Γ ⊢[PRAAx] U ≐ U')
    (hA : Γ ⊢[PRAAx] A ≐ A') (hB : Γ ⊢[PRAAx] B ≐ B') :
    Γ ⊢[PRAAx] lowerBit U A B ≐ lowerBit U' A' B' := by
  ipra_congr (lowerBit (var 0) (var 1) (var 2) : PTm 3)
    with [hU,hA,hB] using [subst_lowerBit]

/-- The packed parameters of the search. -/
def lowData (x A B : PTm n) : PTm n := pairT x (pairT A B)

ipra_subst lowData

/-- The lower bit at the index `var 0` with the parameters packed in `var 1`. -/
def lowBody (t : PTm 2) : PTm 2 :=
  lowerBit (inst2 t (var 0) (fstT (var 1))) (fstT (sndT (var 1))) (sndT (sndT (var 1)))

theorem low_body_at (t : PTm 2) (i x A B : PTm n) :
    Γ ⊢[PRAAx] inst2 (lowBody t) i (lowData x A B) ≐ lowerBit (inst2 t i x) A B := by
  let z := lowData x A B
  have read : inst2 (lowBody t) i z =
      lowerBit (inst2 t i (fstT z)) (fstT (sndT z)) (sndT (sndT z)) := by
    change Syn.subst ![i,z] (lowBody t) = _
    simp only [lowBody,subst_lowerBit,subst_inst2,subst_fstT,subst_sndT,Syn.subst_var,
      Matrix.cons_val_zero,Matrix.cons_val_one]
  rw [read]
  have e₁ : Γ ⊢[PRAAx] fstT z ≐ x := fst_pair _ _
  have r₁ : Γ ⊢[PRAAx] sndT z ≐ pairT A B := snd_pair _ _
  exact lower_bit_congr (congrInst2 t (.eqRefl i) e₁) ((congrFst r₁).eqTrans (fst_pair _ _))
    ((congrSnd r₁).eqTrans (snd_pair _ _))

/-- The least index below `N` at which `|t(i, x)| ≥ A/B` fails (and `N` if there is none). -/
def lowWitnessAt (t : PTm 2) (N x A B : PTm n) : PTm n := wit (lowBody t) N (lowData x A B)

/-- Every factor `i < N` has `|t(i, x)| ≥ A/B`. -/
def factorsLowerAt (t : PTm 2) (N x A B : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift N) ⟶
    lower (inst2 t (var 0) (Syn.shift x)) (Syn.shift A) (Syn.shift B))

/-- **Lower bounds at every index from the computed index.** -/
theorem factors_lower_at_of_witness (t : PTm 2) (N x A B : PTm n)
    (h : (lt (lowWitnessAt t N x A B) N::Γ) ⊢[PRAAx]
      lower (inst2 t (lowWitnessAt t N x A B) x) A B) :
    Γ ⊢[PRAAx] factorsLowerAt t N x A B := by
  let F := lowBody t
  let d := lowData x A B
  let w := lowWitnessAt t N x A B
  refine (ex_cases F N d).orE ?_ ?_
  · let Δ := (exB F N d ≐ zero)::Γ
    have no : Δ ⊢[PRAAx] exB F N d ≐ zero := Prf.hyp0
    have shifted : Δ.map Fm.shift ⊢[PRAAx] exB F (Syn.shift N)
        (lowData (Syn.shift x) (Syn.shift A) (Syn.shift B)) ≐ zero := by
      simpa [Fm.shift,Syn.shift,d,subst_lowData] using no.shift
    refine .allI (.impI ?_)
    have bit := ex_none F (shifted.wk (ψ := lt (var 0) (Syn.shift N))) Prf.hyp0
    exact (low_body_at t (var 0) _ _ _).eqSymm.eqTrans bit
  · let Δ := (exB F N d ≐ one)::Γ
    have found := ex_elim F (Prf.hyp0 : Δ ⊢[PRAAx] exB F N d ≐ one)
    have good : Δ ⊢[PRAAx] lower (inst2 t w x) A B :=
      (Prf.impI h).wk.impE found.andE₁
    exact .botE _ (found.andE₂.impE ((low_body_at t w x A B).eqTrans good))

/-- The least index below `N` at which `|t(i, x)| ≥ 1/B` fails. -/
def lowWitness (t : PTm 2) (N x B : PTm n) : PTm n := lowWitnessAt t N x one B

/-- **The factors with a floor `1/B`**, in the form asked by
`GaussianRationalFiniteLowerProduct.uniform_product_lower`. -/
theorem factors_lower_of_witness (t : PTm 2) (N x B : PTm n)
    (h : (lt (lowWitness t N x B) N::Γ) ⊢[PRAAx] lower (inst2 t (lowWitness t N x B) x) one B) :
    Γ ⊢[PRAAx] factorsLower t N x B := by
  have all := factors_lower_at_of_witness t N x one B h
  simpa [factorsLowerAt, factorsLower, Syn.shift] using all

/-- **A product with a uniform floor of its factors.** If `|t(w, x)| ≥ 1/B` at the computed index
`w`, under the hypothesis `w < N`, then `|∏_{i<N} t(i, x)| ≥ 1/B^N`. -/
theorem product_lower_of_witness (t : PTm 2) (N x B : PTm n) (hB : Γ ⊢[PRAAx] le one B)
    (h : (lt (lowWitness t N x B) N::Γ) ⊢[PRAAx] lower (inst2 t (lowWitness t N x B) x) one B) :
    Γ ⊢[PRAAx] lower (qprod t N x) one (pw B N) :=
  uniform_product_lower t N x B hB (factors_lower_of_witness t N x B h)

/-! ### The sum of a difference -/

/-- The body with value `g(i, a) − h(i, b)` at the index `var 0` and the datum `var 1 = (a, b)`. -/
def diffBody (g h : PTm 2) : PTm 2 :=
  qsub (inst2 g (var 0) (fstT (var 1))) (inst2 h (var 0) (sndT (var 1)))

theorem diff_body_at (g h : PTm 2) (i a b : PTm n) :
    Γ ⊢[PRAAx] inst2 (diffBody g h) i (pairT a b) ≐ qsub (inst2 g i a) (inst2 h i b) := by
  have read : inst2 (diffBody g h) i (pairT a b) =
      qsub (inst2 g i (fstT (pairT a b))) (inst2 h i (sndT (pairT a b))) := by
    change Syn.subst ![i,pairT a b] (diffBody g h) = _
    simp only [diffBody,subst_qsub,subst_inst2,subst_fstT,subst_sndT,Syn.subst_var,
      Matrix.cons_val_zero,Matrix.cons_val_one]
  rw [read]
  exact qsub_congr (congrInst2 g (.eqRefl i) (fst_pair _ _)) (congrInst2 h (.eqRefl i) (snd_pair _ _))

private theorem diff_zero : Γ ⊢[PRAAx] (qzero : PTm n) ≐ qsub qzero qzero := by
  ipra_gauss_eq

private theorem diff_step (A B a b : PTm n) :
    Γ ⊢[PRAAx] qadd (qsub A B) (qsub a b) ≐ qsub (qadd A a) (qadd B b) := by
  ipra_gauss_eq

/-- `Σ_{i<N} (g(i, a) − h(i, b)) = Σ_{i<N} g(i, a) − Σ_{i<N} h(i, b)`. -/
theorem sum_diff (g h : PTm 2) (N a b : PTm n) :
    Γ ⊢[PRAAx] sum (diffBody g h) N (pairT a b) ≐ qsub (sum g N a) (sum h N b) := by
  ipra_qfind_at N with
    (sum (diffBody g h) (var 0) (pairT (Syn.shift a) (Syn.shift b)) ≐
      qsub (sum g (var 0) (Syn.shift a)) (sum h (var 0) (Syn.shift b)))
  · exact (GaussianRationalFiniteSum.sum_zero (diffBody g h) (pairT a b)).eqTrans
      (diff_zero.eqTrans (qsub_congr (GaussianRationalFiniteSum.sum_zero g a).eqSymm
        (GaussianRationalFiniteSum.sum_zero h b).eqSymm))
  · exact (GaussianRationalFiniteSum.sum_succ (diffBody g h) (var 0) _).eqTrans
      ((qadd_congr Prf.hyp0 (diff_body_at g h (var 0) _ _)).eqTrans
        ((diff_step _ _ _ _).eqTrans (qsub_congr
          (GaussianRationalFiniteSum.sum_succ g (var 0) _).eqSymm
          (GaussianRationalFiniteSum.sum_succ h (var 0) _).eqSymm)))

/-- **A sum against a difference of two sums.** If `|f(o, x) − (g(o, a) − h(o, b))| ≤ ε/D` for every
`o < N`, then `|Σ_{i<N} f(i, x) − (Σ_{i<N} g(i, a) − Σ_{i<N} h(i, b))| ≤ N·ε/D`. -/
theorem sum_against_difference (f g h : PTm 2) (N x a b ε D : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (H : ∀ o : PTm n, (lt o N :: Γ) ⊢[PRAAx]
      distanceBounded (inst2 f o x) (qsub (inst2 g o a) (inst2 h o b)) ε D) :
    Γ ⊢[PRAAx] distanceBounded (sum f N x) (qsub (sum g N a) (sum h N b)) (N*ε) D :=
  distance_congr (.eqRefl _) (sum_diff g h N a b) (.eqRefl _) (.eqRefl _)
    (sum_distance_of_counterexample f (diffBody g h) N x (pairT a b) ε D hD
      (distance_congr (.eqRefl _) (diff_body_at g h _ a b).eqSymm (.eqRefl _) (.eqRefl _) (H _)))

/-- **A sum with bounded terms.** If `|f(o, x)| ≤ A/D` for every `o < N`, then
`|Σ_{i<N} f(i, x)| ≤ N·A/D`. -/
theorem sum_bounded_of_terms (f : PTm 2) (N x A D : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (H : ∀ o : PTm n, (lt o N :: Γ) ⊢[PRAAx] bounded (inst2 f o x) A D) :
    Γ ⊢[PRAAx] bounded (sum f N x) (N*A) D :=
  (distance_zero_iff _ _ _ hD).iffMp
    (distance_congr (.eqRefl _) (zero_body_sum N x) (.eqRefl _) (.eqRefl _)
      (sum_distance_of_counterexample f (qzero : PTm 2) N x x A D hD (by
        rw [show inst2 (qzero : PTm 2) (counterexample f (qzero : PTm 2) N x x A D) x = qzero by
          simp [inst2]]
        exact (distance_zero_iff _ _ _ hD.wk).iffMpr (H _))))

#print axioms product_lower_of_witness
#print axioms sum_against_difference
#print axioms sum_bounded_of_terms

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.KappaLinkSearch
