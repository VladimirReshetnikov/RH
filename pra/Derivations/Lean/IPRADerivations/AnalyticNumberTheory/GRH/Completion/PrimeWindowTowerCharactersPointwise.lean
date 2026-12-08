import IPRADerivations.Foundations.BoundedReflection
import IPRADerivations.Analysis.Integration.RiemannSums.GaussianRationalRiemannRefinement

/-!
# Termwise distance bounds from one computed index

Let `f`, `g` be two bodies with Gaussian rational values and let `N`, `x`, `y`, `A`, `D` be terms.
The statement `|f(i,x) - g(i,y)| ≤ A/D` is an equation `distanceBit … ≐ 0` between terms, so a
bounded search computes the least index `i < N` at which it fails:
`counterexample f g N x y A D`.

* `terms_distance_of_counterexample`: if the distance bound holds at the index
  `w = counterexample f g N x y A D` under the hypothesis `w < N`, then it holds at every index
  `i < N` (`GaussianRationalRiemannRefinement.termsDistance`).
* `sum_distance_of_counterexample`: then `|Σ_{i<N} f(i,x) - Σ_{i<N} g(i,y)| ≤ N·A/D`.

The hypothesis is a derivation in the given context about one term. A termwise bound that is
available for an arbitrary index term can therefore be summed without transporting its hypotheses
under a quantifier.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerCharactersPointwise

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BoundedReflection (exB wit ex_cases ex_none ex_elim)
open GaussianRationalMetric (distanceBounded qsub qnormSq squaredTolerance subst_qsub subst_qnormSq
  subst_squaredTolerance)
open GaussianRationalFiniteSum (sum)
open GaussianRationalRiemannRefinement (termsDistance sum_distance)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The term whose vanishing is the statement `|U - V| ≤ A/D`. -/
def distanceBit (U V A D : PTm n) : PTm n :=
  monus (RationalArgmin.left (qnormSq (qsub U V)) (squaredTolerance A D))
    (RationalArgmin.left (squaredTolerance A D) (qnormSq (qsub U V)))

ipra_subst distanceBit [RationalArgmin.subst_left]

/-- The distance bound is the vanishing of `distanceBit`. -/
theorem distance_bounded_eq (U V A D : PTm n) :
    distanceBounded U V A D = (distanceBit U V A D ≐ zero) := rfl

theorem distance_bit_congr {U U' V V' A A' D D' : PTm n} (hU : Γ ⊢[PRAAx] U ≐ U')
    (hV : Γ ⊢[PRAAx] V ≐ V') (hA : Γ ⊢[PRAAx] A ≐ A') (hD : Γ ⊢[PRAAx] D ≐ D') :
    Γ ⊢[PRAAx] distanceBit U V A D ≐ distanceBit U' V' A' D' := by
  ipra_congr (distanceBit (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [hU,hV,hA,hD] using [subst_distanceBit]

/-- The packed parameters of the search. -/
def failData (x y A D : PTm n) : PTm n := pairT x (pairT y (pairT A D))

ipra_subst failData

/-- The distance bit at the index `var 0` with the parameters packed in `var 1`. -/
def failBody (f g : PTm 2) : PTm 2 :=
  distanceBit (inst2 f (var 0) (fstT (var 1))) (inst2 g (var 0) (fstT (sndT (var 1))))
    (fstT (sndT (sndT (var 1)))) (sndT (sndT (sndT (var 1))))

theorem fail_body_at (f g : PTm 2) (i x y A D : PTm n) :
    Γ ⊢[PRAAx] inst2 (failBody f g) i (failData x y A D) ≐
      distanceBit (inst2 f i x) (inst2 g i y) A D := by
  let z := failData x y A D
  have read : inst2 (failBody f g) i z =
      distanceBit (inst2 f i (fstT z)) (inst2 g i (fstT (sndT z))) (fstT (sndT (sndT z)))
        (sndT (sndT (sndT z))) := by
    change Syn.subst ![i,z] (failBody f g) = _
    simp only [failBody,subst_distanceBit,subst_inst2,subst_fstT,subst_sndT,Syn.subst_var,
      Matrix.cons_val_zero,Matrix.cons_val_one]
  rw [read]
  have e₁ : Γ ⊢[PRAAx] fstT z ≐ x := fst_pair _ _
  have r₁ : Γ ⊢[PRAAx] sndT z ≐ pairT y (pairT A D) := snd_pair _ _
  have e₂ : Γ ⊢[PRAAx] fstT (sndT z) ≐ y := (congrFst r₁).eqTrans (fst_pair _ _)
  have r₂ : Γ ⊢[PRAAx] sndT (sndT z) ≐ pairT A D := (congrSnd r₁).eqTrans (snd_pair _ _)
  have e₃ : Γ ⊢[PRAAx] fstT (sndT (sndT z)) ≐ A := (congrFst r₂).eqTrans (fst_pair _ _)
  have e₄ : Γ ⊢[PRAAx] sndT (sndT (sndT z)) ≐ D := (congrSnd r₂).eqTrans (snd_pair _ _)
  exact distance_bit_congr (congrInst2 f (.eqRefl i) e₁) (congrInst2 g (.eqRefl i) e₂) e₃ e₄

/-- The least index below `N` at which the distance bound fails (and `N` if there is none). -/
def counterexample (f g : PTm 2) (N x y A D : PTm n) : PTm n :=
  wit (failBody f g) N (failData x y A D)

/-- **Termwise bounds from the computed index.** If the distance bound holds at the computed
index, under the hypothesis that this index is below `N`, then it holds at every index below
`N`. -/
theorem terms_distance_of_counterexample (f g : PTm 2) (N x y A D : PTm n)
    (h : (lt (counterexample f g N x y A D) N::Γ) ⊢[PRAAx]
      distanceBounded (inst2 f (counterexample f g N x y A D) x)
        (inst2 g (counterexample f g N x y A D) y) A D) :
    Γ ⊢[PRAAx] termsDistance f g N x y A D := by
  let F := failBody f g
  let d := failData x y A D
  let w := counterexample f g N x y A D
  refine (ex_cases F N d).orE ?_ ?_
  · let Δ := (exB F N d ≐ zero)::Γ
    have no : Δ ⊢[PRAAx] exB F N d ≐ zero := Prf.hyp0
    have shifted : Δ.map Fm.shift ⊢[PRAAx] exB F (Syn.shift N)
        (failData (Syn.shift x) (Syn.shift y) (Syn.shift A) (Syn.shift D)) ≐ zero := by
      simpa [Fm.shift,Syn.shift,d,subst_failData] using no.shift
    refine .allI (.impI ?_)
    have bit := ex_none F (shifted.wk (ψ := lt (var 0) (Syn.shift N))) Prf.hyp0
    exact (fail_body_at f g (var 0) _ _ _ _).eqSymm.eqTrans bit
  · let Δ := (exB F N d ≐ one)::Γ
    have found := ex_elim F (Prf.hyp0 : Δ ⊢[PRAAx] exB F N d ≐ one)
    have good : Δ ⊢[PRAAx] distanceBounded (inst2 f w x) (inst2 g w y) A D :=
      (Prf.impI h).wk.impE found.andE₁
    exact .botE _ (found.andE₂.impE ((fail_body_at f g w x y A D).eqTrans good))

/-- **Summation from the computed index.** If the two bodies are within `A/D` of each other at
the computed index, then their sums over `i < N` are within `N·A/D`. -/
theorem sum_distance_of_counterexample (f g : PTm 2) (N x y A D : PTm n)
    (hD : Γ ⊢[PRAAx] le one D)
    (h : (lt (counterexample f g N x y A D) N::Γ) ⊢[PRAAx]
      distanceBounded (inst2 f (counterexample f g N x y A D) x)
        (inst2 g (counterexample f g N x y A D) y) A D) :
    Γ ⊢[PRAAx] distanceBounded (sum f N x) (sum g N y) (N*A) D :=
  sum_distance f g N x y A D hD (terms_distance_of_counterexample f g N x y A D h)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerCharactersPointwise
