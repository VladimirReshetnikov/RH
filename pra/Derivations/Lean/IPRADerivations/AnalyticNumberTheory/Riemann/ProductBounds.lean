import IPRADerivations.Core.ClockedDescent
import ConciseIPRA.Lindenbaum
import IPRADerivations.AnalyticNumberTheory.Riemann.LogReading
import IPRADerivations.Core.BoundedSums
import IPRADerivations.Core.CommonLemmas
import IPRADerivations.Core.OrderCertificates
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Core.OrderTactics
import IPRADerivations.Core.RewriteTactics

/-!
# Bounds for compiled products and their binary logarithms

Elementary estimates used for the trivial range of the sentence and, later, for the floor
errors of the bit-logarithm:

* `agg_prod_le`: a compiled `prodTo` aggregate over `N` indices whose factors are at most `C`
  is at most `C^N`. The factor bound is a premise about the counter `var 0` below `N`, in the
  shifted context, which is what a nested aggregate supplies;
* `le_of_pw_two_le`, `le_of_pw_two_lt_succ`: the exponent comparisons behind `2^a ≤ 2^b`;
* `blog_zero`, `blog_le_of_le_pw` (`A ≤ 2^E` gives `b(A) ≤ E`), `blog_mono`.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open LeanProofs.ConciseIPRA
open LeanProofs.IPRA
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open PacketLanguage
open scoped Fm
open scoped LeanProofs.IPRA.Atoms
open LeanProofs.ConciseIPRA.PTm (app zero succ)
open LeanProofs.IPRA.PTm (num pred)
open LeanProofs.ConciseIPRA.Syn (var)

variable {k : Nat} {Γ : List (Fm PTm k)} {ctx : List String}

/-! ## Substitution into a symbol applied to a counter and an environment -/

theorem subst_cases_app {L m : Nat} (σ : Fin k → PTm m) (P : PR (L + 1)) (j : PTm k)
    (w : Fin L → PTm k) :
    Syn.subst σ (app P (Fin.cases j w)) =
      app P (Fin.cases (Syn.subst σ j) (fun i => Syn.subst σ (w i))) :=
  subst_counter_app σ P j w

/-! ## Products of bounded factors -/

/-- Induction for a multiplicative aggregate, with accumulator first and counter second. -/
theorem agg_mul_ind (kind : Aggregate) {name : String} (body : E (name :: ctx)) (w : Fin ctx.length → PTm k)
    (N : PTm k) (factor : PTm (k + 1))
    (zeroEq : Γ ⊢[PRAAx] aggAt kind body zero w ≐ succ zero)
    (stepEq : let ws : Fin ctx.length → PTm (k + 1) := fun i => Syn.shift (w i)
      Γ.map Fm.shift ⊢[PRAAx] aggAt kind body (succ (var 0)) ws ≐ aggAt kind body (var 0) ws * factor)
    (I : Fm PTm ((k + 1) + 1)) (hI : I.QF)
    (base : Γ ⊢[PRAAx] (I.subst (Syn.up (Syn.inst zero))).subst (Syn.inst (succ zero)))
    (step :
      let ws : Fin ctx.length → PTm (k + 1) := fun i => Syn.shift (w i)
      let a := aggAt kind body (var 0) ws
      (lt (var 0) (Syn.shift N) :: I.subst (Syn.inst a) :: Γ.map Fm.shift) ⊢[PRAAx]
        (I.subst (Syn.up (Syn.repl (succ (var 0))))).subst (Syn.inst (a * factor))) :
    Γ ⊢[PRAAx] (I.subst (Syn.up (Syn.inst N))).subst (Syn.inst (aggAt kind body N w)) := by
  let ws : Fin ctx.length → PTm (k + 1) := fun i => Syn.shift (w i)
  let a := aggAt kind body (var 0) ws
  let P := I.subst (Syn.inst a)
  suffices h : Γ ⊢[PRAAx] P.subst (Syn.inst N) by
    simpa only [P, a, ws, Fm.subst_inst, subst_aggAt, Syn.subst_var, Syn.inst_zero,
      Syn.subst_inst_shift] using h
  refine qfIndUpTo (P := P) N (ClockedDescent.subst_QF' hI _) ?_ ?_
  · simp only [P, a, ws, Fm.subst_inst, subst_aggAt, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift]
    exact Prf.eqSubst1 _ zeroEq.eqSymm base
  · simp only [P, a, ws, Fm.subst_inst, subst_aggAt, Syn.subst_var, Syn.repl_zero, subst_repl_shift]
    exact .impI (Prf.eqSubst1 _ stepEq.wk.wk.eqSymm step)

/-- Induct on a compiled product with the accumulator in variable `0` and counter in variable `1`. -/
theorem agg_prod_ind {name : String} (body : E (name :: ctx)) (w : Fin ctx.length → PTm k)
    (N : PTm k) (I : Fm PTm ((k + 1) + 1)) (hI : I.QF)
    (base : Γ ⊢[PRAAx] (I.subst (Syn.up (Syn.inst zero))).subst (Syn.inst (succ zero)))
    (step :
      let ws : Fin ctx.length → PTm (k + 1) := fun i => Syn.shift (w i)
      let a := aggAt .product body (var 0) ws
      (lt (var 0) (Syn.shift N) :: I.subst (Syn.inst a) :: Γ.map Fm.shift) ⊢[PRAAx]
        (I.subst (Syn.up (Syn.repl (succ (var 0))))).subst (Syn.inst (a * bodyAt body (var 0) ws))) :
    Γ ⊢[PRAAx] (I.subst (Syn.up (Syn.inst N))).subst (Syn.inst (aggAt .product body N w)) :=
  agg_mul_ind .product body w N (bodyAt body (var 0) (fun i => Syn.shift (w i)))
    (agg_zero_product body w) (agg_prod_succ body (var 0) _) I hI base step

/-- A compiled product over `N` indices with every factor at most `C` is at most `C^N`. -/
theorem agg_prod_le {name : String} (body : E (name :: ctx)) (w : Fin ctx.length → PTm k)
    (N C : PTm k) (C' : PTm (k + 1)) (hC : Syn.shift C = C')
    (hf : (lt (var 0) (Syn.shift N) :: Γ.map Fm.shift) ⊢[PRAAx]
      le (bodyAt body (var 0) (fun i => Syn.shift (w i))) C') :
    Γ ⊢[PRAAx] le (aggAt .product body N w) (pw C N) := by
  subst hC
  let I : Fm PTm ((k + 1) + 1) := le (var 0) (pw (Syn.shift (Syn.shift C)) (var 1))
  simpa [I, pw, Syn.subst_up_shift] using agg_prod_ind body w N I (le_QF _ _)
    (by simpa [I, pw, Syn.subst_up_shift] using le_congr (.eqRefl _) (pw_zero (Γ := Γ) C).eqSymm (le_refl (succ zero)))
    (by
      simp only [I, subst_le, pw, subst_ap2, Syn.subst_var, Syn.up_zero, Syn.up_one,
        Syn.repl_zero, Syn.inst_zero, Syn.inst_one, Syn.subst_inst_shift, subst_repl_shift, Syn.subst_up_shift]
      exact le_congr (.eqRefl _) (pw_succ _ _).eqSymm
        (Common.mul_le_mul Prf.hyp1 (hf.weaken (List.cons_subset_cons _ (List.subset_cons_self _ _)))))

/-! ## Comparing powers of two -/

theorem pw_two_lt_succ (b : PTm k) : Γ ⊢[PRAAx] lt (pw (num 2) b) (pw (num 2) (succ b)) := by
  ipra_rw [pw_succ (num 2) b]
  ipra_le! with [pw_one_le (Γ := Γ) le_one_two b]

/-- `2^b < 2^{a}` is impossible when `a ≤ b`; so `2^a ≤ 2^b` gives `a ≤ b`. -/
theorem le_of_pw_two_le {a b : PTm k} (h : Γ ⊢[PRAAx] le (pw (num 2) a) (pw (num 2) b)) :
    Γ ⊢[PRAAx] le a b := by
  ipra_rcases lt_or_le b a as hba | hle with [h]
  · exact le_lt_absurd _ (le_trans (pw_le_pw_exp le_one_two hba) h) (pw_two_lt_succ b)
  · exact hle

/-- `2^a < 2^{b+1}` gives `a ≤ b`. -/
theorem le_of_pw_two_lt_succ {a b : PTm k} (h : Γ ⊢[PRAAx] lt (pw (num 2) a) (pw (num 2) (succ b))) :
    Γ ⊢[PRAAx] le a b := by
  ipra_rcases lt_or_le b a as hba | hle with [h]
  · exact le_lt_absurd _ (pw_le_pw_exp le_one_two hba) h
  · exact hle

/-! ## The binary logarithm: zero, upper bounds, monotonicity -/

theorem blog_zero : Γ ⊢[PRAAx] blog (zero : PTm k) ≐ zero := by
  ipra_rw [readLog zero, logAgg_succ zero zero, logAgg_zero, zero_mul, zero_monus, zero_add]

/-- `A ≤ 2^E` gives `b(A) ≤ E`. -/
theorem blog_le_of_le_pw {A E : PTm k} (h : Γ ⊢[PRAAx] le A (pw (num 2) E)) :
    Γ ⊢[PRAAx] le (blog A) E := by
  ipra_rcases zero_or_succ A as hA | hA with [h]
  · ipra_rw [hA, blog_zero]; exact zero_le E
  · exact le_of_pw_two_le (le_trans (by ipra_rw [hA]; exact blog_le (pred A)) h)

/-- The compiled binary logarithm is nondecreasing. -/
theorem blog_mono {x y : PTm k} (h : Γ ⊢[PRAAx] le x y) : Γ ⊢[PRAAx] le (blog x) (blog y) := by
  ipra_rcases zero_or_succ x as hx | hx with [h]
  · ipra_rw [hx, blog_zero]; exact zero_le _
  · have hy := Common.pos_of_one_le (show ((x ≐ succ (pred x)) :: Γ) ⊢[PRAAx] le (succ zero) y by ipra_le! with [hx, h])
    exact le_of_pw_two_lt_succ (lt_of_le_of_lt (le_trans (by ipra_rw [hx]; exact blog_le (pred x)) h)
      (by ipra_rw [hy]; exact lt_blog (pred y)))

/-! ## Sums whose terms vanish after the first -/

/-- If every term after the first vanishes, the running sum is constant from index `1` on. -/
theorem agg_sum_from_one {name : String} (body : E (name :: ctx)) (w : Fin ctx.length → PTm k)
    (N : PTm k)
    (hf : (Γ.map Fm.shift) ⊢[PRAAx]
      bodyAt body (succ (var 0)) (fun i => Syn.shift (w i)) ≐ zero) :
    Γ ⊢[PRAAx] aggAt .total body (succ N) w ≐ aggAt .total body (succ zero) w := by
  let ws : Fin ctx.length → PTm (k + 1) := fun i => Syn.shift (w i)
  let P : Fm PTm (k + 1) :=
    aggAt .total body (succ (var 0)) ws ≐ Syn.shift (aggAt .total body (succ zero) w)
  simpa only [P, ws, aggAt, Fm.subst_eq, subst_cases_app, ConciseIPRA.PTm.subst_succ, Syn.subst_var,
    Syn.inst_zero, Syn.subst_inst_shift] using qfIndUpTo (P := P) N trivial
    (by simp only [P, ws, aggAt, Fm.subst_eq, subst_cases_app, ConciseIPRA.PTm.subst_succ, Syn.subst_var,
          Syn.inst_zero, Syn.subst_inst_shift]; exact .eqRefl _)
    (by simp only [P, ws, aggAt, Fm.subst_eq, subst_cases_app, ConciseIPRA.PTm.subst_succ, Syn.subst_var,
          Syn.repl_zero, subst_repl_shift]
        exact .impI ((agg_sum_succ body (succ (var 0)) ws).eqTrans
          ((congrAdd (.eqRefl _) (hf.weaken (List.subset_cons_of_subset _ (List.subset_cons_self _ _)))).eqTrans
            ((add_zero _).eqTrans Prf.hyp1))))

/-- A nonempty sum whose later terms vanish is its term at zero. -/
theorem agg_sum_first {name : String} (body : E (name :: ctx)) (w : Fin ctx.length → PTm k) {J : PTm k}
    (hJ : Γ ⊢[PRAAx] le (succ zero) J)
    (hf : (Γ.map Fm.shift) ⊢[PRAAx] bodyAt body (succ (var 0)) (fun i => Syn.shift (w i)) ≐ zero) :
    Γ ⊢[PRAAx] aggAt .total body J w ≐ bodyAt body zero w :=
  (aggAt_bound_congr .total body w (Common.pos_of_one_le hJ)).eqTrans
    ((agg_sum_from_one body w (pred J) hf).eqTrans ((agg_sum_succ body zero w).eqTrans
      ((congrAdd (agg_zero_total body w) (.eqRefl _)).eqTrans (zero_add _))))

theorem pw_two_eq (a : PTm k) : Γ ⊢[PRAAx] pw a (num 2) ≐ a * a := by
  have e0 : Γ ⊢[PRAAx] pw a (num 0) ≐ succ zero := pw_zero a
  have e1 : Γ ⊢[PRAAx] pw a (num 1) ≐ pw a (num 0) * a := pw_succ a (num 0)
  have e2 : Γ ⊢[PRAAx] pw a (num 2) ≐ pw a (num 1) * a := pw_succ a (num 1)
  ipra_lc natEq e2 + 𝔞 a * natEq e1 + 𝔞 a ^ 2 * natEq e0

theorem pw_four_eq (a : PTm k) : Γ ⊢[PRAAx] pw a (num 4) ≐ a * a * a * a := by
  have e0 : Γ ⊢[PRAAx] pw a (num 0) ≐ succ zero := pw_zero a
  have e1 : Γ ⊢[PRAAx] pw a (num 1) ≐ pw a (num 0) * a := pw_succ a (num 0)
  have e2 : Γ ⊢[PRAAx] pw a (num 2) ≐ pw a (num 1) * a := pw_succ a (num 1)
  have e3 : Γ ⊢[PRAAx] pw a (num 3) ≐ pw a (num 2) * a := pw_succ a (num 2)
  have e4 : Γ ⊢[PRAAx] pw a (num 4) ≐ pw a (num 3) * a := pw_succ a (num 3)
  ipra_lc natEq e4 + 𝔞 a * natEq e3 + 𝔞 a ^ 2 * natEq e2 + 𝔞 a ^ 3 * natEq e1 + 𝔞 a ^ 4 * natEq e0

/-- For `X ≥ 1`: `X ≤ 2^{b(X)+1}`. -/
theorem le_pw_blog {X : PTm k} (hx : Γ ⊢[PRAAx] le (succ zero) X) :
    Γ ⊢[PRAAx] le X (pw (num 2) (succ (blog X))) := by
  have hX : Γ ⊢[PRAAx] X ≐ succ (pred X) := Common.pos_of_one_le hx
  have e : Γ ⊢[PRAAx] blog (succ (pred X)) ≐ blog X := (congrAp1 logCode hX).eqSymm
  exact le_of_lt (lt_congr hX.eqSymm (congrAp2 powF (congrSucc e) (.eqRefl _)) (lt_blog (pred X)))

/-- Raising `X` successively to `M`, `b(X)`, and `R` gives a bound with dyadic exponent
`(b(X) + 1) * M * b(X) * R`. -/
theorem nested_pw_le_dyadic {X : PTm k} (hx : Γ ⊢[PRAAx] le (succ zero) X) (M R : PTm k) :
    Γ ⊢[PRAAx] le (pw (pw (pw X M) (blog X)) R)
      (pw (num 2) (succ (blog X) * M * blog X * R)) := by
  have raise {a e : PTm k} (d : PTm k) (h : Γ ⊢[PRAAx] le a (pw (num 2) e)) :
      Γ ⊢[PRAAx] le (pw a d) (pw (num 2) (e * d)) :=
    le_congr (.eqRefl _) (pw_pow _ _ _) (pw_le_pw d h)
  exact raise R (raise (blog X) (raise M (le_pw_blog hx)))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
