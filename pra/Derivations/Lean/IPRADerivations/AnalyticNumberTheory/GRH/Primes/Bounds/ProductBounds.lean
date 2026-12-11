import IPRADerivations.Core.ClockedDescent
import ConciseIPRA.Lindenbaum
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.LogReading
import IPRADerivations.Core.BoundedSums
import IPRADerivations.Core.CommonLemmas
import IPRADerivations.Core.OrderCertificates
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Core.OrderTactics
import IPRADerivations.Core.RewriteTactics

/-!
# GRH in iPRA, step 5: bounds for compiled products and their binary logarithms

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
  have h : Γ ⊢[PRAAx] (I.subst (Syn.up (Syn.inst N))).subst (Syn.inst (aggAt .product body N w)) := by
    refine agg_prod_ind body w N I (le_QF _ _) ?_ ?_
    · simpa [I, pw, Syn.subst_up_shift] using
        le_congr (.eqRefl _) (pw_zero (Γ := Γ) C).eqSymm (le_refl (succ zero))
    · simp only [I, subst_le, pw, subst_ap2, Syn.subst_var, Syn.up_zero, Syn.up_one,
        Syn.repl_zero, Syn.inst_zero, Syn.inst_one, Syn.subst_inst_shift, subst_repl_shift, Syn.subst_up_shift]
      exact le_congr (.eqRefl _) (pw_succ _ _).eqSymm
        (Common.mul_le_mul Prf.hyp1 (hf.weaken (List.cons_subset_cons _ (List.subset_cons_self _ _))))
  simpa [I, pw, Syn.subst_up_shift] using h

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
  · ipra_rw [hA, blog_zero]
    exact zero_le E
  · have h1 := le_congr (.eqRefl _) hA.eqSymm (blog_le (pred A))
    ipra_rw [← hA] at h1
    exact le_of_pw_two_le (le_trans h1 h)

/-- The compiled binary logarithm is nondecreasing. -/
theorem blog_mono {x y : PTm k} (h : Γ ⊢[PRAAx] le x y) : Γ ⊢[PRAAx] le (blog x) (blog y) := by
  ipra_rcases zero_or_succ x as hx | hx with [h]
  · ipra_rw [hx, blog_zero]
    exact zero_le _
  · -- `y = (y ∸ 1) + 1` because `1 ≤ x ≤ y`.
    have hy1 : ((x ≐ succ (pred x)) :: Γ) ⊢[PRAAx] le (succ zero) y := by ipra_le! with [hx, h]
    have hy := Common.pos_of_one_le hy1
    have lo := le_congr (.eqRefl _) hx.eqSymm (blog_le (pred x))
    have hi := lt_congr hy.eqSymm (.eqRefl _) (lt_blog (pred y))
    ipra_rw [← hx] at lo
    ipra_rw [← hy] at hi
    exact le_of_pw_two_lt_succ (lt_of_le_of_lt (le_trans lo h) hi)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
