import IPRADerivations.AnalyticNumberTheory.Riemann.AggregateReading
import IPRADerivations.AnalyticNumberTheory.Riemann.ProductBounds

/-! # Powers in bounded aggregates of the arithmetic packet language -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.Riemann.AggregatePowers

open_ipra
open PacketLanguage
open LeanProofs.IPRA.AnalyticNumberTheory.GRH

variable {k : Nat} {Γ : List (Fm PTm k)}

/-- Sum two pointwise enclosures of powered factors in their dyadic exponent
coordinates. The product and the weight tables may have different parameters. -/
theorem agg_dyadic_bounds {p l u : String} {pc lc uc : List String}
    (body : E (p :: pc)) (lower : E (l :: lc)) (upper : E (u :: uc))
    (w : Fin pc.length → PTm k) (a : Fin lc.length → PTm k) (b : Fin uc.length → PTm k)
    (N D : PTm k)
    (h : let x := pw (bodyAt body (var 0) (fun i => Syn.shift (w i))) (Syn.shift D)
      (lt (var 0) (Syn.shift N) :: Γ.map Fm.shift) ⊢[PRAAx]
        le (pw (num 2) (bodyAt lower (var 0) (fun i => Syn.shift (a i)))) x ⋏
        le x (pw (num 2) (bodyAt upper (var 0) (fun i => Syn.shift (b i))))) :
    Γ ⊢[PRAAx]
      le (pw (num 2) (aggAt .total lower N a)) (pw (aggAt .product body N w) D) ⋏
      le (pw (aggAt .product body N w) D) (pw (num 2) (aggAt .total upper N b)) := by
  let ws : Fin pc.length → PTm (k + 1) := fun i => Syn.shift (w i)
  let as' : Fin lc.length → PTm (k + 1) := fun i => Syn.shift (a i)
  let bs : Fin uc.length → PTm (k + 1) := fun i => Syn.shift (b i)
  let P : Fm PTm (k + 1) :=
    le (pw (num 2) (aggAt .total lower (var 0) as'))
      (pw (aggAt .product body (var 0) ws) (Syn.shift D)) ⋏
    le (pw (aggAt .product body (var 0) ws) (Syn.shift D))
      (pw (num 2) (aggAt .total upper (var 0) bs))
  suffices hP : Γ ⊢[PRAAx] P.subst (Syn.inst N) by
    simpa only [P, ws, as', bs, Fm.subst_and, pw, subst_le, subst_ap2, subst_aggAt,
      PTm.subst_num, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using hP
  refine qfIndUpTo (P := P) N ⟨le_QF _ _, le_QF _ _⟩ ?_ ?_
  · simp only [P, ws, as', bs, Fm.subst_and, pw, subst_le, subst_ap2, subst_aggAt,
      PTm.subst_num, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift]
    have e := (congrAp2 powF (.eqRefl D) (agg_zero_product (Γ := Γ) body w)).eqTrans (pw_base_one D)
    have zeroSum {name : String} {c : List String} (f : E (name :: c)) (v : Fin c.length → PTm k) :
        Γ ⊢[PRAAx] pw (num 2) (aggAt .total f zero v) ≐ succ zero :=
      (congrAp2 powF (agg_zero_total f v) (.eqRefl _)).eqTrans (pw_zero _)
    exact .andI (le_congr (zeroSum lower a).eqSymm e.eqSymm (le_refl _))
      (le_congr e.eqSymm (zeroSum upper b).eqSymm (le_refl _))
  · simp only [P, ws, as', bs, Fm.subst_and, pw, subst_le, subst_ap2, subst_aggAt,
      PTm.subst_num, Syn.subst_var, Syn.repl_zero, subst_repl_shift]
    refine .impI ?_
    let Δ := lt (var 0) (Syn.shift N) :: P :: Γ.map Fm.shift
    have ih : Δ ⊢[PRAAx] P := Prf.hyp1
    have point := h.weaken (List.cons_subset_cons _ (List.subset_cons_self P _))
    have e := (congrAp2 powF (.eqRefl (Syn.shift D))
      (agg_prod_succ (Γ := Δ) body (var 0) ws)).eqTrans (pw_mul_bases _ _ _)
    have stepSum {name : String} {c : List String} (f : E (name :: c)) (v : Fin c.length → PTm (k + 1)) :
        Δ ⊢[PRAAx] pw (num 2) (aggAt .total f (succ (var 0)) v) ≐
          pw (num 2) (aggAt .total f (var 0) v) * pw (num 2) (bodyAt f (var 0) v) :=
      (congrAp2 powF (agg_sum_succ f (var 0) v) (.eqRefl _)).eqTrans (pw_add _ _ _)
    exact .andI
      (le_congr (stepSum lower as').eqSymm e.eqSymm (Common.mul_le_mul ih.andE₁ point.andE₁))
      (le_congr e.eqSymm (stepSum upper bs).eqSymm (Common.mul_le_mul ih.andE₂ point.andE₂))

/-- Reading a product whose factors are powers of one base adds their exponents. -/
theorem agg_prod_eq_pw_sum {p e : String} {pc ec : List String}
    (body : E (p :: pc)) (exponent : E (e :: ec))
    (w : Fin pc.length → PTm k) (v : Fin ec.length → PTm k) (N a : PTm k)
    (h : (lt (var 0) (Syn.shift N) :: Γ.map Fm.shift) ⊢[PRAAx]
      bodyAt body (var 0) (fun i => Syn.shift (w i)) ≐
        pw (Syn.shift a) (bodyAt exponent (var 0) (fun i => Syn.shift (v i)))) :
    Γ ⊢[PRAAx] aggAt .product body N w ≐ pw a (aggAt .total exponent N v) := by
  let ws : Fin pc.length → PTm (k + 1) := fun i => Syn.shift (w i)
  let vs : Fin ec.length → PTm (k + 1) := fun i => Syn.shift (v i)
  let P : Fm PTm (k + 1) :=
    aggAt .product body (var 0) ws ≐ pw (Syn.shift a) (aggAt .total exponent (var 0) vs)
  suffices hP : Γ ⊢[PRAAx] P.subst (Syn.inst N) by
    simpa only [P, ws, vs, Fm.subst_eq, pw, subst_ap2, subst_aggAt, Syn.subst_var,
      Syn.inst_zero, Syn.subst_inst_shift] using hP
  refine qfIndUpTo (P := P) N trivial ?_ ?_
  · simp only [P, ws, vs, Fm.subst_eq, pw, subst_ap2, subst_aggAt, Syn.subst_var,
      Syn.inst_zero, Syn.subst_inst_shift]
    exact (agg_zero_product body w).eqTrans
      ((congrAp2 powF (agg_zero_total exponent v) (.eqRefl a)).eqTrans (pw_zero a)).eqSymm
  · simp only [P, ws, vs, Fm.subst_eq, pw, subst_ap2, subst_aggAt, Syn.subst_var,
      Syn.repl_zero, subst_repl_shift]
    refine .impI ((agg_prod_succ body (var 0) ws).eqTrans ?_)
    have factor := h.weaken (List.cons_subset_cons _ (List.subset_cons_self P _))
    exact (congrMul (Prf.hyp1 (φ := P)) factor).eqTrans
      ((congrAp2 powF (agg_sum_succ exponent (var 0) vs) (.eqRefl _)).eqTrans
        (pw_add _ _ _)).eqSymm

theorem shift_fin_cases {n : Nat} (x : PTm k) (w : Fin n → PTm k) :
    (fun i => Syn.shift ((Fin.cases x w : Fin (n + 1) → PTm k) i)) =
      (Fin.cases (Syn.shift x) (fun i => Syn.shift (w i)) : Fin (n + 1) → PTm (k + 1)) := by
  funext i
  cases i using Fin.cases <;> rfl

#print axioms agg_dyadic_bounds
#print axioms agg_prod_eq_pw_sum

end LeanProofs.IPRA.AnalyticNumberTheory.Riemann.AggregatePowers
