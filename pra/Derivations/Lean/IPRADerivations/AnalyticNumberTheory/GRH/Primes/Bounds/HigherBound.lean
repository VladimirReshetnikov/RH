import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.LayerSplit
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Polynomials.FactorBudget
import IPRADerivations.Foundations.FiniteObservations.MetricKernel

/-!
# GRH in iPRA, step 50: the higher layers are small

The exponent bound `degreeBound` of `GRH/Primes/Bounds/TrivialRange` is now closed (`degree_bound_closed`): it is
`GRH/Arithmetic/Polynomials/DegreeReduction.degree_of_factor` applied to `GRH/Arithmetic/Residue/ResidueWord.factor_of_word` applied to the
derived `GRH/Arithmetic/Polynomials/FactorBudget.factor_word_bound`. So the trivial-range bounds hold without premise
(`primeProduct_le_closed`, `bits_le_closed`).

The higher layers of the compiled product (`GRH/Evaluators/Shared/LayerSplit.higherLayers`)

    H_m(x) = Π_{p ≤ x} [p prime] Π_{1 ≤ j < b(x)} [p^{j+1} ≤ x] p^{rootDegree(m, 0, 0, 1, p, j+1)}

are small (`higher_layers_le`): with `s = isqrt x`,

    H_m(x) ≤ ((x^m)^{b(x)})^{s+1}.

Only primes `p ≤ s` contribute. For `p ≥ s + 1` and `j ≥ 1`, `p^{j+1} ≥ p² ≥ (s + 1)² > x`
(`Core/Pairing.lt_isqrt_succ_sq`), so every higher factor of `p` is `1` (`inner_hi_le_one`,
`outer_hi_le_one`). For every `p`, each of the `b(x)` higher factors is at most `x^m` (exponent at most
`m` by `degree_bound_closed`, `inner_hi_le`, `outer_hi_le`). The packet product over `p < x + 1` is
then bounded using exponent `min(N, s+1)` for every prefix of length `N` (`agg_prod_le_cut`).

The binary-logarithm form (`higher_bits_le`): `b(H_m(x)) ≤ (b(x)+1)·m·b(x)·(s+1)`.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open LeanProofs.ConciseIPRA
open LeanProofs.IPRA
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.PacketLanguage (primeCode)
open PacketLanguage RiemannIPRA
open LeanProofs.IPRA.Foundations.FiniteObservations.MetricKernel (meet meet_left meet_right meet_le_right)
open scoped Fm
open scoped LeanProofs.IPRA.Atoms
open LeanProofs.ConciseIPRA.PTm (app zero succ)
open LeanProofs.IPRA.PTm (num pred)
open LeanProofs.ConciseIPRA.Syn (var)

variable {k : Nat} {Γ : List (Fm PTm k)} {ctx : List String}

/-! ## The exponent bound, closed -/

/-- `degreeBound`, derived in the empty context. -/
theorem degree_bound_closed : ([] : List (Fm PTm 3)) ⊢[PRAAx] degreeBound :=
  degree_of_factor (factor_of_word factor_word_bound)

/-- `A_m(X) ≤ ((X^m)^{b(X)})^{X+1}`, without premise. -/
theorem primeProduct_le_closed (M X : PTm k) (hx : Γ ⊢[PRAAx] le (succ zero) X) :
    Γ ⊢[PRAAx] le (app primeProduct (five M zero zero (succ zero) X))
      (pw (pw (pw X M) (blog X)) (X + num 1)) :=
  primeProduct_le degree_bound_closed M X hx

/-- `b(A_M(X)) ≤ (b(X)+1)·M·b(X)·(X+1)`, without premise. -/
theorem bits_le_closed (M X : PTm k) (hx : Γ ⊢[PRAAx] le (succ zero) X) :
    Γ ⊢[PRAAx] le (bitsTm M X) (bitsBound M X) :=
  bits_le degree_bound_closed M X hx

/-! ## A shift and a cut product bound -/

theorem shift_lt_mul {a b c : PTm k} (h : Γ ⊢[PRAAx] lt a (b * c)) :
    Γ.map Fm.shift ⊢[PRAAx] lt (Syn.shift a) (Syn.shift b * Syn.shift c) := by
  simpa only [Syn.shift, PTm.subst_mul] using Order.shift_lt h

/-- A compiled product over `N` indices whose factors are at most `C ≥ 1`, and at most `1` from the
index `S` on, is at most `C^S`. -/
theorem agg_prod_le_cut {name : String} (body : E (name :: ctx)) (w : Fin ctx.length → PTm k)
    (N C S : PTm k) (C' : PTm (k + 1)) (hC : Syn.shift C = C')
    (hC1 : Γ ⊢[PRAAx] le (succ zero) C)
    (hlo : (lt (var 0) (Syn.shift N) :: Γ.map Fm.shift) ⊢[PRAAx]
      le (bodyAt body (var 0) (fun i => Syn.shift (w i))) C')
    (hhi : (le (Syn.shift S) (var 0) :: lt (var 0) (Syn.shift N) :: Γ.map Fm.shift) ⊢[PRAAx]
      le (bodyAt body (var 0) (fun i => Syn.shift (w i))) (succ zero)) :
    Γ ⊢[PRAAx] le (aggAt .product body N w) (pw C S) := by
  subst hC
  let I : Fm PTm ((k + 1) + 1) :=
    le (var 0) (pw (Syn.shift (Syn.shift C)) (meet (var 1) (Syn.shift (Syn.shift S))))
  suffices h : Γ ⊢[PRAAx] (I.subst (Syn.up (Syn.inst N))).subst (Syn.inst (aggAt .product body N w)) by
    exact le_trans (by simpa [I, pw, meet, Syn.subst_up_shift] using h) (pw_le_pw_exp hC1 (meet_le_right N S))
  refine agg_prod_ind body w N I (le_QF _ _) ?_ ?_
  · simpa [I, pw, meet, Syn.subst_up_shift] using
      le_congr (.eqRefl _) ((congrAp2 powF (meet_left (zero_le (Γ := Γ) S)) (.eqRefl C)).eqTrans (pw_zero C)).eqSymm (le_refl (succ zero))
  · let ws : Fin ctx.length → PTm (k + 1) := fun i => Syn.shift (w i)
    let P := le (aggAt .product body (var 0) ws) (pw (Syn.shift C) (meet (var 0) (Syn.shift S)))
    let Δ : List (Fm PTm (k + 1)) := lt (var 0) (Syn.shift N) :: P :: Γ.map Fm.shift
    suffices hstep : Δ ⊢[PRAAx] le (aggAt .product body (var 0) ws * bodyAt body (var 0) ws)
        (pw (Syn.shift C) (meet (succ (var 0)) (Syn.shift S))) by
      simpa [I, Δ, P, ws, pw, meet, Syn.subst_up_shift] using hstep
    exact .orE (lt_or_le (var 0) (Syn.shift S))
      (le_congr (.eqRefl _) ((pw_succ _ _).eqSymm.eqTrans (congrAp2 powF (meet_left Prf.hyp0) (.eqRefl (Syn.shift C))).eqSymm)
        (Common.mul_le_mul (le_congr (.eqRefl _) (congrAp2 powF (meet_left (le_of_lt Prf.hyp0)) (.eqRefl (Syn.shift C))) (Prf.hyp1 : Δ ⊢[PRAAx] P).wk)
          (hlo.weaken (List.cons_subset_cons _ (List.subset_cons_self _ _))).wk))
      (le_congr (.eqRefl _) ((Common.mul_one_right _).eqTrans
          (congrAp2 powF (meet_right (le_trans Prf.hyp0 (le_succ_self _))) (.eqRefl (Syn.shift C))).eqSymm)
        (Common.mul_le_mul (le_congr (.eqRefl _) (congrAp2 powF (meet_right Prf.hyp0) (.eqRefl (Syn.shift C))) (Prf.hyp1 : Δ ⊢[PRAAx] P).wk)
          (hhi.weaken (List.cons_subset_cons _ (List.cons_subset_cons _ (List.subset_cons_self _ _))))))

/-! ## The higher factors are at most `x^m` -/

/-- Variables of `e = (p, m, 0, 0, 1, x)`: the higher factor at `j` is at most `x^m`. -/
theorem inner_hi_le (i : PTm k) (e : Fin 6 → PTm k) (hx : Γ ⊢[PRAAx] le (succ zero) (e 5))
    (hpc : Γ ⊢[PRAAx] le (succ zero) (ap1 primeCode (e 0)))
    (h2 : e 2 = zero) (h3 : e 3 = zero) (h4 : e 4 = succ zero) :
    Γ ⊢[PRAAx] le (bodyAt innerHi i e) (pw (e 5) (e 1)) :=
  le_congr (readInnerHi i e).eqSymm (.eqRefl _)
    (ite_le (inner_factor_le degree_bound_closed i e hx hpc h2 h3 h4) (pw_one_le hx (e 1)))

/-- The higher factor of every `p` is at most `(x^m)^{b(x)}`. -/
theorem outer_hi_le (p : PTm k) (w : Fin 5 → PTm k) (hx : Γ ⊢[PRAAx] le (succ zero) (w 4))
    (h1 : w 1 = zero) (h2 : w 2 = zero) (h3 : w 3 = succ zero) :
    Γ ⊢[PRAAx] le (bodyAt outerHi p w) (pw (pw (w 4) (w 0)) (blog (w 4))) := by
  refine le_congr (readOuterHi p w).eqSymm (.eqRefl _) (prime_power_product_le innerHi p w hx ?_)
  intro Δ hx' hp'
  exact inner_hi_le _ _ hx' hp'
    (by show Syn.shift (w 1) = zero; simp [h1, Syn.shift])
    (by show Syn.shift (w 2) = zero; simp [h2, Syn.shift])
    (by show Syn.shift (w 3) = succ zero; simp [h3, Syn.shift])

/-! ## Above the square root the higher factors are `1` -/

/-- Variables of `e = (p, m, 0, 0, 1, x)`: for `1 ≤ p` and `x < p²` the higher factor at `j` is at
most `1` (at `j = 0` it is masked; for `j ≥ 1`, `p^{j+1} ≥ p² > x`). -/
theorem inner_hi_le_one (i : PTm k) (e : Fin 6 → PTm k) (hp1 : Γ ⊢[PRAAx] le (succ zero) (e 0))
    (hpx : Γ ⊢[PRAAx] lt (e 5) (e 0 * e 0)) :
    Γ ⊢[PRAAx] le (bodyAt innerHi i e) (succ zero) := by
  refine le_congr (readInnerHi i e).eqSymm (.eqRefl _)
    (.orE (zero_or_succ i) (le_congr (ite_of_zero Prf.hyp0).eqSymm (.eqRefl _) (le_refl (succ zero))) ?_)
  have hi : ((i ≐ succ (pred i)) :: Γ) ⊢[PRAAx] i ≐ succ (pred i) := Prf.hyp0
  have hi1 : ((i ≐ succ (pred i)) :: Γ) ⊢[PRAAx] le (succ zero) i :=
    le_congr (.eqRefl _) hi.eqSymm (Order.succ_le_succ (zero_le _))
  exact le_congr ((ite_of_succ hi).eqTrans ((readInner i e).eqTrans (ite_of_zero (leBit_of_lt
    (lt_of_lt_of_le (lt_congr (.eqRefl _) (pw_two_eq (e 0)).eqSymm hpx.wk)
      (pw_le_pw_exp hp1.wk (by ipra_le sl hi1))))))).eqSymm (.eqRefl _) (le_refl (succ zero))

/-- For `1 ≤ p` and `x < p²` the higher factor of `p` is at most `1`. -/
theorem outer_hi_le_one (p : PTm k) (w : Fin 5 → PTm k) (hp1 : Γ ⊢[PRAAx] le (succ zero) p)
    (hpx : Γ ⊢[PRAAx] lt (w 4) (p * p)) :
    Γ ⊢[PRAAx] le (bodyAt outerHi p w) (succ zero) :=
  le_congr (readOuterHi p w).eqSymm (.eqRefl _)
    (ite_le (le_congr (.eqRefl _) (pw_base_one _)
      (agg_prod_le innerHi (Fin.cases p w) (blog (w 4)) (succ zero) (succ zero)
        (by show Syn.shift (succ zero : PTm k) = succ zero; simp [Syn.shift])
        (inner_hi_le_one (var 0) (fun i => Syn.shift ((Fin.cases p w : Fin 6 → PTm k) i))
          (Order.shift_one_le hp1) (shift_lt_mul hpx)).wk)) (le_refl _))

/-! ## The higher layers -/

/-- For `m ≥ 1` and `x ≥ 2`: `H_m(x) ≤ ((x^m)^{b(x)})^{isqrt(x)+1}`. (`m ≥ 1` is not used.) -/
theorem higher_layers_le (m x : PTm k) (_hm : Γ ⊢[PRAAx] le (succ zero) m)
    (hx : Γ ⊢[PRAAx] le (num 2) x) :
    Γ ⊢[PRAAx] le (higherLayers m x) (pw (pw (pw x m) (blog x)) (succ (isqrt x))) :=
  let w5 : Fin 5 → PTm k := five m zero zero (succ zero) x
  let hx1 : Γ ⊢[PRAAx] le (succ zero) x := le_trans le_one_two hx
  let e : Γ ⊢[PRAAx] isqrt x + succ zero ≐ succ (isqrt x) := (succ_eq_add_one (isqrt x)).eqSymm
  agg_prod_le_cut outerHi w5 (succ x) (pw (pw x m) (blog x)) (succ (isqrt x))
    (pw (pw (Syn.shift x) (Syn.shift m)) (blog (Syn.shift x)))
    (by simp only [Syn.shift, pw, blog, subst_ap2, subst_ap1])
    (pw_one_le (pw_one_le hx1 m) (blog x))
    (outer_hi_le (var 0) (fun i => Syn.shift (w5 i)) (Order.shift_one_le hx1).wk
      (by show Syn.shift (zero : PTm k) = zero; simp [Syn.shift])
      (by show Syn.shift (zero : PTm k) = zero; simp [Syn.shift])
      (by show Syn.shift (succ zero : PTm k) = succ zero; simp [Syn.shift]))
    (outer_hi_le_one (var 0) (fun i => Syn.shift (w5 i))
      (le_trans (Order.shift_one_le (Order.succ_le_succ (zero_le _))).wk.wk Prf.hyp0)
      (lt_of_lt_of_le (shift_lt_mul (lt_congr (.eqRefl _) (congrMul e e) (lt_isqrt_succ_sq x))).wk.wk
        (Common.mul_le_mul Prf.hyp0 Prf.hyp0)))

/-- For `m ≥ 1` and `x ≥ 2`: `b(H_m(x)) ≤ (b(x)+1)·m·b(x)·(isqrt(x)+1)`. -/
theorem higher_bits_le (m x : PTm k) (hm : Γ ⊢[PRAAx] le (succ zero) m)
    (hx : Γ ⊢[PRAAx] le (num 2) x) :
    Γ ⊢[PRAAx] le (blog (higherLayers m x)) (succ (blog x) * m * blog x * succ (isqrt x)) :=
  blog_le_of_le_pw (le_trans (higher_layers_le m x hm hx)
    (nested_pw_le_dyadic (le_trans le_one_two hx) m (succ (isqrt x))))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
