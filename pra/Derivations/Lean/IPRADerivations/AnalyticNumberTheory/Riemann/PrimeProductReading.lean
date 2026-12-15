import IPRADerivations.AnalyticNumberTheory.Riemann.CallReading
import IPRADerivations.AnalyticNumberTheory.Riemann.ProductBounds
import IPRADerivations.Foundations.FiniteObservations.MetricKernel

/-! Read the two levels of a prime product and bound a compiled product with a cutoff. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open LeanProofs.ConciseIPRA
open LeanProofs.IPRA
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open PacketLanguage RiemannIPRA
open LeanProofs.IPRA.Signum (sg sg_zero sg_succ)
open scoped Fm
open scoped LeanProofs.IPRA.Atoms
open LeanProofs.ConciseIPRA.PTm (app zero succ)
open LeanProofs.IPRA.PTm (monus num pred)
open LeanProofs.ConciseIPRA.Syn (var)

variable {k : Nat} {Γ : List (Fm PTm k)} {ctx : List String}

open LeanProofs.IPRA.Foundations.FiniteObservations.MetricKernel (meet meet_left meet_right meet_le_right)

/-! ## The compiled prime product -/

/-- The factor `p^{e}` of the prime power `p^{j+1} ≤ x`, or `1`. -/
abbrev innerBody : E ["j", "p", "d", "H", "u", "v", "x"] :=
  iteE (leB (powE (v "p") (v "j" + 1)) (v "x"))
    (powE (v "p") (call PacketPolynomial.rootDegree [v "d", v "H", v "u", v "v", v "p", v "j" + 1])) 1

/-- The factor of `p`: the product over its powers if `p` is prime, else `1`. -/
abbrev outerBody : E ["p", "d", "H", "u", "v", "x"] :=
  iteE (call primeCode [v "p"]) (prodTo "j" (call logCode [v "x"]) innerBody) 1

theorem readPrimeProduct (w : Fin 5 → PTm k) :
    Γ ⊢[PRAAx] app primeProduct w ≐ aggAt .product outerBody (w 4 + num 1) w :=
  readAgg .product "p" outerBody (readAdd (readVar _ _) (readNum _ _))

theorem readOuter (p : PTm k) (w : Fin 5 → PTm k) :
    Γ ⊢[PRAAx] bodyAt outerBody p w ≐
      sg (ap1 primeCode p) * aggAt .product innerBody (blog (w 4)) (Fin.cases p w) +
        monus (succ zero) (ap1 primeCode p) * num 1 :=
  readIte (readCall1 primeCode (readVar _ _))
    (readAgg .product "j" innerBody (readCall1 logCode (readVar _ _))) (readNum 1 _)

theorem readInner (i : PTm k) (e : Fin 6 → PTm k) :
    Γ ⊢[PRAAx] bodyAt innerBody i e ≐
      sg (leBit (pw (e 0) (i + num 1)) (e 5)) *
          pw (e 0) (app PacketPolynomial.rootDegree (six (e 1) (e 2) (e 3) (e 4) (e 0) (i + num 1))) +
        monus (succ zero) (leBit (pw (e 0) (i + num 1)) (e 5)) * num 1 :=
  readIte (readLeB (readPow (readVar _ _) (readAdd (readVar _ _) (readNum _ _))) (readVar _ _))
    (readPow (readVar _ _) (readCall6 _ (readVar _ _) (readVar _ _) (readVar _ _) (readVar _ _)
      (readVar _ _) (readAdd (readVar _ _) (readNum _ _))))
    (readNum _ _)

/-- Bound the product over powers of `p`, with factor `1` when the prime test fails. -/
theorem prime_power_product_le (body : E ["j", "p", "d", "H", "u", "v", "x"])
    (p : PTm k) (w : Fin 5 → PTm k) (hx : Γ ⊢[PRAAx] le (succ zero) (w 4))
    (hfactor : ∀ {Δ : List (Fm PTm (k + 1))},
      (Δ ⊢[PRAAx] le (succ zero) (Syn.shift (w 4))) →
      (Δ ⊢[PRAAx] le (succ zero) (ap1 primeCode (Syn.shift p))) →
      (Δ ⊢[PRAAx] le (bodyAt body (var 0) (fun i => Syn.shift ((Fin.cases p w : Fin 6 → PTm k) i)))
        (pw (Syn.shift (w 4)) (Syn.shift (w 0))))) :
    Γ ⊢[PRAAx] le (sg (ap1 primeCode p) * aggAt .product body (blog (w 4)) (Fin.cases p w) +
      monus (succ zero) (ap1 primeCode p) * num 1) (pw (pw (w 4) (w 0)) (blog (w 4))) := by
  refine .orE (zero_or_succ (ap1 primeCode p)) ?_ ?_
  · exact le_congr (ite_of_zero Prf.hyp0).eqSymm (.eqRefl _)
      (pw_one_le (pw_one_le hx.wk (w 0)) (blog (w 4)))
  · let Δ : List (Fm PTm k) := (ap1 primeCode p ≐ succ (pred (ap1 primeCode p))) :: Γ
    have hq : Δ ⊢[PRAAx] ap1 primeCode p ≐ succ (pred (ap1 primeCode p)) := Prf.hyp0
    have hp : Δ ⊢[PRAAx] le (succ zero) (ap1 primeCode p) :=
      le_congr (.eqRefl _) hq.eqSymm (Order.succ_le_succ (zero_le _))
    have hps : Δ.map Fm.shift ⊢[PRAAx] le (succ zero) (ap1 primeCode (Syn.shift p)) := by
      simpa only [Syn.shift, subst_ap1] using Order.shift_one_le hp
    exact le_congr (ite_of_succ hq).eqSymm (.eqRefl _)
      (agg_prod_le (Γ := Δ) body (Fin.cases p w) (blog (w 4)) (pw (w 4) (w 0))
        (pw (Syn.shift (w 4)) (Syn.shift (w 0))) (by simp only [Syn.shift, pw, subst_ap2])
        (hfactor (Order.shift_one_le (hx.weaken (List.subset_cons_self _ _))).wk hps.wk))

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

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
