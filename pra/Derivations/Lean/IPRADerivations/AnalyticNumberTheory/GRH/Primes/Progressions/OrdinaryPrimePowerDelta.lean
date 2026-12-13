import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryPrimePowerNearby

/-! Turn the nearby prime-power ratio `(H/(H+1) < x/y < (H+1)/H)` and bounds `x, y ≤ U`
into cleared lower and upper bounds `1/U ≤ Δ ≤ 1/H` for rational approximations `A/B`
of the log-gap `Δ = |log x - log y|` trapped between `(y - x)/y` and `(y - x)/x`. -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryPrimeBands

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)}

def periodCount (q H : PTm n) := H*q
def periodBound (q H : PTm n) := pw q (periodCount q H)

theorem power_le_bound (p q H : PTm n)
    (hp : Γ ⊢[PRAAx] Primes.prime p) (hq : Γ ⊢[PRAAx] Primes.prime q)
    (h : Γ ⊢[PRAAx] lt p q) (hh : Γ ⊢[PRAAx] le one H) :
    let x := pw p (firstPower p q H)
    let y := pw q (secondPower p q H)
    let U := periodBound q H
    Γ ⊢[PRAAx] le one x ⋏ le x U ⋏ le one y ⋏ le y U := by
  intro x y U
  have p1 := le_trans Common.one_le_two hp.andE₁
  have q1 := le_trans Common.one_le_two hq.andE₁
  have nb := nearby p q H hp hq h hh
  exact .andI (pw_one_le p1 _)
    (.andI (le_trans (pw_le_pw _ (le_of_lt h)) (pw_le_pw_exp q1 nb.andE₂.andE₁))
      (.andI (pw_one_le q1 _) (pw_le_pw_exp q1 nb.andE₂.andE₂.andE₁)))

theorem delta_bounds_ordered (H u v U A B : PTm n)
    (_hH : Γ ⊢[PRAAx] le one H) (_hu : Γ ⊢[PRAAx] le one u)
    (hvU : Γ ⊢[PRAAx] le v U) (huv : Γ ⊢[PRAAx] lt u v)
    (hgap : Γ ⊢[PRAAx] lt (H*v) (succ H*u)) (hB : Γ ⊢[PRAAx] le one B)
    (hlo : Γ ⊢[PRAAx] le (B*monus v u) (A*v))
    (hhi : Γ ⊢[PRAAx] le (A*u) (B*monus v u)) :
    Γ ⊢[PRAAx] le B (A*U) ⋏ lt (H*A) B := by
  let d := monus v u
  have hd1 : Γ ⊢[PRAAx] le one d := Common.one_le_monus_of_lt u v huv
  have veq : Γ ⊢[PRAAx] v ≐ u+d := eq_add_of_le (le_of_lt huv)
  have hgap' : Γ ⊢[PRAAx] lt (H*(u+d)) (succ H*u) :=
    lt_congr (congrMul (.eqRefl _) veq) (.eqRefl _) hgap
  refine .andI (by ipra_le sl hlo + 𝔞 A*sl hvU + 𝔞 B*sl hd1) ?_
  ipra_cases (lt_or_le (H*A) B) as [ok,bad] with [hgap',hhi,hB]
  · exact ok
  refine .botE _ (not_succ_le_self zero _ ?_)
  ipra_le 𝔞 B * sl hgap' + 𝔞 H * sl hhi + 𝔞 u * sl bad + sl hB

theorem delta_bounds_pair (p q H A B : PTm n)
    (hp : Γ ⊢[PRAAx] Primes.prime p) (hq : Γ ⊢[PRAAx] Primes.prime q)
    (h : Γ ⊢[PRAAx] lt p q) (hh : Γ ⊢[PRAAx] le one H) (hB : Γ ⊢[PRAAx] le one B)
    (hlo : let x := pw p (firstPower p q H); let y := pw q (secondPower p q H)
      Γ ⊢[PRAAx] (lt x y ⟶ le (B*monus y x) (A*y)) ⋏ (lt y x ⟶ le (B*monus x y) (A*x)))
    (hhi : let x := pw p (firstPower p q H); let y := pw q (secondPower p q H)
      Γ ⊢[PRAAx] (lt x y ⟶ le (A*x) (B*monus y x)) ⋏ (lt y x ⟶ le (A*y) (B*monus x y))) :
    Γ ⊢[PRAAx] le B (A*periodBound q H) ⋏ lt (H*A) B := by
  let x := pw p (firstPower p q H)
  let y := pw q (secondPower p q H)
  have nb := nearby p q H hp hq h hh
  have bd := power_le_bound p q H hp hq h hh
  ipra_cases (lt_or_le x y) as [hxy,hyx] with [hh,nb,bd,hB,hlo,hhi]
  · exact delta_bounds_ordered H x y (periodBound q H) A B hh bd.andE₁
      bd.andE₂.andE₂.andE₂ Prf.hyp0 nb.andE₂.andE₂.andE₂.andE₂.andE₂ hB
      (hlo.andE₁.impE Prf.hyp0) (hhi.andE₁.impE Prf.hyp0)
  · refine .orE (lt_or_eq_of_le hyx) ?_ (.botE _ (.impE nb.andE₂.andE₂.andE₂.andE₁.wk Prf.hyp0.eqSymm))
    exact delta_bounds_ordered H y x (periodBound q H) A B hh.wk bd.wk.andE₂.andE₂.andE₁
      bd.wk.andE₂.andE₁ Prf.hyp0 nb.wk.andE₂.andE₂.andE₂.andE₂.andE₁ hB.wk
      (hlo.wk.andE₂.impE Prf.hyp0) (hhi.wk.andE₂.impE Prf.hyp0)

#print axioms power_le_bound
#print axioms delta_bounds_ordered
#print axioms delta_bounds_pair

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryPrimeBands
