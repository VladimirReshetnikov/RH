import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryPrimePowerDelta

/-! Cleared-denominator quantitative lower bound `max(|F_{log p}(z)|, |F_{log q}(z)|) ≥ 1/(4nU²)`
from the triangle inequality, the strip exponent ratio `U^{-|σ|} ≥ 1/U`, the one-radian cosine
margin `1 - θ²/2 ≥ 1/2`, and `1/U ≤ Δ` from `OrdinaryPrimePowerDelta`. -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryPrimeBands

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)}

def intervalEtaDen (q H : PTm n) :=
  num 4*periodCount q H*(periodBound q H*periodBound q H)

theorem strip_ratio_of_bounds (U rN rD : PTm n)
    (h1 : Γ ⊢[PRAAx] le rD (U*rN)) (h2 : Γ ⊢[PRAAx] le rN (U*rD)) :
    Γ ⊢[PRAAx] (le rN rD ⋏ le rD (U*rN)) ⋎ (le rD rN ⋏ le rN (U*rD)) := by
  ipra_cases (le_total rN rD) as [hle,hge] with [h1,h2]
  · exact .orI₁ (.andI hle h1)
  · exact .orI₂ (.andI hge h2)

theorem cosine_half_of_radian (a b : PTm n)
    (_hb : Γ ⊢[PRAAx] le one b) (hab : Γ ⊢[PRAAx] le a b) :
    Γ ⊢[PRAAx] le (b*b+a*a) (two*b*b) ⋏ le (b*b) (monus (two*b*b) (a*a)) := by
  have hsq : Γ ⊢[PRAAx] le (a*a) (b*b) := sq_le_sq hab
  have h2sq : Γ ⊢[PRAAx] le (a*a) (two*b*b) := by ipra_le sl hsq + 𝔞 b * 𝔞 b
  refine .andI (by ipra_le sl hsq) ?_
  have heq := eq_add_of_le h2sq
  ipra_le sl hsq with natEq heq

theorem transform_floor (N U A B a b m₀ M₀ d₀ Nd Dd Nf Df : PTm n)
    (_hN : Γ ⊢[PRAAx] le one N) (_hU : Γ ⊢[PRAAx] le one U) (hB : Γ ⊢[PRAAx] le one B)
    (ha : Γ ⊢[PRAAx] le a N) (hb : Γ ⊢[PRAAx] le b N)
    (_hm₀ : Γ ⊢[PRAAx] le one m₀) (hd₀ : Γ ⊢[PRAAx] le one d₀) (_hDd : Γ ⊢[PRAAx] le one Dd)
    (hBU : Γ ⊢[PRAAx] le B (A*U)) (hM₀ : Γ ⊢[PRAAx] le M₀ (U*m₀))
    (hdiv : Γ ⊢[PRAAx] le (A*m₀*Dd) (two*B*d₀*Nd))
    (hDF : Γ ⊢[PRAAx] le (Nd*d₀*Df) ((a+b)*M₀*Dd*Nf)) :
    Γ ⊢[PRAAx] le Df (num 4*N*U*U*Nf) := by
  have hA : Γ ⊢[PRAAx] le one A := by
    ipra_cases (lt_or_le zero A) as [pos,z] with [hB,hBU]
    · exact pos
    · refine .botE _ (not_succ_le_self zero _ ?_)
      ipra_le sl hB + sl hBU + 𝔞 U * sl z
  have hNd : Γ ⊢[PRAAx] le one Nd := by
    ipra_cases (lt_or_le zero Nd) as [pos,z] with [hA,_hm₀,_hDd,hdiv]
    · exact pos
    · refine .botE _ (not_succ_le_self zero _ ?_)
      ipra_le sl hdiv + 𝔞 A * 𝔞 m₀ * sl _hDd + 𝔞 A * sl _hm₀ + sl hA + 2 * 𝔞 B * 𝔞 d₀ * sl z
  have h1 : Γ ⊢[PRAAx] le (Nd*d₀*Df) (two*N*U*m₀*Dd*Nf) := by
    ipra_le sl hDF + (sl ha + sl hb) * 𝔞 M₀ * 𝔞 Dd * 𝔞 Nf +
      2 * 𝔞 N * 𝔞 Dd * 𝔞 Nf * sl hM₀
  apply Common.mul_cancel_le (Common.one_le_mul _ _ hA (Common.one_le_mul _ _ hNd hd₀))
  ipra_le 𝔞 A * sl h1 + 2 * 𝔞 N * 𝔞 U * 𝔞 Nf * sl hdiv +
    4 * 𝔞 N * 𝔞 U * 𝔞 Nf * 𝔞 Nd * 𝔞 d₀ * sl hBU

theorem transform_floor_of_primes (p q H A B a b m₀ M₀ d₀ Nd Dd Nf Df : PTm n)
    (hp : Γ ⊢[PRAAx] Primes.prime p) (hq : Γ ⊢[PRAAx] Primes.prime q)
    (h : Γ ⊢[PRAAx] lt p q) (hh : Γ ⊢[PRAAx] le one H) (hB : Γ ⊢[PRAAx] le one B)
    (hlo : let x := pw p (firstPower p q H); let y := pw q (secondPower p q H)
      Γ ⊢[PRAAx] (lt x y ⟶ le (B*monus y x) (A*y)) ⋏ (lt y x ⟶ le (B*monus x y) (A*x)))
    (hhi : let x := pw p (firstPower p q H); let y := pw q (secondPower p q H)
      Γ ⊢[PRAAx] (lt x y ⟶ le (A*x) (B*monus y x)) ⋏ (lt y x ⟶ le (A*y) (B*monus x y)))
    (ha : Γ ⊢[PRAAx] le a (periodCount q H)) (hb : Γ ⊢[PRAAx] le b (periodCount q H))
    (hm₀ : Γ ⊢[PRAAx] le one m₀) (hd₀ : Γ ⊢[PRAAx] le one d₀) (hDd : Γ ⊢[PRAAx] le one Dd)
    (hM₀ : Γ ⊢[PRAAx] le M₀ (periodBound q H*m₀))
    (hdiv : Γ ⊢[PRAAx] le (A*m₀*Dd) (two*B*d₀*Nd))
    (hDF : Γ ⊢[PRAAx] le (Nd*d₀*Df) ((a+b)*M₀*Dd*Nf)) :
    Γ ⊢[PRAAx] le Df (intervalEtaDen q H*Nf) := by
  have hq1 := le_trans Common.one_le_two hq.andE₁
  have hN : Γ ⊢[PRAAx] le one (periodCount q H) := Common.one_le_mul _ _ hh hq1
  have hU : Γ ⊢[PRAAx] le one (periodBound q H) := pw_one_le hq1 _
  have dlt := (delta_bounds_pair p q H A B hp hq h hh hB hlo hhi).andE₁
  have done := transform_floor (periodCount q H) (periodBound q H) A B a b m₀ M₀ d₀ Nd Dd Nf Df
    hN hU hB ha hb hm₀ hd₀ hDd dlt hM₀ hdiv hDF
  unfold intervalEtaDen
  ipra_le sl done

#print axioms strip_ratio_of_bounds
#print axioms cosine_half_of_radian
#print axioms transform_floor
#print axioms transform_floor_of_primes

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryPrimeBands
