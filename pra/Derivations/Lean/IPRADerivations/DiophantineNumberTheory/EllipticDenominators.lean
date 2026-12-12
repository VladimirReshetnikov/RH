import IPRADerivations.DiophantineNumberTheory.SignedLine

/-!
# Square and cube denominators on an elliptic curve

Packet: `diophantine-number-theory/diophantine_geometry_ipra`, Theorem `thm:denominators` ("Square and cube
denominators"): "Every rational affine point on `E_{A,B}` has a unique expression `x = a/d²`, `y = b/d³`, `d > 0`,
`gcd(a, d) = gcd(b, d) = 1` ... Write `x = a/q` and `y = c/e` in reduced form ... `T = a³ + A a q² + B q³`. Then
`y² = T/q³`. Since `T ≡ a³ (mod q)` and `gcd(a, q) = 1`, we have `gcd(T, q) = 1`, hence `gcd(T, q³) = 1` ...
Uniqueness of reduced fractions therefore gives `e² = q³`, `c² = T` ... constructs `d > 0` with `q = d²`, `e = d³`."

The arithmetic core, with `a`, `c` the absolute values of the numerators and the congruence `T ≡ a³ (mod q)`
given as `T + u q = a³ + w q`:

* `gcd_zero_right`, `coprime_symm`: `gcd(a, 0) = a`, and coprimality is symmetric;
* `coprime_T`: `T ≡ a³ (mod q)` and `gcd(a, q) = 1` give `gcd(q, T) = 1`;
* `coprime_pow`: `gcd(q, T) = 1` gives `gcd(q³, T) = 1`, and `gcd(c, e) = 1` gives `gcd(e², c²) = 1`;
* `sq_cube`: `e² = q³` with `q ≥ 1` gives `q = d²`, `e = d³` for `d = ⌊e/q⌋`;
* `denominators`: `c² q³ = T e²` (i.e. `y² = T/q³`) gives `c² = T`, `q = d²`, `e = d³`.
-/

namespace LeanProofs.IPRA.DiophantineNumberTheory.EllipticDenominators

open_ipra exports
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (eq_of_dvd' dvd_of_eq' dvd_sub' dvd_add' dvd_mul'
  gcd_dvd' gcd_greatest' eq_one_of_dvd_one gcd_comm_one coprime_mul dvd_of_sq_dvd_sq)
open LeanProofs.IPRA.DiophantineNumberTheory.ProjectiveNormalize (norm_unique)
open LeanProofs.IPRA.DiophantineNumberTheory.SignedLine (one_of_gcd_zero)
open LeanProofs.IPRA.DiophantineNumberTheory.GcdNormalize (congrGcd)
open LeanProofs.IPRA.Combinatorics.BinomialIdentities (mul_cancel)
open LeanProofs.IPRA.Combinatorics.Binomial (pos_mul)

variable {k : ℕ} {Γ : List (Fm PTm k)}

theorem gcd_zero_right (a : PTm k) : Γ ⊢[PRAAx] gcd a zero ≐ a :=
  (Prf.andE₁ (e_step_zero (ey_zero (Γ := Γ) a (zero : PTm k)))).eqTrans (ex_zero a zero)

theorem one_pos : Γ ⊢[PRAAx] (one : PTm k) ≐ succ (pred one) := Common.succ_pos _

/-- Coprimality is symmetric (for a positive first argument). -/
theorem coprime_symm {a b : PTm k} (ha : Γ ⊢[PRAAx] a ≐ succ (pred a)) (h : Γ ⊢[PRAAx] gcd a b ≐ one) :
    Γ ⊢[PRAAx] gcd b a ≐ one :=
  .orE (zero_or_succ b)
    (let hb : ((b ≐ zero) :: Γ) ⊢[PRAAx] b ≐ zero := Prf.hyp0
    let gp := LeanProofs.IPRA.AnalyticNumberTheory.Order.gcd_pos_right (Γ := (b ≐ zero) :: Γ) (a := zero)
      (one_pos (Γ := (b ≐ zero) :: Γ))
    (congrGcd hb ((gcd_zero_right a).eqSymm.eqTrans ((congrGcd (.eqRefl _) hb.eqSymm).eqTrans h.wk))).eqTrans
      (eq_one_of_dvd_one gp (gcd_dvd_at gp).andE₂))
    (gcd_comm_one Prf.hyp0 h.wk)

/-- `T ≡ a³ (mod q)` and `gcd(a, q) = 1` give `gcd(q, T) = 1`. -/
theorem coprime_T {a q T u w : PTm k} (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (haq : Γ ⊢[PRAAx] gcd a q ≐ one)
    (hT : Γ ⊢[PRAAx] T + u * q ≐ a * a * a + w * q) : Γ ⊢[PRAAx] gcd q T ≐ one :=
  let hqa := gcd_comm_one hq haq
  let hg := gcd_pos (B := T) hq
  let gd := gcd_dvd' (b := T) hq
  eq_one_of_dvd_one hg (dvd_congr (coprime_mul hq (coprime_mul hq hqa hqa) hqa)
    (gcd_greatest' hg gd.andE₁ (dvd_sub' hg
      (dvd_congr hT (dvd_add' hg gd.andE₂ (dvd_congr (mul_comm _ _) (dvd_mul' hg u gd.andE₁))))
      (dvd_congr (mul_comm _ _) (dvd_mul' hg w gd.andE₁)))))

/-- `gcd(q, T) = 1` gives `gcd(q³, T) = 1`. -/
theorem coprime_cube {q T : PTm k} (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (h : Γ ⊢[PRAAx] gcd q T ≐ one) :
    Γ ⊢[PRAAx] gcd (q * q * q) T ≐ one :=
  .orE (zero_or_succ T)
    (let hT : ((T ≐ zero) :: Γ) ⊢[PRAAx] T ≐ zero := Prf.hyp0
    (congrGcd (show ((T ≐ zero) :: Γ) ⊢[PRAAx] q * q * q ≐ one by
      ipra_lc (𝔞 q * 𝔞 q + 𝔞 q + 1) *
        natEq ((gcd_zero_right q).eqSymm.eqTrans ((congrGcd (.eqRefl _) hT.eqSymm).eqTrans h.wk))) hT).eqTrans
      (gcd_zero_right one))
    (let hT : ((T ≐ succ (pred T)) :: Γ) ⊢[PRAAx] T ≐ succ (pred T) := Prf.hyp0
    let tq := gcd_comm_one hT h.wk
    gcd_comm_one (pos_mul (pos_mul hq.wk hq.wk) hq.wk) (coprime_mul hT (coprime_mul hT tq tq) tq))

/-- `gcd(c, e) = 1` gives `gcd(e², c²) = 1`. -/
theorem coprime_sq {c e : PTm k} (he : Γ ⊢[PRAAx] e ≐ succ (pred e)) (h : Γ ⊢[PRAAx] gcd c e ≐ one) :
    Γ ⊢[PRAAx] gcd (e * e) (c * c) ≐ one :=
  let ec := gcd_comm_one he h
  .orE (zero_or_succ c)
    (let hc : ((c ≐ zero) :: Γ) ⊢[PRAAx] c ≐ zero := Prf.hyp0
    (congrGcd
      (show ((c ≐ zero) :: Γ) ⊢[PRAAx] e * e ≐ one by
        ipra_lc (𝔞 e + 1) * natEq (one_of_gcd_zero ((congrGcd hc.eqSymm (.eqRefl _)).eqTrans h.wk)))
      (show ((c ≐ zero) :: Γ) ⊢[PRAAx] c * c ≐ zero by ipra_lc 𝔞 c * natEq hc)).eqTrans (gcd_zero_right one))
    (let hc : ((c ≐ succ (pred c)) :: Γ) ⊢[PRAAx] c ≐ succ (pred c) := Prf.hyp0
    let hcc := pos_mul hc hc
    let c1 := gcd_comm_one hcc (coprime_mul (he.wk : ((c ≐ succ (pred c)) :: Γ) ⊢[PRAAx] _) ec.wk ec.wk)
    gcd_comm_one (pos_mul he.wk he.wk) (coprime_mul hcc c1 c1))

/-- `e² = q³` with `q ≥ 1` gives `q = d²` and `e = d³` for `d = ⌊e/q⌋`. -/
theorem sq_cube {q e : PTm k} (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (h : Γ ⊢[PRAAx] e * e ≐ q * q * q) :
    Γ ⊢[PRAAx] (q ≐ quo e q * quo e q) ⋏ (e ≐ quo e q * quo e q * quo e q) := by
  have hqq := pos_mul hq hq
  have he : Γ ⊢[PRAAx] e ≐ succ (pred e) :=
    .orE (zero_or_succ e)
      (succ_ne_zero' _ ((pos_mul hqq hq).wk.eqSymm.eqTrans (show ((e ≐ zero) :: Γ) ⊢[PRAAx] q * q * q ≐ zero by
        ipra_lc -natEq (h.wk : ((e ≐ zero) :: Γ) ⊢[PRAAx] _) +
          𝔞 e * natEq (Prf.hyp0 : ((e ≐ zero) :: Γ) ⊢[PRAAx] e ≐ zero))))
      Prf.hyp0
  have x := natEq (eq_of_dvd' hq (dvd_of_sq_dvd_sq hq he (dvd_of_eq' hqq (w := q) h)))
  have dd : Γ ⊢[PRAAx] quo e q * quo e q ≐ q :=
    mul_cancel hqq (by ipra_lc natEq h - (𝔞 e + 𝔞 q * 𝔞 (quo e q)) * x)
  exact .andI dd.eqSymm (by ipra_lc x - 𝔞 (quo e q) * natEq dd)

/-- `thm:denominators`, the arithmetic core: `y² = T/q³` in lowest terms (`c² q³ = T e²`, `gcd(c, e) = 1`),
with `T ≡ a³ (mod q)` and `gcd(a, q) = 1`, gives `c² = T`, `q = d²`, `e = d³` for `d = ⌊e/q⌋`. -/
theorem denominators {a q T u w c e : PTm k} (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (he : Γ ⊢[PRAAx] e ≐ succ (pred e))
    (haq : Γ ⊢[PRAAx] gcd a q ≐ one) (hT : Γ ⊢[PRAAx] T + u * q ≐ a * a * a + w * q)
    (hce : Γ ⊢[PRAAx] gcd c e ≐ one) (hy : Γ ⊢[PRAAx] c * c * (q * q * q) ≐ T * (e * e)) :
    Γ ⊢[PRAAx] (c * c ≐ T) ⋏ ((q ≐ quo e q * quo e q) ⋏ (e ≐ quo e q * quo e q * quo e q)) :=
  let u1 := norm_unique (pos_mul he he) (pos_mul (pos_mul hq hq) hq) (coprime_sq he hce)
    (coprime_cube hq (coprime_T hq haq hT)) (by ipra_lc -natEq hy)
  .andI u1.andE₂ (sq_cube hq u1.andE₁)

end LeanProofs.IPRA.DiophantineNumberTheory.EllipticDenominators
