import IPRADerivations.DiophantineNumberTheory.Coprime
import IPRADerivations.Core.LogicTactics

/-! A deterministic factorization for the square branch of the quadratic
twist second moment. It uses one gcd and three quotients. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistSquarePairFactors

open_ipra exports
open LeanProofs.IPRA.Combinatorics.Binomial (pos_mul)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime
  (gcd_dvd' eq_of_dvd' coprime_quotients pos_of_eq_mul square_alg₂ coprime_mul dvd_of_eq' gauss dvd_le')

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- For a supplied square root `t` of `a*b`, the three literal quotient
programs return the common scale and the two square factors. -/
theorem square_pair_factors (a b t : PTm n)
    (ha : Γ ⊢[PRAAx] le one a) (hb : Γ ⊢[PRAAx] le one b)
    (h : Γ ⊢[PRAAx] a*b ≐ t*t) :
    let d := gcd a t
    let u := quo a d
    let v := quo t d
    let g := quo d u
    Γ ⊢[PRAAx] (a ≐ g*(u*u)) ⋏ (b ≐ g*(v*v)) ⋏
      le one g ⋏ le one u ⋏ le one v := by
  intro d u v g
  have ha' := Common.pos_of_one_le ha
  have hd := gcd_pos (B := t) ha'
  have hDvd := gcd_dvd' (b := t) ha'
  have ea : Γ ⊢[PRAAx] a ≐ d*u := eq_of_dvd' hd hDvd.andE₁
  have et : Γ ⊢[PRAAx] t ≐ d*v := eq_of_dvd' hd hDvd.andE₂
  have hu := pos_of_eq_mul ha' ea
  have ht := pos_of_eq_mul (pos_mul ha' (Common.pos_of_one_le hb)) h
  have hv := pos_of_eq_mul ht et
  have cop := coprime_quotients (c := t) ha'
  have eb₀ := Common.mul_cancel_eq hd (square_alg₂ h ea et)
  have ed : Γ ⊢[PRAAx] d ≐ u*g := eq_of_dvd' hu <|
    gauss hu (coprime_mul hu cop cop) (dvd_of_eq' hu ((mul_comm (v*v) d).eqTrans eb₀.eqSymm))
  have hg := pos_of_eq_mul hd ed
  have ea' : Γ ⊢[PRAAx] a ≐ g*(u*u) :=
    ea.eqTrans ((congrMul ed (.eqRefl _)).eqTrans (by ipra_ring))
  have eb' : Γ ⊢[PRAAx] b ≐ g*(v*v) :=
    Common.mul_cancel_eq hu (eb₀.eqTrans ((congrMul ed (.eqRefl _)).eqTrans (by ipra_ring)))
  exact .andI ea' (.andI eb' (.andI (Common.one_le_of_pos hg)
    (.andI (Common.one_le_of_pos hu) (Common.one_le_of_pos hv))))

/-- The three factors fit the original finite pair cutoff. -/
theorem square_pair_factor_bounds (a b t X : PTm n)
    (ha : Γ ⊢[PRAAx] le one a) (hb : Γ ⊢[PRAAx] le one b)
    (h : Γ ⊢[PRAAx] a*b ≐ t*t)
    (haX : Γ ⊢[PRAAx] le a X) (hbX : Γ ⊢[PRAAx] le b X) :
    let d := gcd a t
    let u := quo a d
    let v := quo t d
    let g := quo d u
    Γ ⊢[PRAAx] le g X ⋏ le u X ⋏ le v X := by
  intro d u v g
  ipra_rcases square_pair_factors a b t ha hb h as ⟨ea, eb, hg, hu, hv⟩
  have pg := Common.pos_of_one_le hg
  have pu := Common.pos_of_one_le hu
  have pv := Common.pos_of_one_le hv
  have pa := Common.pos_of_one_le ha
  dsimp only [g, u, v, d]
  exact .andI (le_trans (dvd_le' pg (dvd_of_eq' pg ea) pa) haX)
    (.andI (le_trans (dvd_le' pu (dvd_of_eq' pu (w := g*u) (ea.eqTrans (by ipra_ring))) pa) haX)
      (le_trans (dvd_le' pv (dvd_of_eq' pv (w := g*v) (eb.eqTrans (by ipra_ring))) (Common.pos_of_one_le hb)) hbX))

#print axioms square_pair_factors
#print axioms square_pair_factor_bounds

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistSquarePairFactors
