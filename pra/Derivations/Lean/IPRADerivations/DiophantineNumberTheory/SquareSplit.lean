import IPRADerivations.DiophantineNumberTheory.Coprime

/-!
# Coprime cancellation and square splitting

Packet: `mordell_weil_ipra`, `paper/01_foundations.tex`, Lemma `lem:squares`:

1. `gcd(a, b) = 1` and `a ∣ bc` give `a ∣ c` (`Coprime.gauss`);
2. `d² ∣ c²` gives `d ∣ c` (`Coprime.dvd_of_sq_dvd_sq_all`);
3. `a, b, c > 0`, `gcd(a, b) = 1` and `ab = c²` give `a = r²`, `b = s²` and `c = rs` with the explicit
   witnesses `r = gcd(a, c)`, `s = gcd(b, c)` (`square_split`).

Without coprimality, `square_pair_factors` computes a common scale and two
square factors. The scale is exactly `gcd(a,b)` by `square_pair_scale`.
-/

namespace LeanProofs.IPRA.DiophantineNumberTheory.SquareSplit

open LeanProofs.ConciseIPRA LeanProofs.IPRA
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime
open LeanProofs.IPRA.Foundations.ChineseRemainder (gcd_pos)
open scoped Fm
open ConciseIPRA.PTm (succ)
open LeanProofs.IPRA.PTm (pred)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- `lem:squares` (3): `a = r²`, `b = s²`, `c = r s` for `r = gcd(a, c)`, `s = gcd(b, c)`. -/
theorem square_split {a b c : PTm n} (_ha : Γ ⊢[PRAAx] a ≐ succ (pred a)) (_hb : Γ ⊢[PRAAx] b ≐ succ (pred b))
    (hg : Γ ⊢[PRAAx] gcd a b ≐ one) (h : Γ ⊢[PRAAx] a * b ≐ c * c) :
    Γ ⊢[PRAAx] (a ≐ gcd a c * gcd a c) ⋏ ((b ≐ gcd b c * gcd b c) ⋏ (c ≐ gcd a c * gcd b c)) := by
  have ra := square_of_coprime_all hg h
  have sb := square_of_coprime_all (Gcd.coprime_symm hg) ((mul_comm _ _).eqTrans h)
  exact .andI ra (.andI sb (sq_inj ((h.eqSymm.eqTrans (congrMul ra sb)).eqTrans (by ipra_ring))))

/-- Write `d = gcd(a,t)`, `u = a/d`. From `d² = a gcd(a,b)` we obtain
`d = u gcd(a,b)`, so dividing `d` by `u` computes the common scale. -/
theorem square_pair_scale {a b t : PTm n} (ha : Γ ⊢[PRAAx] le one a)
    (h : Γ ⊢[PRAAx] a*b ≐ t*t) :
    let d := gcd a t
    let u := quo a d
    let g := quo d u
    Γ ⊢[PRAAx] (d ≐ u*g) ⋏ (g ≐ gcd a b) := by
  intro d u g
  have pa := Common.pos_of_one_le ha
  have ea := factor_of_dvd (Gcd.gcd_dvd_all (Γ := Γ) a t).andE₁
  have ed : Γ ⊢[PRAAx] d ≐ u * gcd a b :=
    mul_eq_cancel_at (gcd_pos (B := t) pa)
      ((square_gcd h).eqTrans ((congrMul ea (.eqRefl _)).eqTrans (mul_assoc _ _ _)))
  exact .andI (factor_of_dvd (dvd_of_multiple ed)) (Division.quo_eq_mul (pos_of_eq_mul pa ea) ed)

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
  have pa := Common.pos_of_one_le ha
  have hd := gcd_pos (B := t) pa
  have parts := Gcd.gcd_dvd_all (Γ := Γ) a t
  have ea : Γ ⊢[PRAAx] a ≐ d*u := factor_of_dvd parts.andE₁
  have et : Γ ⊢[PRAAx] t ≐ d*v := factor_of_dvd parts.andE₂
  have hu := pos_of_eq_mul pa ea
  have hv := pos_of_eq_mul (pos_of_eq_mul (Common.pos_mul pa (Common.pos_of_one_le hb)) h) et
  have ed : Γ ⊢[PRAAx] d ≐ u*g := (square_pair_scale ha h).andE₁
  have ea' : Γ ⊢[PRAAx] a ≐ g*(u*u) :=
    ea.eqTrans ((congrMul ed (.eqRefl _)).eqTrans (by ipra_ring))
  have eb' : Γ ⊢[PRAAx] b ≐ g*(v*v) :=
    mul_eq_cancel_at hu ((mul_eq_cancel_at hd (square_alg₂ h ea et)).eqTrans
      ((congrMul ed (.eqRefl _)).eqTrans (by ipra_ring)))
  exact .andI ea' (.andI eb' (.andI (Common.one_le_of_pos (pos_of_eq_mul hd ed))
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
  have facts := square_pair_factors a b t ha hb h
  have bound {x w : PTm n} (hx : Γ ⊢[PRAAx] le one x) (e : Γ ⊢[PRAAx] x ≐ g*(w*w)) :
      Γ ⊢[PRAAx] le w x :=
    dvd_le_of_pos (dvd_of_multiple (k := g*w) (e.eqTrans (by ipra_ring))) (Common.pos_of_one_le hx)
  exact .andI (le_trans (dvd_le_of_pos (dvd_of_multiple facts.andE₁) (Common.pos_of_one_le ha)) haX)
    (.andI (le_trans (bound ha facts.andE₁) haX) (le_trans (bound hb facts.andE₂.andE₁) hbX))

#print axioms square_pair_scale
#print axioms square_pair_factors
#print axioms square_pair_factor_bounds

end LeanProofs.IPRA.DiophantineNumberTheory.SquareSplit

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistSquarePairFactors

export LeanProofs.IPRA.DiophantineNumberTheory.SquareSplit (square_pair_factors square_pair_factor_bounds)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistSquarePairFactors
