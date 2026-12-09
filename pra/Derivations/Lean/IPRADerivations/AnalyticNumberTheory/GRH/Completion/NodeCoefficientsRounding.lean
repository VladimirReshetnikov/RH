import IPRADerivations.AnalyticNumberTheory.PrimeNumberTheorem.Moduli.HarmonicChebyshev
import IPRADerivations.AnalyticNumberTheory.PrimeNumberTheorem.Moduli.LogRefinement
import IPRADerivations.DiophantineNumberTheory.Coprime
import IPRADerivations.Analysis.Gamma.EulerProducts.GammaEulerMesh

/-!
# Rounding of the harmonic weights to a finer factorial denominator

Notation of `Harmonic`, `HarmonicChebyshev`: `S(m, F) = Σ_{i<m} ⌊F/(i+1)⌋` and the prime weight of a
smoothing source with mesh `M` and denominator `F` is `w(p; M, F) = S(Mp, F) ∸ S(M, F)`; when
`F = L!` with `L ≥ Mp` it is exactly `F·(H_{Mp} − H_M)`, the rational logarithm `λ_M(p)` of the
prime `p` at mesh `1/M`. A smoothing source stores `F = H!` for its horizon `H`, which need not be
`≥ Mp`: the weight is then rounded. To compare two sources (two meshes, two horizons) the weights are
moved to one common factorial `G = L!`, `L ≥ H`, where the rounding is controlled exactly.

## Results (arbitrary terms, arbitrary context)

* `fact_dvd_fact`: `H ≤ L → L! = H! · ⌊L!/H!⌋`;
* `quo_scale_bounds`: `c⌊F/d⌋ ≤ ⌊cF/d⌋ ≤ c⌊F/d⌋ + c` for `d ≥ 1`;
* `round_bounds`, `round_bounds_at`: `c·S(m, F) ≤ S(m, G) ≤ c·S(m, F) + m·c` for `G = cF`;
* `weight_rounding`: for `1 ≤ p` and `G = cF`,

      c·w(p; M, F) ≤ w(p; M, G) + c·M,      w(p; M, G) ≤ c·w(p; M, F) + c·M·p,

  i.e. `|w(p; M, F)/F − w(p; M, G)/G| ≤ Mp/F`.

Not proved here: nothing beyond the displayed hypotheses.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.NodeCoefficientsRounding

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.Harmonic (S hB)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_mul' dvd_self' eq_of_dvd')

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)

/-! ### Factorial divisibility -/

/-- Variables `0 = d`, `1 = H`. -/
private abbrev factDvdF : Fm PTm 2 := dvd (fact (var 1)) (fact (var 1 + var 0))

private theorem fact_dvd₀ : ([] : List (Fm PTm 2)) ⊢[PRAAx] factDvdF := by
  ipra_ind (trivial) [factDvdF, subst_ap2]
  · exact dvd_congr (congrAp2 factF (add_zero _).eqSymm (.eqRefl _))
      (dvd_self' (Common.pos_of_one_le (GammaEulerMesh.factorial_positive _)))
  · have e : [factDvdF] ⊢[PRAAx] fact (var 1 + succ (var 0)) ≐ fact (var 1 + var 0) * succ (var 1 + var 0) :=
      (congrAp2 factF (add_succ _ _) (.eqRefl _)).eqTrans (fact_succ _ _)
    exact dvd_congr e.eqSymm
      (dvd_mul' (Common.pos_of_one_le (GammaEulerMesh.factorial_positive _)) _ Prf.hyp0)

/-- **`H! ∣ L!` for `H ≤ L`**, as the equation `L! = H! · ⌊L!/H!⌋`. -/
theorem fact_dvd_fact {H L : PTm n} (h : Γ ⊢[PRAAx] le H L) :
    Γ ⊢[PRAAx] fact L ≐ fact H * quo (fact L) (fact H) := by
  have i := inst (Γ := Γ) fact_dvd₀ (![monus L H, H] : Fin 2 → PTm n)
  simp [factDvdF] at i
  have hL : Γ ⊢[PRAAx] H + monus L H ≐ L := (eq_add_of_le h).eqSymm
  exact eq_of_dvd' (Common.pos_of_one_le (GammaEulerMesh.factorial_positive _))
    (dvd_congr (congrAp2 factF hL (.eqRefl _)) i)

/-! ### Rounding of one quotient and of the harmonic sum -/

/-- **One rounded quotient at a multiple of the dividend**: `c⌊F/d⌋ ≤ ⌊cF/d⌋ ≤ c⌊F/d⌋ + c`. -/
theorem quo_scale_bounds (c F d : PTm n) :
    Γ ⊢[PRAAx] le (c * quo F (succ d)) (quo (c * F) (succ d)) ⋏
      le (quo (c * F) (succ d)) (c * quo F (succ d) + c) := by
  have hD : Γ ⊢[PRAAx] succ d ≐ succ d := .eqRefl _
  refine .andI (Division.le_quo_of_mul_le hD ?_) ?_
  · exact le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_left c (Division.mul_quo_le (x := F) hD))
  · have top : Γ ⊢[PRAAx] le (c * F) (succ d * (c * quo F (succ d) + c)) :=
      le_congr (.eqRefl _) (by ipra_ring)
        (mul_le_mul_left c (le_of_lt (Division.lt_mul_succ_quo (x := F) hD)))
    exact le_trans (Division.quo_mono hD top) (le_congr (.eqRefl _) (Division.quo_eq_mul hD (.eqRefl _)) (le_refl _))

theorem round_zero (c F : PTm n) :
    Γ ⊢[PRAAx] le (c * S zero F) (S zero (c * F)) ⋏ le (S zero (c * F)) (c * S zero F + zero * c) := by
  have e1 := sum_zero (Γ := Γ) hB F
  have e2 := sum_zero (Γ := Γ) hB (c * F)
  exact .andI (by ipra_le 0 with natEq e2 - 𝔞 c * natEq e1) (by ipra_le 0 with 𝔞 c * natEq e1 - natEq e2)

theorem round_step {m c F : PTm n}
    (ih : Γ ⊢[PRAAx] le (c * S m F) (S m (c * F)) ⋏ le (S m (c * F)) (c * S m F + m * c)) :
    Γ ⊢[PRAAx] le (c * S (succ m) F) (S (succ m) (c * F)) ⋏
      le (S (succ m) (c * F)) (c * S (succ m) F + succ m * c) := by
  have t := quo_scale_bounds (Γ := Γ) c F m
  have e1 := Harmonic.S_at_succ (Γ := Γ) m F
  have e2 := Harmonic.S_at_succ (Γ := Γ) m (c * F)
  exact .andI (by ipra_le sl ih.andE₁ + sl t.andE₁ with natEq e2 - 𝔞 c * natEq e1)
    (by ipra_le sl ih.andE₂ + sl t.andE₂ with 𝔞 c * natEq e1 - natEq e2)

/-- Variables `0 = m`, `1 = c`, `2 = F`. -/
private abbrev roundF : Fm PTm 3 :=
  le (var 1 * S (var 0) (var 2)) (S (var 0) (var 1 * var 2)) ⋏
    le (S (var 0) (var 1 * var 2)) (var 1 * S (var 0) (var 2) + var 0 * var 1)

private theorem round₀ : ([] : List (Fm PTm 3)) ⊢[PRAAx] roundF := by
  ipra_ind (⟨le_QF _ _, le_QF _ _⟩) [roundF, subst_le, subst_ap2]
  · exact round_zero _ _
  · exact round_step (m := var 0) Prf.hyp0

/-- **The harmonic sum at a multiple of the denominator**: `c S(m, F) ≤ S(m, cF) ≤ c S(m, F) + m c`. -/
theorem round_bounds (m c F : PTm n) :
    Γ ⊢[PRAAx] le (c * S m F) (S m (c * F)) ⋏ le (S m (c * F)) (c * S m F + m * c) := by
  have i := inst (Γ := Γ) round₀ (![m, c, F] : Fin 3 → PTm n)
  simpa [roundF] using i

/-- `round_bounds` for a denominator `G` provably equal to `cF`. -/
theorem round_bounds_at (m c F G : PTm n) (hG : Γ ⊢[PRAAx] G ≐ c * F) :
    Γ ⊢[PRAAx] le (c * S m F) (S m G) ⋏ le (S m G) (c * S m F + m * c) := by
  have r := round_bounds (Γ := Γ) m c F
  have e : Γ ⊢[PRAAx] S m (c * F) ≐ S m G := congrAp2 (sumF hB) (.eqRefl m) hG.eqSymm
  exact .andI (le_congr (.eqRefl _) e r.andE₁) (le_congr e (.eqRefl _) r.andE₂)

/-! ### The prime weight at a finer denominator -/

/-- The prime weight `w(p; M, F) = S(Mp, F) ∸ S(M, F)` (`HarmonicChebyshev.wt` at `(M, F)`). -/
def weight (M F p : PTm n) : PTm n := monus (S (M * p) F) (S M F)

/-- The weight is the exact difference of the two harmonic sums. -/
theorem weight_split (M F p : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] S (M * p) F ≐ S M F + weight M F p :=
  eq_add_of_le (HarmonicChebyshev.S_mono F
    (le_congr (Common.mul_one_right M) (.eqRefl _) (mul_le_mul_left M hp)))

/-- **Rounding of the prime weight**: for `G = cF` and `1 ≤ p`,
`c·w(p; M, F) ≤ w(p; M, G) + c·M` and `w(p; M, G) ≤ c·w(p; M, F) + c·M·p`. -/
theorem weight_rounding (M p c F G : PTm n) (hp : Γ ⊢[PRAAx] le one p) (hG : Γ ⊢[PRAAx] G ≐ c * F) :
    Γ ⊢[PRAAx] le (c * weight M F p) (weight M G p + c * M) ⋏
      le (weight M G p) (c * weight M F p + c * (M * p)) := by
  have eF := weight_split M F p hp
  have eG := weight_split M G p hp
  have R1 := round_bounds_at (Γ := Γ) (M * p) c F G hG
  have R2 := round_bounds_at (Γ := Γ) M c F G hG
  exact .andI (by ipra_le sl R1.andE₁ + sl R2.andE₂ with natEq eG - 𝔞 c * natEq eF)
    (by ipra_le sl R1.andE₂ + sl R2.andE₁ with 𝔞 c * natEq eF - natEq eG)

#print axioms fact_dvd_fact
#print axioms round_bounds
#print axioms weight_rounding

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.NodeCoefficientsRounding
