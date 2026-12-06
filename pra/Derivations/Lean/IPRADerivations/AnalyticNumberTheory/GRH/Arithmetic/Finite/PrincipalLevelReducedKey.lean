import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.PrincipalLevelReductionStep

/-! A bounded natural key for the reduced forms used in the
principal-prime pigeonhole argument. -/

set_option autoImplicit false
set_option maxHeartbeats 950000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalLevelReducedKey

open_ipra
open PrincipalLevelQuadraticForm (Form discriminant middle)
open PrincipalLevelPositiveForm (positive_trailing trailingNat)
open PrincipalLevelReductionStep (State valid reduced)

variable {n : ℕ} {Γ : List (Fm PTm n)}

local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk _ t)

/-- The natural representative of the half-middle coefficient
translated by the positive leading coefficient. -/
def middleOffset (s : State n) : PTm n :=
  monus (s.a+s.form.middleHalf.pos) s.form.middleHalf.neg

/-- Each leading coefficient owns a disjoint interval between
consecutive squares. The middle coefficient selects within it. -/
def key (s : State n) : PTm n := s.a*s.a+middleOffset s

private theorem middle_bounds (s : State n)
    (ha : Γ ⊢[PRAAx] le one s.a) (h : Γ ⊢[PRAAx] reduced s) :
    let m := s.form.middleHalf
    Γ ⊢[PRAAx] le m.neg (s.a+m.pos) ⋏ le m.pos (s.a+m.neg) := by
  intro m
  have low : Γ ⊢[PRAAx] le (two*m.neg) (two*(s.a+m.pos)) := by
    refine le_of_comb (zsl h.andE₁+sl ha) ?_ (by znn)
    simp only [zsl_def,sl_def,m,middle]
    ipra_norm
    simp only [toZ_def]
    ring
  have high : Γ ⊢[PRAAx] le (two*m.pos) (two*(s.a+m.neg)) := by
    refine le_of_comb (zsl h.andE₂.andE₁+𝔞 s.a+1) ?_ (by znn)
    simp only [zsl_def,m,middle]
    ipra_norm
    simp only [toZ_def]
    ring
  exact .andI (Common.mul_cancel_le Common.one_le_two low) (Common.mul_cancel_le Common.one_le_two high)

theorem offset_readback (s : State n)
    (ha : Γ ⊢[PRAAx] le one s.a) (h : Γ ⊢[PRAAx] reduced s) :
    Γ ⊢[PRAAx] s.a+s.form.middleHalf.pos ≐ s.form.middleHalf.neg+middleOffset s :=
  eq_add_of_le (middle_bounds s ha h).andE₁

theorem offset_bound (s : State n)
    (ha : Γ ⊢[PRAAx] le one s.a) (h : Γ ⊢[PRAAx] reduced s) :
    Γ ⊢[PRAAx] le (middleOffset s) (two*s.a) := by
  ipra_le sl (middle_bounds s ha h).andE₂ with natEq (offset_readback s ha h)

/-- The value of four times the field constant read in the
coefficients of the represented form. -/
private theorem discriminant_balance (D p : PTm n) (s : State n)
    (hD : Γ ⊢[PRAAx] le one D) (hs : Γ ⊢[PRAAx] valid D p s) :
    4 * 𝔞 D = 4 * 𝔞 s.a * 𝔞 (trailingNat s.form) - (ZT.toZ Γ (middle s.form))^2 + 1 := by
  have lead := ZT.toZ_eq hs.andE₂.andE₁
  have disc := hs.andE₂.andE₂.andE₁
  have tr := ZT.toZ_eq (positive_trailing D s.a s.form hD hs.andE₂.andE₁ disc).andE₂
  unfold discriminant at disc
  linear_combination (norm := (ipra_norm [middle]; ring))
    4 * ZT.toZ_eq disc + 4 * ZT.toZ Γ s.form.trailing * lead + 4 * 𝔞 s.a * tr

/-- Gauss reduction gives the usual leading-coefficient bound in
terms of the original field discriminant. -/
theorem leading_square_bound (D p : PTm n) (s : State n)
    (hD : Γ ⊢[PRAAx] le one D) (hs : Γ ⊢[PRAAx] valid D p s)
    (h : Γ ⊢[PRAAx] reduced s) :
    Γ ⊢[PRAAx] le (num 3*(s.a*s.a)+one) ((two*two)*D) := by
  have balance := discriminant_balance D p s hD hs
  refine le_of_comb (zsl h.andE₁*zsl h.andE₂.andE₁+4*𝔞 s.a*sl h.andE₂.andE₂) ?_ (by znn)
  simp only [zsl_def,sl_def]
  linear_combination (norm := (ipra_norm; ring)) balance

/-- The actual trailing coefficient is also bounded by the field
discriminant, independent of the represented prime. -/
theorem trailing_bound (D p : PTm n) (s : State n)
    (hD : Γ ⊢[PRAAx] le one D) (hs : Γ ⊢[PRAAx] valid D p s)
    (h : Γ ⊢[PRAAx] reduced s) :
    Γ ⊢[PRAAx] le (trailingNat s.form) ((two*two)*D) := by
  have balance := discriminant_balance D p s hD hs
  refine le_of_comb (zsl h.andE₁*zsl h.andE₂.andE₁+𝔞 s.a*sl h.andE₂.andE₂+
    𝔞 (trailingNat s.form)*(3*sl hs.andE₁+2)+1) ?_ (by znn)
  simp only [zsl_def,sl_def]
  linear_combination (norm := (ipra_norm; ring)) balance

private theorem key_interval (s : State n) (ha : Γ ⊢[PRAAx] le one s.a) (h : Γ ⊢[PRAAx] reduced s) :
    Γ ⊢[PRAAx] le (s.a*s.a) (key s) ⋏ lt (key s) (succ s.a*succ s.a) := by
  refine .andI (le_add_right _ _) ?_
  change Γ ⊢[PRAAx] le (succ (key s)) (succ s.a*succ s.a)
  unfold key
  ipra_le sl (offset_bound s ha h)

/-- There are fewer than (4D) possible keys, the range needed
by the bounded principal-prime pigeonhole program. -/
theorem key_bound (D p : PTm n) (s : State n)
    (hD : Γ ⊢[PRAAx] le one D) (hs : Γ ⊢[PRAAx] valid D p s)
    (h : Γ ⊢[PRAAx] reduced s) :
    Γ ⊢[PRAAx] lt (key s) ((two*two)*D) := by
  have edge : Γ ⊢[PRAAx] le (succ s.a*succ s.a) (num 3*(s.a*s.a)+one) := by
    ipra_le 2*𝔞 s.a*sl hs.andE₁
  exact lt_of_lt_of_le (key_interval s hs.andE₁ h).andE₂
    (le_trans edge (leading_square_bound D p s hD hs h))

private theorem key_leading_eq (s t : State n)
    (hs : Γ ⊢[PRAAx] le one s.a) (rs : Γ ⊢[PRAAx] reduced s)
    (ht : Γ ⊢[PRAAx] le one t.a) (rt : Γ ⊢[PRAAx] reduced t)
    (eq : Γ ⊢[PRAAx] key s ≐ key t) :
    Γ ⊢[PRAAx] s.a ≐ t.a := by
  have is := key_interval s hs rs
  have it := key_interval t ht rt
  have conflict (u v : State n)
      (up : Γ ⊢[PRAAx] lt (key u) (succ u.a*succ u.a))
      (lo : Γ ⊢[PRAAx] le (v.a*v.a) (key v))
      (same : Γ ⊢[PRAAx] key u ≐ key v) :
      Γ ⊢[PRAAx] le v.a u.a := by
    refine .orE (lt_or_le u.a v.a) ?_ Prf.hyp0
    have small := Common.mul_le_mul (Prf.hyp0 (Γ := Γ) (φ := lt u.a v.a)) Prf.hyp0
    exact le_lt_absurd _ (le_congr (.eqRefl _) same.eqSymm.wk (le_trans small lo.wk)) up.wk
  exact le_antisymm (conflict t s it.andE₂ is.andE₁ eq.eqSymm) (conflict s t is.andE₂ it.andE₁ eq)

/-- A key collision gives exact equality of all three signed form
coefficients. Representation coordinates remain free. -/
theorem key_injective (D p q : PTm n) (s t : State n)
    (hD : Γ ⊢[PRAAx] le one D)
    (hs : Γ ⊢[PRAAx] valid D p s) (rs : Γ ⊢[PRAAx] reduced s)
    (ht : Γ ⊢[PRAAx] valid D q t) (rt : Γ ⊢[PRAAx] reduced t)
    (eq : Γ ⊢[PRAAx] key s ≐ key t) :
    Γ ⊢[PRAAx] ZT.eq s.form.leading t.form.leading ⋏
      ZT.eq s.form.middleHalf t.form.middleHalf ⋏ ZT.eq s.form.trailing t.form.trailing := by
  let Cs := trailingNat s.form
  let Ct := trailingNat t.form
  have ae := key_leading_eq s t hs.andE₁ rs ht.andE₁ rt eq
  have off : Γ ⊢[PRAAx] middleOffset s ≐ middleOffset t := by
    have expanded : Γ ⊢[PRAAx] s.a*s.a+middleOffset s ≐ t.a*t.a+middleOffset t := eq
    ipra_lc natEq expanded - (𝔞 s.a + 𝔞 t.a)*natEq ae
  have middleHalf : Γ ⊢[PRAAx] ZT.eq s.form.middleHalf t.form.middleHalf := by
    apply ZT.derive
    simp only [toZ_def]
    ipra_lc natEq (offset_readback s hs.andE₁ rs) - natEq (offset_readback t ht.andE₁ rt)
      - natEq ae + natEq off
  have be : Γ ⊢[PRAAx] ZT.eq (middle s.form) (middle t.form) := by
    ipra_lc [middle] 2*ZT.toZ_eq middleHalf
  have balanceS := discriminant_balance D p s hD hs
  have balanceT := discriminant_balance D q t hD ht
  have prod : Γ ⊢[PRAAx] (two*two)*(s.a*Cs) ≐ (two*two)*(s.a*Ct) := by
    ipra_lc -balanceS + balanceT + (ZT.toZ Γ (middle s.form)+ZT.toZ Γ (middle t.form))*ZT.toZ_eq be
      - 4*𝔞 Ct*natEq ae
  have fourPos : Γ ⊢[PRAAx] (two*two : PTm n) ≐ succ (pred (two*two)) :=
    Common.pos_of_one_le (Common.one_le_mul _ _ Common.one_le_two Common.one_le_two)
  have cEq := Common.mul_cancel_eq (Common.pos_of_one_le hs.andE₁) (Common.mul_cancel_eq fourPos prod)
  have trS := positive_trailing D s.a s.form hD hs.andE₂.andE₁ hs.andE₂.andE₂.andE₁
  have trT := positive_trailing D t.a t.form hD ht.andE₂.andE₁ ht.andE₂.andE₂.andE₁
  have leading : Γ ⊢[PRAAx] ZT.eq s.form.leading t.form.leading := by
    ipra_lc ZT.toZ_eq hs.andE₂.andE₁ + natEq ae - ZT.toZ_eq ht.andE₂.andE₁
  have trailing : Γ ⊢[PRAAx] ZT.eq s.form.trailing t.form.trailing := by
    ipra_lc ZT.toZ_eq trS.andE₂ + natEq cEq - ZT.toZ_eq trT.andE₂
  exact .andI leading (.andI middleHalf trailing)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalLevelReducedKey
