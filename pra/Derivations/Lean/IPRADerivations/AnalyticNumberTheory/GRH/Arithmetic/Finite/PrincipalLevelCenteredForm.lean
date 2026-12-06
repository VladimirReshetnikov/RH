import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.PrincipalLevelQuadraticForm
import IPRADerivations.Core.CertificateTactics

/-! Compute the centered Gauss shear by one natural division, even
when the original half middle coefficient is signed. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalLevelCenteredForm

open_ipra
open PrincipalLevelQuadraticForm (Form discriminant middle shear shear_discriminant shear_value value)

variable {n : ℕ} {Γ : List (Fm PTm n)}

local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk _ t)

private def shifted (a : PTm n) (m : ZT n) : PTm n := m.pos+pred a*m.neg+quo a two

/-- The shear carries the half middle coefficient to a centered residue. -/
def amount (a : PTm n) (m : ZT n) : ZT n := ZT.ofNat m.neg-ZT.ofNat (quo (shifted a m) a)

@[simp] theorem subst_amount {k : ℕ} (σ : Fin n → PTm k) (a : PTm n) (m : ZT n) :
    (amount a m).subst σ = amount (Syn.subst σ a) (m.subst σ) := by
  unfold amount
  rw [ZT.subst_sub, ZT.subst_ofNat, ZT.subst_ofNat]
  simp [shifted, ZT.subst]

def centered (a : PTm n) (f : Form n) : Form n := shear f (amount a f.middleHalf)

private theorem residue (a : PTm n) (m : ZT n) (ha : Γ ⊢[PRAAx] le one a) :
    Γ ⊢[PRAAx] ZT.eq (m+ZT.ofNat a*amount a m)
      (ZT.ofNat (rem (shifted a m) a)-ZT.ofNat (quo a two)) := by
  have pos := Common.pos_of_one_le ha
  have division := (div_mod_at (x := shifted a m) pos).andE₁
  have eval : ZT.toZ Γ m = 𝔞 m.pos-𝔞 m.neg := rfl
  ipra_lc [amount, shifted] natEq division+𝔞 m.neg*natEq pos+eval

theorem centered_middle (a : PTm n) (f : Form n) (ha : Γ ⊢[PRAAx] le one a)
    (leading : Γ ⊢[PRAAx] ZT.eq f.leading (ZT.ofNat a)) :
    Γ ⊢[PRAAx] zle (-ZT.ofNat a) (middle (centered a f)) ⋏ zle (middle (centered a f)) (ZT.ofNat a) := by
  let m := f.middleHalf
  let d := quo a two
  let r := rem (shifted a m) a
  have mid : Γ ⊢[PRAAx] ZT.eq (centered a f).middleHalf (ZT.ofNat r-ZT.ofNat d) := by
    ipra_lc [centered, shear] ZT.toZ_eq (residue a m ha)+ZT.toZ Γ (amount a m)*ZT.toZ_eq leading
  have division := div_mod_at (x := a) (Γ := Γ) (.eqRefl two)
  have halfLo : Γ ⊢[PRAAx] le (two*d) a := Division.mul_quo_le (.eqRefl two)
  have halfHi : Γ ⊢[PRAAx] le a (two*d+one) := le_congr division.andE₁.eqSymm (.eqRefl _)
    (add_le_add_left (two*d) (Common.le_of_lt_succ division.andE₂))
  have hr : Γ ⊢[PRAAx] le (succ r) a := (div_mod_at (x := shifted a m) (Common.pos_of_one_le ha)).andE₂
  have lo : Γ ⊢[PRAAx] zle (-ZT.ofNat a) (middle (centered a f)) := by
    ipra_zle [middle] sl halfLo+2*𝔞 r+1 with 2*ZT.toZ_eq mid
  have hi : Γ ⊢[PRAAx] zle (middle (centered a f)) (ZT.ofNat a) := by
    ipra_zle [middle] 2*sl hr+sl halfHi with -2*ZT.toZ_eq mid
  exact .andI lo hi

/-- The computed shear preserves the discriminant and the represented
value under its inverse coordinate change. -/
theorem center_form (D : ZT n) (a : PTm n) (f : Form n) (x y : ZT n)
    (ha : Γ ⊢[PRAAx] le one a) (leading : Γ ⊢[PRAAx] ZT.eq f.leading (ZT.ofNat a))
    (disc : Γ ⊢[PRAAx] discriminant D f) :
    let F := centered a f
    let X := x-amount a f.middleHalf*y
    Γ ⊢[PRAAx] discriminant D F ⋏ ZT.eq (value F X y) (value f x y) ⋏
      zle (-ZT.ofNat a) (middle F) ⋏ zle (middle F) (ZT.ofNat a) :=
  .andI (shear_discriminant D f (amount a f.middleHalf) disc)
    (.andI (shear_value f (amount a f.middleHalf) x y) (centered_middle a f ha leading))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalLevelCenteredForm
