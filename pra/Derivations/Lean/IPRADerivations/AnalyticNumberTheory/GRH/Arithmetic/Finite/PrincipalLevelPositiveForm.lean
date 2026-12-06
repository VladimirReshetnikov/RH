import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.PrincipalLevelCenteredForm
import IPRADerivations.DiophantineNumberTheory.Coprime

/-! Positivity and initial representations for Gauss reduction with
the original imaginary quadratic field parameter. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalLevelPositiveForm

open_ipra
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (eq_of_dvd')
open PrincipalLevelQuadraticForm (Form discriminant middle value)

variable {n : ℕ} {Γ : List (Fm PTm n)}

local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk _ t)

def trailingNat (f : Form n) : PTm n := monus f.trailing.pos f.trailing.neg

private theorem consecutive_nonnegative (m : ZT n) :
    Γ ⊢[PRAAx] zle (ZT.natLit 0) (m*(m+ZT.natLit 1)) := by
  refine .orE (lt_or_le m.pos m.neg) ?_ ?_
  · have h : (lt m.pos m.neg::Γ) ⊢[PRAAx] le (succ m.pos) m.neg := Prf.hyp0
    refine zle_of_comb (sl h*(sl h+1)) ?_ (by znn)
    ipra_norm
    simp only [toZ_def]
    ring
  · have h : (le m.neg m.pos::Γ) ⊢[PRAAx] le m.neg m.pos := Prf.hyp0
    refine zle_of_comb (sl h*(sl h+1)) ?_ (by znn)
    ipra_norm
    simp only [toZ_def]
    ring

/-- A natural leading coefficient and negative discriminant force
a positive trailing coefficient. Recover its exact natural value. -/
theorem positive_trailing (D a : PTm n) (f : Form n)
    (hD : Γ ⊢[PRAAx] le one D)
    (lead : Γ ⊢[PRAAx] ZT.eq f.leading (ZT.ofNat a))
    (disc : Γ ⊢[PRAAx] discriminant (ZT.ofNat D) f) :
    Γ ⊢[PRAAx] le one (trailingNat f) ⋏ ZT.eq f.trailing (ZT.ofNat (trailingNat f)) := by
  let c := f.trailing
  let m := f.middleHalf
  have mGood := consecutive_nonnegative (Γ := Γ) m
  have cGood : Γ ⊢[PRAAx] lt c.neg c.pos := by
    refine .orE (lt_or_le c.neg c.pos) Prf.hyp0 ?_
    have cWrong : (le c.pos c.neg::Γ) ⊢[PRAAx] le c.pos c.neg := Prf.hyp0
    have disc' : (le c.pos c.neg::Γ) ⊢[PRAAx]
      ZT.eq (ZT.ofNat D+m*(m+ZT.natLit 1)) (f.leading*c) := disc.wk
    refine false_of_comb (𝔞 a*sl cWrong+sl hD.wk+zsl mGood.wk) ?_ (by znn) _
    linear_combination (norm := (ipra_norm; simp only [toZ_def]; ring))
      ZT.toZ_eq disc'+ZT.toZ _ c*ZT.toZ_eq lead.wk
  have cEq := eq_add_of_le (le_of_lt cGood)
  have read : Γ ⊢[PRAAx] ZT.eq c (ZT.ofNat (trailingNat f)) := by
    apply ZT.derive
    rw [toZ_def, ZT.toZ_ofNat]
    change 𝔞 c.pos-𝔞 c.neg = 𝔞 (monus c.pos c.neg)
    ipra_lc natEq cEq
  exact .andI (Common.one_le_monus_of_lt c.neg c.pos cGood) read

/-- The form attached to a root of `m²+m+D` modulo the prime. -/
def initial (D p m : PTm n) : Form n :=
  ⟨ZT.ofNat p, ZT.ofNat m, ZT.ofNat (quo (D+m*(m+one)) p)⟩

theorem initial_form (D p m : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (hp : Γ ⊢[PRAAx] le one p)
    (root : Γ ⊢[PRAAx] dvd p (D+m*(m+one))) :
    let f := initial D p m
    Γ ⊢[PRAAx] discriminant (ZT.ofNat D) f ⋏
      ZT.eq (value f (ZT.natLit 1) (ZT.natLit 0)) (ZT.ofNat p) ⋏
      le one (trailingNat f) ⋏ ZT.eq f.trailing (ZT.ofNat (trailingNat f)) := by
  intro f
  have hDisc : Γ ⊢[PRAAx] discriminant (ZT.ofNat D) f := by
    unfold discriminant f
    ipra_lc [initial] natEq (eq_of_dvd' (Common.pos_of_one_le hp) root)
  have represents : Γ ⊢[PRAAx] ZT.eq (value f (ZT.natLit 1) (ZT.natLit 0)) (ZT.ofNat p) := by
    ipra_lc [f, initial, value, middle]
  exact .andI hDisc (.andI represents (positive_trailing D p f hD (.eqRefl _) hDisc))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalLevelPositiveForm
