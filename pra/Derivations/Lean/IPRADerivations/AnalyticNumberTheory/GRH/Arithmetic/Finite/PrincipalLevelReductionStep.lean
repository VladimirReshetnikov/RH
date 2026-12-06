import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.PrincipalLevelPositiveForm

/-! One bounded Gauss reduction step on a represented prime. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalLevelReductionStep

open_ipra
open PrincipalLevelCenteredForm (amount center_form centered)
open PrincipalLevelPositiveForm (positive_trailing trailingNat)
open PrincipalLevelQuadraticForm (Form discriminant middle swap swap_discriminant swap_value value)

variable {n : ℕ} {Γ : List (Fm PTm n)}

structure State (n : ℕ) where
  a : PTm n
  form : Form n
  x : ZT n
  y : ZT n

def valid (D p : PTm n) (s : State n) : Fm PTm n :=
  le one s.a ⋏ ZT.eq s.form.leading (ZT.ofNat s.a) ⋏ discriminant (ZT.ofNat D) s.form ⋏
    ZT.eq (value s.form s.x s.y) (ZT.ofNat p)

def reduced (s : State n) : Fm PTm n :=
  zle (-ZT.ofNat s.a) (middle s.form) ⋏ zle (middle s.form) (ZT.ofNat s.a) ⋏ le s.a (trailingNat s.form)

def center (s : State n) : State n :=
  ⟨s.a, centered s.a s.form, s.x-amount s.a s.form.middleHalf*s.y, s.y⟩

def exchange (s : State n) : State n :=
  let t := center s
  ⟨trailingNat t.form, swap t.form, t.y, -t.x⟩

/-- Centering keeps the invariant and bounds the signed middle coefficient. -/
theorem valid_center (D p : PTm n) (s : State n) (hs : Γ ⊢[PRAAx] valid D p s) :
    let t := center s
    Γ ⊢[PRAAx] valid D p t ⋏ zle (-ZT.ofNat t.a) (middle t.form) ⋏ zle (middle t.form) (ZT.ofNat t.a) := by
  intro t
  have data := center_form (ZT.ofNat D) s.a s.form s.x s.y hs.andE₁ hs.andE₂.andE₁ hs.andE₂.andE₂.andE₁
  have rep : Γ ⊢[PRAAx] ZT.eq (value t.form t.x t.y) (ZT.ofNat p) :=
    ZT.derive ((ZT.toZ_eq data.andE₂.andE₁).trans (ZT.toZ_eq hs.andE₂.andE₂.andE₂))
  exact .andI (.andI hs.andE₁ (.andI hs.andE₂.andE₁ (.andI data.andE₁ rep))) data.andE₂.andE₂

/-- Exchanging after the shear keeps the original prime representation
and takes its positive leading coefficient from the exact trailing term. -/
theorem valid_exchange (D p : PTm n) (s : State n) (hD : Γ ⊢[PRAAx] le one D)
    (hs : Γ ⊢[PRAAx] valid D p s) : Γ ⊢[PRAAx] valid D p (exchange s) := by
  let t := center s
  have ht := (valid_center D p s hs).andE₁
  have hC := positive_trailing D t.a t.form hD ht.andE₂.andE₁ ht.andE₂.andE₂.andE₁
  have hDisc := swap_discriminant (ZT.ofNat D) t.form ht.andE₂.andE₂.andE₁
  have read : Γ ⊢[PRAAx] ZT.eq (value (swap t.form) t.y (-t.x)) (value t.form t.x t.y) := swap_value t.form t.x t.y
  have repr : Γ ⊢[PRAAx] ZT.eq (value (swap t.form) t.y (-t.x)) (ZT.ofNat p) :=
    ZT.derive ((ZT.toZ_eq read).trans (ZT.toZ_eq ht.andE₂.andE₂.andE₂))
  exact .andI hC.andE₁ (.andI hC.andE₂ (.andI hDisc repr))

/-- Either the centered form is reduced or the valid exchanged form
has a strictly smaller leading coefficient. -/
theorem center_or_descent (D p : PTm n) (s : State n) (hD : Γ ⊢[PRAAx] le one D)
    (hs : Γ ⊢[PRAAx] valid D p s) :
    Γ ⊢[PRAAx] (valid D p (center s) ⋏ reduced (center s)) ⋎
      (valid D p (exchange s) ⋏ lt (exchange s).a s.a) := by
  let t := center s
  have centered := valid_center D p s hs
  have swapped := valid_exchange D p s hD hs
  refine .orE (lt_or_le (trailingNat t.form) t.a) ?_ ?_
  · exact .orI₂ (.andI swapped.wk Prf.hyp0)
  · exact .orI₁ (.andI centered.andE₁.wk
      (.andI centered.andE₂.andE₁.wk (.andI centered.andE₂.andE₂.wk Prf.hyp0)))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalLevelReductionStep
