import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexAssigned
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexBinary

/-! The assigned allowance covers the effective index product from
the source argument. Prove both the level and ordinary inequalities
after clearing the rational logarithm and prime denominators. -/

set_option autoImplicit false
set_option maxHeartbeats 760000
set_option maxRecDepth 6200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexEffective

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open QuarticTaylorBudgets (strictBinaryLength)
open SourceIndexEffectiveProduct (numerator)
open SourceIndexProduct (levelExponent)
open TerminalOriginalPrimeLoss (denominator smallNonsplit liftMultiplier ordinary_at level_at
  small_zero_at_cutoff)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem level (d N Q m f a b L F h k : PTm n)
    (width : Γ ⊢[PRAAx] le h (two*k)) (high : Γ ⊢[PRAAx] le N Q) :
    Γ ⊢[PRAAx] le (denominator N F*levelExponent m f b h)
      (num 9*k*TerminalOriginalPrimeLoss.numerator d Q N Q m f a b L F) := by
  have e := level_at d N Q m f a b L F (small_zero_at_cutoff d Q N high)
  ipra_rw [e]
  ipra_le! with [mul_le_mul_left (denominator N F*m*f*b) width]
    using [levelExponent,TerminalOriginalPrimeLoss.level]

private theorem scalar (S f a L F t h k : PTm n)
    (digits : Γ ⊢[PRAAx] le (t*F) (num 3*L))
    (width : Γ ⊢[PRAAx] le h (two*k)) :
    Γ ⊢[PRAAx] le (two*S*(F*F)*(f*a*h*pw t two)) (num 9*k*(num 4*S*f*a*(L*L))) := by
  have pair := Common.mul_le_mul width (Common.mul_le_mul digits digits)
  ipra_rw [Common.pw_two t]
  ipra_le 𝔞 (two*S*f*a)*sl pair

theorem ordinary (d p N Q m f a b L F h k : PTm n)
    (digits : Γ ⊢[PRAAx] le (strictBinaryLength b*F) (num 3*L))
    (width : Γ ⊢[PRAAx] le h (two*k)) (hp : Γ ⊢[PRAAx] le one p)
    (low : Γ ⊢[PRAAx] le p N) (chosen : Γ ⊢[PRAAx] smallNonsplit d p N ≐ one)
    (boost : Γ ⊢[PRAAx] le one (liftMultiplier m p)) :
    Γ ⊢[PRAAx] le (denominator N F*quo (numerator f a b h) p)
      (num 9*k*TerminalOriginalPrimeLoss.numerator d p N Q m f a b L F) := by
  apply Common.mul_cancel_le hp
  have lower : Γ ⊢[PRAAx] le (p*quo (numerator f a b h) p) (numerator f a b h) :=
    Division.mul_quo_le (Common.pos_of_one_le hp)
  have read := ordinary_at d p N Q m f a b L F hp low chosen
  have bound : Γ ⊢[PRAAx] le (denominator N F*numerator f a b h)
      (num 9*k*(num 4*fact N*f*a*(L*L))) :=
    scalar (fact N) f a L F _ h k digits width
  have pay := le_trans (mul_le_mul_left _ lower) bound
  have grow := mul_le_mul_left (num 9*k*(num 4*fact N*f*a*(L*L))) boost
  ipra_le sl pay + sl grow with 𝔞 (num 9*k)*natEq read

#print axioms level
#print axioms ordinary

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexEffective
