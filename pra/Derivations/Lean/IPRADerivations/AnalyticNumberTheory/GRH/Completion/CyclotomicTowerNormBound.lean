import IPRADerivations.AnalyticNumberTheory.GRH.Completion.CyclotomicTowerNormRows

/-! The common divisor of the coefficients contributes its degree-th power to the absolute norm in the integral monic quotient. -/

set_option autoImplicit false
set_option maxHeartbeats 430000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicTowerNormBound

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_of_eq')
open CyclotomicRowsIntegerCompanion (integerRows)
open CyclotomicTowerNormEntries (multiple_of_rows)
open CyclotomicTowerNormMagnitude (factor lower discriminant_lower)
open CyclotomicTowerNormRows (divisible dividedRows divided_shape divided_integer divided_exact)
open FinalLevelDifferentNorm (normMagnitude discriminant)
open GaussianPolynomialMonicCompanion (rowShape)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem exact_factor (F G f R : PTm n)
    (hf : Γ ⊢[PRAAx] le one f) (hR : Γ ⊢[PRAAx] le one R)
    (hF : Γ ⊢[PRAAx] rowShape F f zero) (hG : Γ ⊢[PRAAx] rowShape G f zero)
    (iF : Γ ⊢[PRAAx] integerRows F f zero) (iG : Γ ⊢[PRAAx] integerRows G f zero)
    (h : Γ ⊢[PRAAx] divisible G f R) :
    Γ ⊢[PRAAx] normMagnitude F G f ≐ pw R f*normMagnitude F (dividedRows G f R) f :=
  factor F G _ f R hf hF hG (divided_shape G f R) iF iG (divided_integer G f R hR h)
    (multiple_of_rows _ _ _ _ (divided_exact G f R hR iG))

theorem divisor (F G f R : PTm n)
    (hf : Γ ⊢[PRAAx] le one f) (hR : Γ ⊢[PRAAx] le one R)
    (hF : Γ ⊢[PRAAx] rowShape F f zero) (hG : Γ ⊢[PRAAx] rowShape G f zero)
    (iF : Γ ⊢[PRAAx] integerRows F f zero) (iG : Γ ⊢[PRAAx] integerRows G f zero)
    (h : Γ ⊢[PRAAx] divisible G f R) :
    Γ ⊢[PRAAx] dvd (pw R f) (normMagnitude F G f) :=
  dvd_of_eq' (Common.pos_of_one_le (pw_one_le hR f)) (exact_factor F G f R hf hR hF hG iF iG h)

theorem bound (F G f R : PTm n)
    (hf : Γ ⊢[PRAAx] le one f) (hR : Γ ⊢[PRAAx] le one R)
    (hF : Γ ⊢[PRAAx] rowShape F f zero) (hG : Γ ⊢[PRAAx] rowShape G f zero)
    (iF : Γ ⊢[PRAAx] integerRows F f zero) (iG : Γ ⊢[PRAAx] integerRows G f zero)
    (h : Γ ⊢[PRAAx] divisible G f R)
    (nonzero : Γ ⊢[PRAAx] le one (normMagnitude F G f)) :
    Γ ⊢[PRAAx] le (pw R f) (normMagnitude F G f) :=
  lower F G _ f R nonzero (exact_factor F G f R hf hR hF hG iF iG h)

def guard (F G f R : PTm n) : Fm PTm n :=
  le one f ⋏ le one R ⋏ rowShape F f zero ⋏ rowShape G f zero ⋏
    integerRows F f zero ⋏ integerRows G f zero ⋏ divisible G f R

def conclusion (F G f R d : PTm n) : Fm PTm n :=
  (normMagnitude F G f ≐ pw R f*normMagnitude F (dividedRows G f R) f) ⋏
  (le one (normMagnitude F G f) ⟶
    le (pw R f) (normMagnitude F G f) ⋏ le (pw d f*pw R (two*f)) (discriminant F G d f))

theorem result (F G f R d : PTm n) :
    Γ ⊢[PRAAx] guard F G f R ⟶ conclusion F G f R d := by
  refine .impI ?_
  have h : guard F G f R :: Γ ⊢[PRAAx] guard F G f R := Prf.hyp0
  unfold guard at h
  ipra_obtain ⟨hf,hR,hF,hG,iF,iG,hh⟩ := h
  have eq := exact_factor F G f R hf hR hF hG iF iG hh
  refine .andI eq (.impI ?_)
  have lo := lower (Γ := le one (normMagnitude F G f) :: guard F G f R :: Γ) F G _ f R Prf.hyp0 eq.wk
  exact .andI lo (discriminant_lower F G d f R lo)

theorem result_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 5
    (guard (var 0) (var 1) (var 2) (var 3) ⟶ conclusion (var 0) (var 1) (var 2) (var 3) (var 4)) :=
  closeUniv 5 (result _ _ _ _ _)

#print axioms exact_factor
#print axioms divisor
#print axioms bound
#print axioms result
#print axioms result_closed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicTowerNormBound
