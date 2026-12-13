import IPRADerivations.AnalyticNumberTheory.GRH.Completion.CyclotomicTowerNormBound

/-! The tower divisor gives a lower bound at the full level exponent from positivity of the computed different discriminant. -/

set_option autoImplicit false
set_option maxHeartbeats 430000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicTowerNormDifferent

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open CyclotomicRowsEulerRows (differentRows different_shape different_integer)
open CyclotomicRowsIntegerCompanion (integerRows)
open CyclotomicTowerNormRows (divisible)
open CyclotomicTowerNormMagnitude (discriminant_lower)
open CyclotomicTowerNormBound (bound)
open FinalLevelDifferentNorm (normMagnitude discriminant)
open FinalLevelTargetPower (levelPower)
open GaussianPolynomialMonicCompanion (rowShape)
open private positive_left_factor from IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.FinalLevelDifferentNorm

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem positive_norm (F G d f : PTm n)
    (h : Γ ⊢[PRAAx] le one (discriminant F G d f)) :
    Γ ⊢[PRAAx] le one (normMagnitude F G f) := by
  let N := normMagnitude F G f
  have h2 := positive_left_factor (pw N two) (pw d f)
    (le_congr (.eqRefl _) (mul_comm (pw d f) (pw N two)) h)
  have e : Γ ⊢[PRAAx] pw N two ≐ N*pw N one :=
    (pw_succ N one).eqTrans (by ipra_ring)
  exact positive_left_factor N _ (le_congr (.eqRefl _) e h2)

theorem level_bound (F G d f R : PTm n)
    (h : Γ ⊢[PRAAx] le one (discriminant F G d f))
    (lo : Γ ⊢[PRAAx] le (pw R f) (normMagnitude F G f)) :
    Γ ⊢[PRAAx] le (pw R (levelPower f)) (discriminant F G d f) := by
  have p := positive_left_factor (pw d f) (pw (normMagnitude F G f) two) h
  exact le_trans (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right _ p))
    (discriminant_lower F G d f R lo)

theorem different_bound (F d f R : PTm n)
    (hf : Γ ⊢[PRAAx] le one f) (hR : Γ ⊢[PRAAx] le one R)
    (len : Γ ⊢[PRAAx] length F ≐ f) (hF : Γ ⊢[PRAAx] rowShape F f zero)
    (iF : Γ ⊢[PRAAx] integerRows F f zero)
    (h : Γ ⊢[PRAAx] divisible (differentRows F f) f R)
    (pos : Γ ⊢[PRAAx] le one (discriminant F (differentRows F f) d f)) :
    Γ ⊢[PRAAx] le (pw R (levelPower f)) (discriminant F (differentRows F f) d f) :=
  level_bound F _ d f R pos (bound F _ f R hf hR hF (different_shape F f) iF
    (different_integer F f hf len hF iF) h (positive_norm F _ d f pos))

def statement (F d f R : PTm n) : Fm PTm n :=
  (le one f ⋏ le one R ⋏ (length F ≐ f) ⋏ rowShape F f zero ⋏ integerRows F f zero ⋏
    divisible (differentRows F f) f R ⋏ le one (discriminant F (differentRows F f) d f)) ⟶
  le (pw R (levelPower f)) (discriminant F (differentRows F f) d f)

theorem result (F d f R : PTm n) : Γ ⊢[PRAAx] statement F d f R := by
  let input := le one f ⋏ le one R ⋏ (length F ≐ f) ⋏ rowShape F f zero ⋏ integerRows F f zero ⋏
    divisible (differentRows F f) f R ⋏ le one (discriminant F (differentRows F f) d f)
  refine .impI ?_
  have h : input :: Γ ⊢[PRAAx] input := Prf.hyp0
  unfold input at h
  ipra_obtain ⟨hf,hR,len,hF,iF,div,pos⟩ := h
  exact different_bound F d f R hf hR len hF iF div pos

theorem result_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 4
    (statement (var 0) (var 1) (var 2) (var 3)) :=
  closeUniv 4 (result _ _ _ _)

#print axioms positive_norm
#print axioms level_bound
#print axioms different_bound
#print axioms result
#print axioms result_closed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicTowerNormDifferent
