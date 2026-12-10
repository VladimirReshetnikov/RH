import IPRADerivations.Analysis.Polynomials.RootFinding.Adequacy.GaussianRootSchedule
import IPRADerivations.Analysis.Polynomials.Coefficients.NamedCoefficients.GaussianCoefficientNameBounds

/-! Simultaneously choose a real refinement and a principal Euler cutoff. -/

set_option autoImplicit false
set_option maxHeartbeats 375000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRightFiniteEulerScale

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalHorner (positive_product)
open GaussianRootSchedule (binaryLength binary_length_correct binary_length_minimal)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk Γ t)

/-- Choose the multiplier before obtaining any later source report. -/
def refinementMultiplier (S b : PTm n) : PTm n :=
  unit (num 4*(b+binaryLength S+num 7))

/-- On the refined contour mesh T, use X=T² and hyperbola cutoff T.
The binary length of X and its square fit an arbitrary dyadic reserve. -/
theorem refined_cutoff_fits (S b : PTm n) (hS : Γ ⊢[PRAAx] le one S) :
    let m := refinementMultiplier S b
    let T := S*m
    let X := T*T
    let B := binaryLength X
    Γ ⊢[PRAAx] le one m ⋏ le one T ⋏ le B T ⋏ le ((succ B*succ B)*unit b) T := by
  intro m T X B
  let k := b+binaryLength S+num 7; let W := unit k; let C := succ B
  have hm : Γ ⊢[PRAAx] le one m := unit_positive (num 4*k)
  have hT := positive_product S m hS hm
  have hk : Γ ⊢[PRAAx] le one k := le_trans (Common.one_le_succ (num 6)) (le_add_left _ _)
  have hSW : Γ ⊢[PRAAx] le S W :=
    le_trans (binary_length_correct S).andE₁ (pw_le_pw_exp Common.one_le_two (le_trans (le_add_left _ _) (le_add_right _ _)))
  have hTop : Γ ⊢[PRAAx] le T (unit (num 5*k)) := le_congr (.eqRefl _)
    ((pw_add two k (num 4*k)).eqSymm.eqTrans (congrAp2 powF (by ipra_ring) (.eqRefl two))) (mul_le_mul_right m hSW)
  have cap : Γ ⊢[PRAAx] le X (unit (num 10*k)) := le_congr (.eqRefl _)
    ((pw_add two (num 5*k) (num 5*k)).eqSymm.eqTrans (congrAp2 powF (by ipra_ring) (.eqRefl two)))
    (Common.mul_le_mul hTop hTop)
  have hB : Γ ⊢[PRAAx] le B (num 10*k) :=
    .orE (lt_or_le (num 10*k) B) (.botE _ (.impE (binary_length_minimal X _ Prf.hyp0) cap.wk)) Prf.hyp0
  have hC : Γ ⊢[PRAAx] le C (num 11*W) := le_trans
    (show Γ ⊢[PRAAx] le C (num 11*k) by dsimp only [C]; ipra_le sl hB + sl hk)
    (mul_le_mul_left (num 11) (le_trans (le_succ_self k) (RationalClosure.succ_le_two_pow k)))
  have e128 : Γ ⊢[PRAAx] unit (num 7) ≐ num 128 := pw_numeral 2 7; have h128 := natEq e128
  have payCoeff : Γ ⊢[PRAAx] le ((num 11*W)*(num 11*W)*unit b) ((W*W)*(unit b*unit (num 7))) := by
    ipra_le 7 * 𝔞 W * 𝔞 W * 𝔞 (unit b) with -𝔞 W * 𝔞 W * 𝔞 (unit b) * h128
  have read : Γ ⊢[PRAAx] (W*W)*(unit b*unit (num 7)) ≐ unit ((k+k)+(b+num 7)) :=
    (congrMul (pw_add two k k).eqSymm (pw_add two b (num 7)).eqSymm).eqTrans (pw_add two (k+k) (b+num 7)).eqSymm
  have payExp : Γ ⊢[PRAAx] le ((k+k)+(b+num 7)) (num 4*k) := by
    dsimp only [k]; ipra_le 𝔞 b + 2 * 𝔞 (binaryLength S) + 7
  have fine : Γ ⊢[PRAAx] le m T := by dsimp only [T]; ipra_le sl hS * 𝔞 m
  have result := le_trans (mul_le_mul_right (unit b) (Common.mul_le_mul hC hC))
    (le_trans payCoeff (le_trans (le_congr read.eqSymm (.eqRefl _) (pw_le_pw_exp Common.one_le_two payExp)) fine))
  have includeB : Γ ⊢[PRAAx] le B ((C*C)*unit b) := by
    dsimp only [C]; ipra_le (𝔞 B + 1) * (𝔞 B + 1) * sl (unit_positive (Γ := Γ) b) + 𝔞 B * 𝔞 B + 𝔞 B + 1
  exact .andI hm (.andI hT (.andI (le_trans includeB result) result))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRightFiniteEulerScale
