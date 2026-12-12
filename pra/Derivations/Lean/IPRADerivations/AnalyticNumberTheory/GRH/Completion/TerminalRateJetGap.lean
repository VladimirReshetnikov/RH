import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateUnitBounds

/-! Compare the two weighted jet rows with the full unit column at the
same factorial denominator. The lower bound makes natural subtraction
exact, including when no place of either kind is present. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateJetGap

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open PrimeRemainderHarmonicBound (logNum)
open TerminalGainArchActualPrice (rowDemand)
open TerminalGainArchScaledJet (jet row)

variable {Γ : List (Fm PTm 1)}

def gap (N J E U : PTm 1) := monus (fact N*J) (E*U)

private theorem cost (M L E V j b : PTm 1)
    (hM : Γ ⊢[PRAAx] le one M) (hj : Γ ⊢[PRAAx] le one j)
    (cap : Γ ⊢[PRAAx] le j b) (paid : Γ ⊢[PRAAx] le (M*rowDemand b) L)
    (price :
      let F := fact L
      let A := logNum M F b
      Γ ⊢[PRAAx] le (two*E*A+V+num 4*E*quo F M) (num 30*E*A)) :
    Γ ⊢[PRAAx] le (jet M L E V j) (j*(num 30*E*logNum M (fact L) b)) := by
  let H := pw b two
  have hb := le_trans hj cap
  have h : Γ ⊢[PRAAx] le j H := le_trans cap (le_base_pw Common.one_le_two)
  have fit := le_trans (mul_le_mul_left M (Common.mul_le_mul
    (le_congr (fact_zero zero).eqSymm (.eqRefl _) (Analysis.GammaEulerMesh.factorial_positive H))
    (pw_le_pw_exp (le_trans hj h) h))) paid
  have base : Γ ⊢[PRAAx] jet M L E V zero ≐ zero := by
    unfold jet logNum
    ipra_rw [show Γ ⊢[PRAAx] fact zero ≐ one from fact_zero zero,Common.mul_one_right M,monus_self _]
    ipra_ring
  have result := row j zero j b M L E V hM hb hj
    (le_congr (.eqRefl _) (zero_add j).eqSymm (le_refl _))
    (le_congr (zero_add j).eqSymm (.eqRefl _) h) fit price
  exact le_congr (.eqRefl _) ((congrAdd base (.eqRefl _)).eqTrans (zero_add _)) result

theorem range (M L E V u v b w N U : PTm 1)
    (hM : Γ ⊢[PRAAx] le one M) (hw : Γ ⊢[PRAAx] le one w)
    (cap : Γ ⊢[PRAAx] le w b) (paid : Γ ⊢[PRAAx] le (M*rowDemand b) L)
    (price :
      let F := fact L
      let A := logNum M F b
      Γ ⊢[PRAAx] le (num 17*E*A) V ⋏ le (two*E*A+V+num 4*E*quo F M) (num 30*E*A))
    (unit : Γ ⊢[PRAAx] le U (num 4*u*b*fact N*logNum M (fact L) b)) :
    let A := logNum M (fact L) b
    let J := u*jet M L E V b+v*jet M L E V w
    let Z := fact N*E*(u*b+v*w)*A
    Γ ⊢[PRAAx] (E*U+gap N J E U ≐ fact N*J) ⋏
      le (num 13*Z) (gap N J E U) ⋏ le (gap N J E U) (num 30*Z) := by
  intro A J Z
  have upper := mul_le_mul_left (fact N) (Common.add_le_add
    (mul_le_mul_left u (cost M L E V b b hM (le_trans hw cap) (le_refl _) paid price.andE₂))
    (mul_le_mul_left v (cost M L E V w b hM hw cap paid price.andE₂)))
  have low := mul_le_mul_left (fact N*(u*b+v*w)) price.andE₁
  have lower : Γ ⊢[PRAAx] le (E*U+num 13*Z) (fact N*J) := by
    ipra_le! with [low,mul_le_mul_left E unit] using [J,Z,A,jet]
  have eq : Γ ⊢[PRAAx] E*U+gap N J E U ≐ fact N*J :=
    (eq_add_of_le (le_trans (le_add_right _ _) lower)).eqSymm
  exact .andI eq (.andI (by ipra_le! with [lower,eq])
    (le_trans (Common.monus_le_self _ _) (by ipra_le! with [upper] using [J,Z,A])))

#print axioms range

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateJetGap
