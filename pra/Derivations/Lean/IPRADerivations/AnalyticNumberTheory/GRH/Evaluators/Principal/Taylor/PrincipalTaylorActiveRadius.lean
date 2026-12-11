import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.Taylor.QuarticTaylorBudgets
import IPRADerivations.AnalyticNumberTheory.GRH.Certificates.Reports.RightGridVertexTranslation
import IPRADerivations.Core.OrderTactics

/-! The original grid only activates columns at or to the right of
one half. Its literal rational queries therefore have a stronger
Taylor radius than the generic report-strip queries. -/

set_option autoImplicit false
set_option maxHeartbeats 130000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalTaylorActiveRadius

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (code normSq normSq_code)
open GaussianRationalMetric (bounded bounded_of_cleared)
open QuadraticRightBoxGrid (centeredVertex)
open QuarticTaylorCoefficientProgram (anchor)
open QuarticTaylorBudgets (anchor_eq_square anchor_at_least_1024)
open RightGridVertexTranslation (vertexNumerator centered_vertex_represents)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk Γ t)

theorem three_le_eight_anchor (J : PTm n) :
    Γ ⊢[PRAAx] le (num 3) (num 8*anchor J) :=
  by ipra_le! with [QuarticTaylorBudgets.anchor_positive (Γ := Γ) J]

/-- The actual vertex with real part in `[1/2, 4]` has centered
rational radius at most `A - 1/4` over the full report height. -/
theorem centered_vertex_three_eighths_gap_extended (J S H i j : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hl : Γ ⊢[PRAAx] le S (two*i))
    (hr : Γ ⊢[PRAAx] le i (num 4*S)) (hj : Γ ⊢[PRAAx] le j (two*(H*S)))
    (hH : Γ ⊢[PRAAx] le H (J+num 12)) : Γ ⊢[PRAAx]
    bounded (centeredVertex J S H i j) (monus (num 8*anchor J) (num 3)) (num 8) := by
  let A := anchor J
  let G := monus (num 8*A) (num 4)
  let R := monus (num 8*A) (num 3)
  let X := monus (S*A) i
  let Y := S*H
  let Z := code (ZT.ofNat zero) ⟨j,Y⟩
  have hq : Γ ⊢[PRAAx] le (num 8) A := by ipra_le! with [anchor_at_least_1024 (Γ := Γ) J]
  have hA : Γ ⊢[PRAAx] le i (S*A) := by ipra_le! with [hr, mul_le_mul_left S hq]
  have hG : Γ ⊢[PRAAx] le (num 4) (num 8*A) := by ipra_le!
  have ex := natEq (eq_add_of_le hA)
  have eg := natEq (eq_add_of_le hG)
  have er := natEq (eq_add_of_le (three_le_eight_anchor (Γ := Γ) J))
  ipra_simps
  have hX : Γ ⊢[PRAAx] le (num 8*X) (G*S) := by
    ipra_le 4*sl hl using
      try dsimp only [X,G]
      try ipra_simps
      linear_combination 8*ex - 𝔞 S*eg
  have hY : Γ ⊢[PRAAx] le (normSq Z) (Y*Y) := by
    ipra_le 𝔞 j*sl hj using
      simp only [Z, normSq_code, ZT.toZ_ofNat]
      simp only [ZT.toZ]
      dsimp only [Y]
      ipra_simps
      ring
  have hGrow : Γ ⊢[PRAAx] le (num 64*(H*H)) (two*G+one) := by
    have hH2 := Common.mul_le_mul hH hH
    have ea := natEq (anchor_eq_square (Γ := Γ) J)
    ipra_simps
    ipra_le 64*sl hH2 + 960*sl (zero_le ((J+num 12)*(J+num 12)))
      + 14*sl (zero_le A) + sl hq + sl (zero_le one) using
      try dsimp only [G]
      try ipra_simps
      linear_combination ea - 2*eg
  have hRNext : Γ ⊢[PRAAx] R ≐ G+one := by
    apply deriveNat
    dsimp only [R,G]
    ipra_simps
    linear_combination eg-er
  have eNorm : Γ ⊢[PRAAx] normSq (vertexNumerator J S H i j) ≐ X*X+normSq Z := by
    apply deriveNat
    ipra_simps
    simp only [vertexNumerator, Z, normSq_code, ZT.toZ_ofNat]
    simp only [ZT.toZ]
    dsimp only [A,X,Y] at ex ⊢
    ipra_simps
    rw [ex]
    ring
  apply bounded_of_cleared _ _ _ _ _ hS (by ipra_pos) (centered_vertex_represents J S H i j hS)
  have eNorm' := natEq eNorm
  have eNext := natEq hRNext
  ipra_simps
  have hx2 := Common.mul_le_mul hX hX
  have hg := mul_le_mul_right (S*S) hGrow
  ipra_le sl hx2 + 64*sl hY + sl hg using
    dsimp only [R] at eNext
    try ipra_simps
    rw [eNorm', eNext]
    try dsimp only [Y]
    try ipra_simps
    ring

theorem centered_vertex_three_eighths_gap (J S H i j : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hl : Γ ⊢[PRAAx] le S (two*i))
    (hr : Γ ⊢[PRAAx] le i (num 4*S)) (hj : Γ ⊢[PRAAx] le j (two*(H*S)))
    (hH : Γ ⊢[PRAAx] le H (J+num 8)) : Γ ⊢[PRAAx]
    bounded (centeredVertex J S H i j) (monus (num 8*anchor J) (num 3)) (num 8) :=
  centered_vertex_three_eighths_gap_extended J S H i j hS hl hr hj (by ipra_le!)

theorem centered_vertex_quarter_gap_extended (J S H i j : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hl : Γ ⊢[PRAAx] le S (two*i))
    (hr : Γ ⊢[PRAAx] le i (num 4*S)) (hj : Γ ⊢[PRAAx] le j (two*(H*S)))
    (hH : Γ ⊢[PRAAx] le H (J+num 12)) : Γ ⊢[PRAAx]
    bounded (centeredVertex J S H i j) (monus (num 4*anchor J) one) (num 4) := by
  let A := anchor J
  have h4 : Γ ⊢[PRAAx] le one (num 4*A) := by ipra_pos [QuarticTaylorBudgets.anchor_positive (Γ := Γ) J]
  exact GaussianCoefficientNameBounds.bounded_radius_mono _ _ _ _ _ (by ipra_pos) (by ipra_pos)
    (by ipra_le! with [eq_add_of_le h4, eq_add_of_le (three_le_eight_anchor (Γ := Γ) J)])
    (centered_vertex_three_eighths_gap_extended J S H i j hS hl hr hj hH)

theorem centered_vertex_quarter_gap (J S H i j : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hl : Γ ⊢[PRAAx] le S (two*i))
    (hr : Γ ⊢[PRAAx] le i (num 4*S)) (hj : Γ ⊢[PRAAx] le j (two*(H*S)))
    (hH : Γ ⊢[PRAAx] le H (J+num 8)) : Γ ⊢[PRAAx]
    bounded (centeredVertex J S H i j) (monus (num 4*anchor J) one) (num 4) :=
  centered_vertex_quarter_gap_extended J S H i j hS hl hr hj (by ipra_le!)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalTaylorActiveRadius
