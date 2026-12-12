import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quadratic.QuadraticRightBoxGrid

/-!
# Translate a report vertex between Taylor centers

The same rational mesh indices describe the same report point at both
cutoffs. Different Taylor centers change only the real coordinate by
the difference of the two centers.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RightGridVertexTranslation

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (code add normSq normSq_code eval_re_code eval_im_code)
open GaussianRootAlgebra (equal_of_values re_add im_add)
open GaussianRationalHorner (ofGaussian represents scalar_congr canonical_pair canonical_unique qadd
  qadd_canonical qadd_represents ofGaussian_represents represents_congr)
open GaussianRationalMetric (bounded bounded_of_cleared)
open RationalIntegerNormalization (normalize_preserves_value)
open RationalNormalForm (normalize_well_formed)
open QuadraticRightBoxGrid (centeredVertex)
open QuarticTaylorCoefficientProgram (anchor)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" x:max => Groth.ι (IPRA.Q.mk Γ x)

def vertexNumerator (J S H i j : PTm n) : PTm n :=
  code ⟨i, S * anchor J⟩ ⟨j, S * H⟩

private def shiftNumerator (J K S : PTm n) : PTm n :=
  code ⟨S * anchor J, S * anchor K⟩ (ZT.ofNat zero)

/-- The change of center, represented at the actual mesh denominator. -/
def centerShift (J K S : PTm n) : PTm n := ofGaussian (shiftNumerator J K S) S

theorem centered_vertex_represents (J S H i j : PTm n) (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] represents (centeredVertex J S H i j) (vertexNumerator J S H i j) S := by
  refine .andI
    (scalar_congr (fst_pair _ _).eqSymm ?_ (.eqRefl _) (normalize_preserves_value _ _ hS))
    (scalar_congr (snd_pair _ _).eqSymm ?_ (.eqRefl _) (normalize_preserves_value _ _ hS))
  · apply ZT.derive
    rw [vertexNumerator, eval_re_code]
  · apply ZT.derive
    rw [vertexNumerator, eval_im_code]

/-- Adding the real shift to the actual centered code exactly gives the
query code used by the other Taylor center at the same report vertex. -/
theorem centered_vertex_translate (J K S H i j : PTm n) (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] qadd (centeredVertex J S H i j) (centerShift J K S) ≐
      centeredVertex K S H i j := by
  have hsum : Γ ⊢[PRAAx] GaussianRootAlgebra.equal
      (add (vertexNumerator J S H i j) (shiftNumerator J K S)) (vertexNumerator K S H i j) := by
    apply equal_of_values
    · simp only [re_add, vertexNumerator, shiftNumerator, eval_re_code]
      simp only [ZT.toZ]
      ring
    · simp only [im_add, vertexNumerator, shiftNumerator, eval_im_code, ZT.toZ_ofNat]
      ipra_simps
      exact _root_.add_zero _
  exact canonical_unique _ _ _ _ (qadd_canonical _ _)
    (canonical_pair _ _ (normalize_well_formed _ _ hS) (normalize_well_formed _ _ hS)) hS
    (represents_congr (.eqRefl _) hsum (.eqRefl _) (qadd_represents _ _ _ _ _ hS
      (centered_vertex_represents J S H i j hS) (ofGaussian_represents (shiftNumerator J K S) S hS)))
    (centered_vertex_represents K S H i j hS)

/-- On the original report rectangle the centered rational query lies within
the radius used by the literal Taylor coefficient clock. -/
theorem centered_vertex_bounded (J S H i j : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hH : Γ ⊢[PRAAx] le H J)
    (hi : Γ ⊢[PRAAx] le i (num 4*S)) (hj : Γ ⊢[PRAAx] le j (two*H*S)) :
    Γ ⊢[PRAAx] GaussianRationalMetric.bounded (centeredVertex J S H i j) (succ (anchor J)) one := by
  let A := anchor J
  let a := S * A
  let b := S * H
  have hA : Γ ⊢[PRAAx] A ≐ num 1024 * ((J + num 12) * (J + num 12)) :=
    congrMul (pw_numeral 2 10) (Common.pw_two _)
  have hH' : Γ ⊢[PRAAx] le H (J + num 12) := by ipra_le! with [hH]
  have ha : Γ ⊢[PRAAx] le two A := by
    ipra_le! with [hA, (by ipra_pos : Γ ⊢[PRAAx] le one ((J + num 12) * (J + num 12)))]
  have hb : Γ ⊢[PRAAx] le (H * H) A := by ipra_le! with [hA, Common.mul_le_mul hH' hH']
  have xi := mul_le_mul_right i
    (by ipra_le! with [hi, mul_le_mul_left (two * S) ha] using [a] : Γ ⊢[PRAAx] le i (two * a))
  have yj := mul_le_mul_right j (by ipra_le! with [hj] using [b] : Γ ⊢[PRAAx] le j (two * b))
  have numBound : Γ ⊢[PRAAx] le (normSq (vertexNumerator J S H i j)) (a * a + b * b) := by
    have e : 𝔞 (normSq (vertexNumerator J S H i j)) = (𝔞 i - 𝔞 a) ^ 2 + (𝔞 j - 𝔞 b) ^ 2 := by
      rw [ComplexLogarithmRemainder.normSq_eval, vertexNumerator, eval_re_code, eval_im_code]
      rfl
    ipra_le sl xi + sl yj with e
  apply bounded_of_cleared _ _ S _ one hS (le_refl one) (centered_vertex_represents J S H i j hS)
  ipra_le! with [numBound,
    mul_le_mul_right (S * S) (by ipra_le! with [hb] : Γ ⊢[PRAAx] le (A * A + H * H) (succ A * succ A))]
    using [a, b]

/-- At a mesh vertex with real part in `[1/32,4]` and height at most
`J+8`, the actual centered code satisfies the exact radius `A-1/64`. -/
theorem centered_vertex_inner_disk (J S H i j : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hl : Γ ⊢[PRAAx] le S (num 32*i))
    (hr : Γ ⊢[PRAAx] le i (num 4*S)) (hj : Γ ⊢[PRAAx] le j (two*(H*S)))
    (hH : Γ ⊢[PRAAx] le H (J+num 8)) : Γ ⊢[PRAAx]
    bounded (centeredVertex J S H i j) (monus (num 64*anchor J) one) (num 64) := by
  let A := anchor J
  let G := monus (num 64*A) two
  let R := monus (num 64*A) one
  let X := monus (S*A) i
  let Y := S*H
  let Z := code (ZT.ofNat zero) ⟨j,Y⟩
  have ha : Γ ⊢[PRAAx] A ≐ num 1024 * ((J + num 12) * (J + num 12)) :=
    congrMul (pw_numeral 2 10) (Common.pw_two _)
  have hq : Γ ⊢[PRAAx] le (num 4) A := by
    ipra_le! with [ha, (by ipra_pos : Γ ⊢[PRAAx] le one ((J + num 12) * (J + num 12)))]
  have hA : Γ ⊢[PRAAx] le i (S * A) := by ipra_le! with [hr, mul_le_mul_left S hq]
  have hG : Γ ⊢[PRAAx] le two (num 64 * A) := by ipra_le! with [hq]
  have hR : Γ ⊢[PRAAx] le one (num 64 * A) := by ipra_le! with [hG]
  have hX : Γ ⊢[PRAAx] le (num 64 * X) (G * S) := by
    ipra_le! with [hl, eq_add_of_le hA, congrMul (eq_add_of_le hG) (.eqRefl S)] using [X, G]
  have hY : Γ ⊢[PRAAx] le (normSq Z) (Y * Y) := by
    ipra_le 𝔞 j * sl hj using
      simp only [Z, normSq_code, ZT.toZ_ofNat]
      simp only [ZT.toZ]
      dsimp only [Y]
      ipra_simps
      ring
  have hH' : Γ ⊢[PRAAx] le H (J + num 12) := by ipra_le! with [hH]
  have hGrow : Γ ⊢[PRAAx] le (num 4096 * (H * H)) (two * G + one) := by
    ipra_le! with [Common.mul_le_mul hH' hH', ha, hq, eq_add_of_le hG] using [G]
  have hRNext : Γ ⊢[PRAAx] R ≐ G + one := by
    ipra_lc [R, G] natEq (eq_add_of_le hG) - natEq (eq_add_of_le hR)
  have eNorm : Γ ⊢[PRAAx] normSq (vertexNumerator J S H i j) ≐ X * X + normSq Z := by
    have ex := natEq (eq_add_of_le hA)
    apply deriveNat
    ipra_simps
    simp only [vertexNumerator, Z, normSq_code, ZT.toZ_ofNat]
    simp only [ZT.toZ]
    dsimp only [A, X, Y] at ex ⊢
    ipra_simps
    rw [ex]
    ring
  apply bounded_of_cleared _ _ _ _ _ hS (by ipra_pos) (centered_vertex_represents J S H i j hS)
  ipra_rw [eNorm, hRNext]
  ipra_le! with [Common.mul_le_mul hX hX, hY, mul_le_mul_right (S * S) hGrow] using [Y]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RightGridVertexTranslation
