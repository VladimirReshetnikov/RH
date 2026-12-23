import IPRADerivations.Algebra.FiniteSeries.WordTowerFrame
import IPRADerivations.Algebra.FiniteSeries.WordSquareLift

/-! # A quadratic unit in the same tower as the lifted Fourier matrix

The unramified square root and its inverse use the same embedding as
the Fourier root. Reading the image back in the residue field recovers
the chosen square root, fixing the sign. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.Algebra.FiniteSeries.WordPacket

open_ipra
open Coefficients
open LeanProofs.IPRA.Algebra.PolynomialWords (noRoot)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (halfUnit)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def towerImage (p k a f N D R S z : PTm n) :=
  packedEval (pw p k) (D*a) R S (towerGenerator p k a f N D R S) a z

omit [Coefficients] in
ipra_subst towerImage [subst_packedEval,subst_towerGenerator,pw]

variable [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients] [PackedMonicCoefficients]
  {p k a f N D U V δ : PTm n}

theorem tower_square (S : PTm n)
    (h : Γ ⊢[PRAAx] WordField.valid p a f) (hk : Γ ⊢[PRAAx] le one k)
    (odd : Γ ⊢[PRAAx] rem p two ≐ one) (even : Γ ⊢[PRAAx] dvd two a)
    (miss : Γ ⊢[PRAAx] noRoot p δ)
    (hD : Γ ⊢[PRAAx] le one D) (size : Γ ⊢[PRAAx] lt (succ (D*a)) N)
    (inv :
      let q := pw p k
      let F := D*a
      let R := towerPacket p k a f N D U
      Γ ⊢[PRAAx] coeffMul q F R S U V ≐ coeffUnit q F R S) :
    let q := pw p k
    let F := D*a
    let R := towerPacket p k a f N D U
    let b := towerImage p k a f N D R S (squareAt p a f zero zero δ k)
    let t := towerImage p k a f N D R S (squareInvAt p a f zero zero δ k)
    Γ ⊢[PRAAx] coeffScale q F one b ≐ b ⋏ coeffScale q F one t ≐ t ⋏
      coeffMul q F R S b b ≐ coeffNeg q F (coeffScale q F δ (coeffUnit q F R S)) ⋏
      coeffMul q F R S b t ≐ coeffUnit q F R S ⋏
      inst2 (composeBody projectBody packedEvalBody) b (projectionData p F a f zero) ≐
        coeffScale p a one (fieldSquare p a f f zero δ) := by
  intro q F R b t
  let A := monicWordSeq p a f N
  have hp := WordField.base h
  have ha := dvd_le_of_pos even (Common.pos_of_one_le h.andE₂.andE₁)
  have big := le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right a hD)
  have haN := lt_of_le_of_lt (le_trans big (le_succ_self _)) size
  have hf := h.andE₂.andE₂.andE₁
  have unit := monic_word_seq_generator_relation_one p a f N hp ha haN hf
  have low := monic_word_seq_generator_relation p a f N (WordField.pos h) haN hf
  have high := monic_word_seq_residue_relation p (pw p k) a f N (WordField.pos h) (le_base_pw hk) haN
  have seed := field_square zero h (.eqRefl f) odd even miss
  have lift := tower_square_root_embed p k F N A D (monus D one) a S zero zero U V zero
    (derivativeInverse p a f) δ (halfUnit p) (fieldSquare p a f f zero δ)
    (fieldSquareInv p a f f zero δ) hp hk (le_trans ha big) (.eqRefl _) size ha
    (eq_add_of_le hD).eqSymm haN (monic_word_seq_top p a f N haN)
    (monic_word_seq_high_dvd p a f N q) inv
    (by
      dsimp only [A]
      ipra_rw [unit] using [subst_coeffMul,subst_packedDeriv,subst_packedEval,subst_coeffUnit]
      exact monic_word_seq_derivative_inverse zero h ha haN) seed.andE₁
    (by
      ipra_rw [low] using [subst_coeffMul]
      exact seed.andE₂.andE₁)
    (by
      dsimp only [A]
      ipra_rw [low] using [subst_coeffMul,subst_coeffUnit]
      exact seed.andE₂.andE₂)
  dsimp only at lift
  ipra_rw [unit] at lift using [subst_inst2,subst_pairT,subst_packedEvalData]
  dsimp only [b,t,q,squareAt,squareInvAt]
  ipra_rw [← high] using [subst_coeffScale,subst_coeffMul,subst_inst2,subst_towerImage,
    subst_liftedWordSquare,subst_liftedWordSquareInv]
  exact lift

#print axioms tower_square

end LeanProofs.IPRA.Algebra.FiniteSeries.WordPacket
