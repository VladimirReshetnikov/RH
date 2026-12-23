import IPRADerivations.Algebra.FiniteSeries.TranslatedParameterMap
import IPRADerivations.Algebra.FiniteSeries.TranslatedSquarePreimage
import IPRADerivations.Algebra.FiniteSeries.WordTowerSquare
import IPRADerivations.Algebra.FiniteSeries.TowerSourcePacket
import IPRADerivations.Algebra.FiniteSeries.MonicVariables
import IPRADerivations.Algebra.FiniteSeries.MonicUnitAction
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.Halving

/-! # Mapping the translated parameter to a word tower

A nonsquare in the base field has a square root in the even-degree
extension. Lift it first to the tower, then adjust its square by X.
Evaluation at the adjusted root carries Y² + δ to X. -/

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.Algebra.FiniteSeries.WordPacket

open_ipra
open Coefficients
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (basis subst_basis)
open LeanProofs.IPRA.Algebra.PolynomialWords (noRoot)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (halfUnit subst_halfUnit twice_half_mod)
open MonicCoefficients (translatedRelation translatedParameter translated_parameter_map monic_same_unit)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def translatedTowerData (p k a f N D S u δ : PTm n) :=
  let q := pw p k
  let F := D*a
  let U := coeffScale q F u (coeffUnit q F zero zero)
  let R := towerPacket p k a f N D U
  let X := packedEval q F R S (basis q F one) (succ a) (monicWordSeq p a f N)
  let b := towerImage p k a f N D R S (squareAt p a f zero zero δ k)
  let t := towerImage p k a f N D R S (squareInvAt p a f zero zero δ k)
  packedEvalData q F R S (translatedPreimage p k F R S X D δ (halfUnit p) b t) (two*D)

omit [Coefficients] in
ipra_subst translatedTowerData [pw,subst_coeffScale,subst_coeffUnit,subst_towerPacket,subst_packedEval,
  subst_basis,subst_monicWordSeq,subst_towerImage,subst_squareAt,subst_squareInvAt,
  subst_packedEvalData,subst_translatedPreimage,subst_halfUnit,two]

variable [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients] [PackedMonicCoefficients]
  {p k a f N D V δ : PTm n}

theorem translated_tower_map (S T u : PTm n)
    (h : Γ ⊢[PRAAx] WordField.valid p a f) (hk : Γ ⊢[PRAAx] le one k)
    (odd : Γ ⊢[PRAAx] rem p two ≐ one) (even : Γ ⊢[PRAAx] dvd two a)
    (miss : Γ ⊢[PRAAx] noRoot p δ)
    (hD : Γ ⊢[PRAAx] le one D) (size : Γ ⊢[PRAAx] lt (succ (D*a)) N)
    (inv :
      let q := pw p k
      let F := D*a
      let U := coeffScale q F u (coeffUnit q F zero zero)
      let R := towerPacket p k a f N D U
      Γ ⊢[PRAAx] coeffMul q F R S U V ≐ coeffUnit q F R S) :
    let q := pw p k
    let F := D*a
    let U := coeffScale q F u (coeffUnit q F zero zero)
    let R := towerPacket p k a f N D U
    let X := packedEval q F R S (basis q F one) (succ a) (monicWordSeq p a f N)
    let z := translatedTowerData p k a f N D S u δ
    Γ ⊢[PRAAx] coeffHom packedEvalBody q (two*D) (translatedRelation q p D u δ) T q F R S z ⋏
      inst2 packedEvalBody (translatedParameter q p D T u δ) z ≐ X := by
  intro q F U R X z
  let : UnitalCoefficients := ⟨MonicCoefficients.monic_unit_action⟩
  let A := monicWordSeq p a f N
  let b := towerImage p k a f N D R S (squareAt p a f zero zero δ k)
  let t := towerImage p k a f N D R S (squareInvAt p a f zero zero δ k)
  have hp := WordField.base h
  have hq := le_trans hp (le_base_pw hk)
  have pos := le_trans Common.one_le_two hq
  have ha := dvd_le_of_pos even (Common.pos_of_one_le h.andE₂.andE₁)
  have big := le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right a hD)
  have haN := lt_of_le_of_lt (le_trans big (le_succ_self _)) size
  have hF := le_trans ha big
  have dim := le_trans Common.one_le_two hF
  have data := tower_parameter_power_monic p k F N A D a S U hq hF (.eqRefl _) size haN
    ((rem_of_eq (monic_word_seq_top p a f N haN)).eqTrans
      (Division.div_mod_of_lt (Common.pos_of_one_le pos) hq).andE₂)
    (monic_word_seq_high_dvd p a f N q)
  have hR := data.andE₁
  have pow := data.andE₂
  have hX := monic_eval_reduced q F R S (basis q F one) (succ a) A pos
  have sq := tower_square (U := U) (V := V) S h hk odd even miss hD size inv
  have half := (twice_half_mod p (WordField.pos h) odd).eqTrans
    (Division.div_mod_of_lt (Common.pos_of_one_le (WordField.pos h)) hp).andE₂
  have lift := translated_preimage p k F R S X D U V δ (halfUnit p) b t hp hq dim hR hD hX pow
    inv half sq.andE₁ sq.andE₂.andE₂.andE₁ sq.andE₂.andE₂.andE₂.andE₁
  exact translated_parameter_map q p D T u δ F R S _ X hq hD dim hR lift.andE₁ lift.andE₂
    (pow.eqTrans (scalar_right_congr q F p (scalar_right_congr q F u (monic_same_unit q F R S hq dim hR))))

#print axioms subst_translatedTowerData
#print axioms translated_tower_map

end LeanProofs.IPRA.Algebra.FiniteSeries.WordPacket
