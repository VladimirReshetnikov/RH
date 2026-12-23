import IPRADerivations.Algebra.FiniteSeries.FourierRankObstruction
import IPRADerivations.Algebra.FiniteSeries.TowerLosslessRead
import IPRADerivations.Algebra.FiniteSeries.TowerRetractMap

/-! # Linear coordinate functionals on a monic tower

Select coordinate i of the j-th E-valued digit. At the top slot, first
multiplying by X^(D−1) recovers the chosen coordinate of the base retraction
without a change of modulus. -/

set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 11000

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients CoordinateCoefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis
  (basis subst_basis generatorRelation subst_generatorRelation)
open LeanProofs.IPRA.Algebra.PolynomialWords (weightedRoot subst_weightedRoot)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (scalar_vector_at)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueAdd (sum_vector_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def towerSlotData (q F R S Y X C N A D a S₂ U0 p k j i : PTm n) :=
  pairT (towerRetractData q F R S Y X C N A D a S₂ U0 p k) (pairT j i)
ipra_subst towerSlotData [subst_towerRetractData,subst_pairT]

private def slotHighTerms (q N a A : PTm n) : Fm PTm n :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (Syn.shift a) (var 0) ⟶
    dvd (Syn.shift q) (entry (Syn.shift A) (var 0)))
ipra_subst slotHighTerms [subst_lt,dvd,subst_ap2,subst_entry,Syn.subst_shift,Syn.shift_subst]

variable [Coefficients]

/-- The same tower packet as for the base retraction, with two extra indices. -/
def towerSlotBody : PTm 2 :=
  let z := fstT (var 1)
  let b₁ := fstT (fstT z)
  let b₂ := sndT (fstT z)
  let b₃ := fstT (sndT z)
  let b₄ := sndT (sndT z)
  let digits := towerEDigits (fstT (fstT b₁)) (sndT (fstT b₁)) (fstT (sndT b₁)) (sndT (sndT b₁))
    (fstT (fstT b₂)) (sndT (fstT b₂)) (fstT (sndT b₂)) (sndT (sndT b₂))
    (fstT (fstT b₃)) (sndT (fstT b₃)) (fstT (sndT b₃)) (sndT (sndT b₃))
    (fstT (fstT b₄)) (sndT (fstT b₄)) (var 0) (sndT b₄)
  entry (entry digits (fstT (sndT (var 1)))) (sndT (sndT (var 1)))

theorem tower_slot_body_at (q F R S Y X C N A D a S₂ U0 p k j i Z : PTm n) :
    Γ ⊢[PRAAx] inst2 towerSlotBody Z (towerSlotData q F R S Y X C N A D a S₂ U0 p k j i) ≐
      entry (entry (towerEDigits q F R S Y X C N A D a S₂ U0 p Z k) j) i := by
  ipra_eval [towerSlotBody,towerSlotData,towerRetractData,subst_entry,subst_towerEDigits]

variable [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients] [PackedMonicCoefficients]

/-- Each scalar coordinate of each tower digit is linear over the full modulus. -/
theorem tower_slot_linear (p k F N A D a R S S₂ T U0 Y X W C j i : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hk : Γ ⊢[PRAAx] le one k)
    (hF : Γ ⊢[PRAAx] le two F) (hD : Γ ⊢[PRAAx] le one D) (ha : Γ ⊢[PRAAx] le one a)
    (hFD : Γ ⊢[PRAAx] D * a ≐ F) (size : Γ ⊢[PRAAx] lt (succ F) N) (haN : Γ ⊢[PRAAx] lt a N)
    (lead : Γ ⊢[PRAAx] rem (entry A a) (pw p k) ≐ one)
    (high : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (Syn.shift a) (var 0) ⟶
      dvd (Syn.shift (pw p k)) (entry (Syn.shift A) (var 0))))
    (hG : Γ ⊢[PRAAx] polyMonic (pw p k) two (weightedRoot (pw p k) zero zero) S₂ N
      (scalarImage (pw p k) two N A) a)
    (hR : Γ ⊢[PRAAx] R ≐ generatorRelation (pw p k) F
      (substitutionVector (pw p k) F N A D (coeffScale (pw p k) F p U0)))
    (hX : Γ ⊢[PRAAx] X ≐ packedEval (pw p k) F R S (basis (pw p k) F one) (succ a) A)
    (hY : Γ ⊢[PRAAx] Y ≐ basis (pw p k) F one)
    (hW : Γ ⊢[PRAAx] W ≐ coeffAdd (pw p k) F (basis (pw p k) F one) (coeffMul (pw p k) F R S X C))
    (root : Γ ⊢[PRAAx] coeffPower (pw p k) F R S X D ≐ coeffScale (pw p k) F p U0)
    (hj : Γ ⊢[PRAAx] lt j D) (hi : Γ ⊢[PRAAx] lt i a) :
    Γ ⊢[PRAAx] linearFunctionalModP towerSlotBody (pw p k) F
      (towerSlotData (pw p k) F R S Y X C N A D a S₂ U0 p k j i) := by
  have hq := pw_one_le (le_trans Common.one_le_two hp) k
  have tail : Γ ⊢[PRAAx] slotHighTerms (pw p k) N a A := high
  unfold linearFunctionalModP
  refine .andI ?_ (.andI ?_ ?_)
  · have z := tower_e_digits_scale p k F N A D a R S S₂ T U0 Y X W C zero zero
      hp hk hF hD ha hFD size haN lead high hG hR hX hY hW root
    ipra_specialize z at j as slot with [hj] using [subst_entry]
    have row := slot.eqTrans (jet_scale_at _ _ _ _ _ _ hj)
    ipra_rw [← coeff_scale_zero (pw p k) F zero hq,tower_slot_body_at] using [subst_inst2]
    refine (entry_congr row (.eqRefl _)).eqTrans ?_
    rw [coordinate_scale]
    exact (scalar_vector_at _ _ _ _ _ hi).eqTrans
      ((congrAp2 remF (zero_mul _) (.eqRefl _)).eqTrans (rem_zero _))
  all_goals
    ipra_enter with [hp,hk,hF,hD,ha,hFD,size,haN,lead,tail,hG,hR,hX,hY,hW,root,hj,hi,hq]
      using [subst_slotHighTerms,subst_towerSlotData,subst_inst2,subst_entry,subst_polyMonic,
        subst_weightedRoot,subst_scalarImage,subst_generatorRelation,subst_substitutionVector,
        subst_basis,subst_packedEval,subst_coeffMul,subst_coeffAdd,subst_coeffPower,subst_coeffScale,pw,rem]
    refine (congrAp2 remF ?_ (.eqRefl _)).eqTrans (Division.rem_idempotent (Common.pos_of_one_le hq))
  · have add := tower_e_digits_add _ _ _ _ _ _ _ _ _ _ (Syn.shift (Syn.shift T)) _ _ _ _ _ (var 1) (var 0)
      hp hk hF hD ha hFD size haN lead tail hG hR hX hY hW root
    ipra_specialize add at (Syn.shift (Syn.shift j)) as slot with [hj] using [subst_entry]
    have row := slot.eqTrans (jet_add_at _ _ _ _ _ _ hj)
    ipra_rw [tower_slot_body_at,tower_slot_body_at,tower_slot_body_at] using [rem]
    refine (entry_congr row (.eqRefl _)).eqTrans ?_
    rw [coordinate_add]
    exact sum_vector_at _ _ _ _ _ hi
  · have sc := tower_e_digits_scale _ _ _ _ _ _ _ _ _ _ (Syn.shift (Syn.shift T)) _ _ _ _ _ (var 1) (var 0)
      hp hk hF hD ha hFD size haN lead tail hG hR hX hY hW root
    ipra_specialize sc at (Syn.shift (Syn.shift j)) as slot with [hj] using [subst_entry]
    have row := slot.eqTrans (jet_scale_at _ _ _ _ _ _ hj)
    ipra_rw [tower_slot_body_at,tower_slot_body_at] using [rem]
    refine (entry_congr row (.eqRefl _)).eqTrans ?_
    rw [coordinate_scale]
    exact scalar_vector_at _ _ _ _ _ hi

/-- Reading after the shift is exact, even before reducing the output modulo q. -/
theorem tower_slot_retract (p k F N A D a R S R0 S0 S₂ T U0 uE Y X W C Z i : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hk : Γ ⊢[PRAAx] le one k)
    (hF : Γ ⊢[PRAAx] le two F) (hD : Γ ⊢[PRAAx] le one D) (ha : Γ ⊢[PRAAx] le one a)
    (hFD : Γ ⊢[PRAAx] D * a ≐ F) (size : Γ ⊢[PRAAx] lt (succ F) N) (haN : Γ ⊢[PRAAx] lt a N)
    (lead : Γ ⊢[PRAAx] rem (entry A a) (pw p k) ≐ one)
    (high : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (Syn.shift a) (var 0) ⟶
      dvd (Syn.shift (pw p k)) (entry (Syn.shift A) (var 0))))
    (hG : Γ ⊢[PRAAx] polyMonic (pw p k) two (weightedRoot (pw p k) zero zero) S₂ N
      (scalarImage (pw p k) two N A) a)
    (hR : Γ ⊢[PRAAx] R ≐ generatorRelation (pw p k) F
      (substitutionVector (pw p k) F N A D (coeffScale (pw p k) F p U0)))
    (hX : Γ ⊢[PRAAx] X ≐ packedEval (pw p k) F R S (basis (pw p k) F one) (succ a) A)
    (hY : Γ ⊢[PRAAx] Y ≐ basis (pw p k) F one)
    (hW : Γ ⊢[PRAAx] W ≐ coeffAdd (pw p k) F (basis (pw p k) F one) (coeffMul (pw p k) F R S X C))
    (root : Γ ⊢[PRAAx] coeffPower (pw p k) F R S X D ≐ coeffScale (pw p k) F p U0)
    (hom : Γ ⊢[PRAAx] coeffHom packedEvalBody (pw p k) a R0 S0 (pw p k) F R S
      (packedEvalData (pw p k) F R S W a))
    (huE : Γ ⊢[PRAAx] packedEval (pw p k) F R S W a uE ≐ U0) :
    let q := pw p k
    Γ ⊢[PRAAx] inst2 towerSlotBody (coeffMul q F R S (coeffPower q F R S X (pred D)) Z)
      (towerSlotData q F R S Y X C N A D a S₂ U0 p k (pred D) i) ≐
      entry (towerBaseRetract q F R S Y X C N A D a S₂ U0 p Z k) i := by
  intro q
  have top := tower_lossless_top_slot p k F N A D a R S R0 S0 S₂ T U0 uE Y X W C Z
    hp hk hF hD ha hFD size haN lead high hG hR hX hY hW root hom huE
  exact (tower_slot_body_at q F R S Y X C N A D a S₂ U0 p k (pred D) i _).eqTrans
    (entry_congr top.andE₁ (.eqRefl i))

#print axioms tower_slot_body_at
#print axioms tower_slot_linear
#print axioms tower_slot_retract

end LeanProofs.IPRA.Algebra.FiniteSeries
