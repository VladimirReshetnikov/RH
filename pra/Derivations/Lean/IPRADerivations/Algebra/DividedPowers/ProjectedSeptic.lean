import IPRADerivations.Algebra.DividedPowers.ProjectedCommutation
import IPRADerivations.Algebra.DividedPowers.SepticInternalTests
import IPRADerivations.Algebra.FiniteSeries.LowestRow
import IPRADerivations.Algebra.FiniteSeries.PrimeSquareVanishing
import IPRADerivations.Algebra.FiniteSeries.RescaleDescent
import IPRADerivations.Algebra.FiniteSeries.MonicUnitAction

/-! # Reducing an action realized on the translated coordinate modulo `p`

Let `g` realize a unit-fixed speed `s` on the translated coordinate `Y`
(`Y(sz) = g(Y)`), at precision `p^k`. Reduce modulo `p` by the coordinate
projection. The reduced series has no constant term (row zero of
`Y(sz) = g(Y)` is `g₀ = 0`), its linear row is the reduced speed (row one
is `p·s = p·g₁`, and `p` cancels below the precision,
`scale_power_cancel`), and it commutes with the reduced multiplication by
`p` in every row (`projected_commute`). This applies to multiplication by
an integer and to the square root of `−7` of `septic_internal_tests_at`. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.Cleared

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Algebra.FiniteAlgebra (residueRelation residue_relation_lt subst_residueRelation)
open Primes (prime)
open HeckeColengthResidueSums (scalarVector)
open Coefficients CoordinateCoefficients PackedMonicCoefficients MonicCoefficients
open TableRing (atLength)
open OrdinaryRing
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_eq_of_entries sequence_congr_bounded)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (base_divides_power)

variable [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  [PackedMonicCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

/-- A projected coefficient is fixed by the unit of the reduced algebra. -/
theorem project_fixed (q p D R A : PTm n) (hp : Γ ⊢[PRAAx] le two p) (hD : Γ ⊢[PRAAx] le one D) :
    let U := residueRelation q p D R
    Γ ⊢[PRAAx] coeffMul p D U zero (coeffUnit p D U zero) (inst2 projectBody A (pairT p D)) ≐
      inst2 projectBody A (pairT p D) := by
  intro U
  have pos := le_trans Common.one_le_two hp
  have hu := residue_relation_lt q p D R pos
  refine (monic_unit_action _ _ _ _ _ hp hD hu).eqTrans ?_
  refine (scalar_right_congr _ _ _ (project_body p D A)).eqTrans ?_
  rw [coordinate_scale]
  exact (shrink_scalar _ _ _ _ pos (le_refl _)).eqTrans (project_body _ _ _).eqSymm

/-- The reduction of a series is fixed by the unit of the reduced algebra. -/
theorem projected_series_fixed (q p D R N g : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] jetAct p D (residueRelation q p D R) zero N
      (coeffUnit p D (residueRelation q p D R) zero) (jetMap projectBody N (pairT p D) g) ≐
      jetMap projectBody N (pairT p D) g := by
  refine sequence_congr_bounded jetActBody (jetMapBody projectBody) _ _ _ ?_
  ipra_enter [hi] with [hp,hD] using [subst_jetActData,subst_jetMap,subst_inst2,subst_coeffMul,
    subst_coeffUnit,subst_residueRelation,subst_pairT]
  ipra_scope i sh Δ shifting [q,p,D,R,N,g]
  refine (jet_act_body _ _ _ _ _ _ _).eqTrans (Prf.eqTrans ?_ (jet_map_body projectBody _ _ _).eqSymm)
  refine (mul_pair_congr _ _ _ _ (.eqRefl _) (jet_map_at projectBody _ _ _ _ hi)).eqTrans ?_
  exact project_fixed q' p' D' R' (entry g' i) hp hD

/-- The reduction of a series realized on the translated coordinate commutes with the reduced
multiplication by `p` in row `m ≤ d < k`. -/
theorem projected_action_rows (p k D R S d a s g m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] le one d) (hdk : Γ ⊢[PRAAx] lt d k)
    (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) D))
    (hg : Γ ⊢[PRAAx] jetRescale (pw p k) D R S (succ d) s (translatedCoordinate p k D R S d a) ≐
      evalJet (pw p k) D R S d (succ d) (translatedCoordinate p k D R S d a) g)
    (hm : Γ ⊢[PRAAx] le m d) :
    let U := residueRelation (pw p k) p D R
    let A := inst2 projectBody a (pairT p D)
    let f := scalarAction p D U zero d A p
    let H := jetMap projectBody (succ d) (pairT p D) g
    Γ ⊢[PRAAx] entry (evalJet p D U zero d (succ d) H f) m ≐
      entry (evalJet p D U zero d (succ d) f H) m := by
  intro U A f H
  let q := pw p k
  have hq : Γ ⊢[PRAAx] le two q := prime_power_two p k hp (lt_of_le_of_lt (zero_le d) hdk)
  have hk : Γ ⊢[PRAAx] le one k := lt_of_le_of_lt (zero_le d) hdk
  have pos := le_trans Common.one_le_two hp.andE₁
  have hu := residue_relation_lt q p D R pos
  let c : TableContext Γ := ⟨q,D,R,S,d,hq,hD,hR⟩
  let t : TableContext Γ := ⟨p,D,U,zero,d,hp.andE₁,hD,hu⟩
  have hom := full_hom q p D R S zero hq hp.andE₁ (base_divides_power p k hp.andE₁ hk) hD hR
  have hmN : Γ ⊢[PRAAx] lt m (succ d) := Common.lt_succ_of_le hm
  have hf := translated_scalar_action p k D R S d a p hp hq hD hR hd pos
  have pc := projected_commute p k D R S d a _ _ _ _ m hp hd hdk hD hR hf hg hm
  have mp := scalar_action_map c t projectBody (pairT p D) a p hom
  dsimp only [c,t] at mp
  have fixed : ∀ X Z : PTm n,
      (Γ ⊢[PRAAx] jetAct p D U zero (succ d) (coeffUnit p D U zero) Z ≐ Z) →
      (Γ ⊢[PRAAx] coeffMul p D U zero (coeffUnit p D U zero)
        (entry (evalJet p D U zero d (succ d) X Z) m) ≐ entry (evalJet p D U zero d (succ d) X Z) m) :=
    fun X Z hZ =>
      (jet_act_at _ _ _ _ _ _ _ _ hmN).eqSymm.eqTrans (entry_congr
        ((eval_jet_act _ _ _ _ _ _ _ _ _ hp.andE₁ hD hu).eqSymm.eqTrans
          (eval_jet_congr _ _ _ _ _ _ (.eqRefl _) hZ)) (.eqRefl m))
  have fp : Γ ⊢[PRAAx] jetAct p D U zero (succ d) (coeffUnit p D U zero) f ≐ f := scalar_action_fixed t A p
  have fH := projected_series_fixed q p D R (succ d) g hp.andE₁ hD
  refine (fixed _ _ fp).eqSymm.eqTrans ?_
  refine Prf.eqTrans ?_ (fixed _ _ fH)
  refine (mul_pair_congr _ _ _ _ (.eqRefl _) (entry_congr
    (eval_jet_congr _ _ _ _ _ _ (.eqRefl _) mp.eqSymm) (.eqRefl m))).eqTrans ?_
  refine pc.eqSymm.eqTrans ?_
  exact mul_pair_congr _ _ _ _ (.eqRefl _) (entry_congr
    (eval_jet_congr _ _ _ _ _ _ mp (.eqRefl _)) (.eqRefl m))

/-- `pred (p^k) ≡ pred p` modulo `p` for `k ≥ 1`. -/
theorem pred_power_rem (p k : PTm n) (hp : Γ ⊢[PRAAx] le two p) (hk : Γ ⊢[PRAAx] le one k) :
    Γ ⊢[PRAAx] rem (pred (pw p k)) p ≐ pred p := by
  have pos := le_trans Common.one_le_two hp
  have hM := Common.pos_of_one_le pos
  let M := pw p (pred k)
  have hM1 : Γ ⊢[PRAAx] le one M := pw_one_le pos (pred k)
  have hMs := Common.pos_of_one_le hM1
  have factor : Γ ⊢[PRAAx] pw p k ≐ p * M :=
    (congrAp2 powF (Common.pos_of_one_le hk) (.eqRefl p)).eqTrans ((pw_succ p (pred k)).eqTrans (mul_comm _ _))
  have expand : Γ ⊢[PRAAx] succ (pred p) * succ (pred M) ≐ succ (pred p + succ (pred p) * pred M) := by
    apply deriveNat; ipra_simps; ring
  have split : Γ ⊢[PRAAx] pred (pw p k) ≐ pred p + p * pred M :=
    (congrPred factor).eqTrans ((congrPred ((congrMul hM hMs).eqTrans expand)).eqTrans
      ((pred_succ _).eqTrans (congrAdd (.eqRefl _) (congrMul hM.eqSymm (.eqRefl _)))))
  have lt : Γ ⊢[PRAAx] lt (pred p) p := Common.pred_lt hM
  exact (congrAp2 remF split (.eqRefl _)).eqTrans
    ((Division.div_mod_add_mul (x := pred p) (k := pred M) hM).andE₂.eqTrans
      (Division.div_mod_of_lt hM lt).andE₂)

set_option maxHeartbeats 4000000 in
/-- The reduction of an action realized on the translated coordinate by a unit-fixed speed `s`:
no constant term, linear row the reduced speed, and commutation with the reduced multiplication by
`p` in every row `m ≤ d < k`. -/
theorem projected_realization (p k D R S d a s g : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] le one d) (hdk : Γ ⊢[PRAAx] lt d k)
    (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) D))
    (fixed : Γ ⊢[PRAAx] coeffMul (pw p k) D R S (coeffUnit (pw p k) D R S) s ≐ s)
    (real : Γ ⊢[PRAAx] jetRescale (pw p k) D R S (succ d) s (translatedCoordinate p k D R S d a) ≐
      evalJet (pw p k) D R S d (succ d) (translatedCoordinate p k D R S d a) g) :
    let U := residueRelation (pw p k) p D R
    let A := inst2 projectBody a (pairT p D)
    let H := jetMap projectBody (succ d) (pairT p D) g
    (Γ ⊢[PRAAx] jetVanish p D (succ d) H one) ∧
      (Γ ⊢[PRAAx] entry H one ≐ inst2 projectBody s (pairT p D)) ∧
      (Γ ⊢[PRAAx] commuteRows p D U zero d (scalarAction p D U zero d A p) H) := by
  intro U A H
  let q := pw p k
  have hk : Γ ⊢[PRAAx] le one k := lt_of_le_of_lt (zero_le d) hdk
  have hq : Γ ⊢[PRAAx] le two q := prime_power_two p k hp hk
  have pos := le_trans Common.one_le_two hp.andE₁
  have qpos := le_trans Common.one_le_two hq
  have hom := full_hom q p D R S zero hq hp.andE₁ (base_divides_power p k hp.andE₁ hk) hD hR
  let x := pairT p D
  let u := coeffUnit q D R S
  let Y := translatedCoordinate p k D R S d a
  have init := translated_coordinate_initial p k D R S d a hp hq hD hR hd
  have mapUnit : Γ ⊢[PRAAx] inst2 projectBody u x ≐ coeffUnit p D U zero := hom.andE₂.andE₁
  have mapUnitRight : ∀ X : PTm n, Γ ⊢[PRAAx] inst2 projectBody (coeffMul q D R S X u) x ≐
      inst2 projectBody X x := fun X =>
    (coeff_map_mul projectBody _ _ _ _ _ _ _ _ x _ _ hom).eqTrans
      ((mul_pair_congr _ _ _ _ (.eqRefl _) mapUnit).eqTrans
        ((coeff_mul_comm _ _ _ _ _ _ pos hD).eqTrans (project_fixed q p D R X hp.andE₁ hD)))
  have h0 : Γ ⊢[PRAAx] lt zero (succ d) := Common.lt_succ_of_le (zero_le d)
  have h1 : Γ ⊢[PRAAx] lt one (succ d) := Common.succ_le_succ hd
  have pow1 : Γ ⊢[PRAAx] coeffPower q D R S s one ≐ s :=
    (coeff_power_succ _ _ _ _ _ _).eqTrans
      ((mul_pair_congr _ _ _ _ (coeff_power_zero _ _ _ _ _) (.eqRefl _)).eqTrans fixed)
  have row0 : Γ ⊢[PRAAx] coeffMul q D R S (entry g zero) u ≐ coeffZero q D :=
    (eval_jet_constant q D R S d Y g qpos init.andE₁).eqSymm.eqTrans
      ((entry_congr real (.eqRefl zero)).eqSymm.eqTrans
        ((jet_rescale_at _ _ _ _ _ _ _ _ h0).eqTrans
          ((mul_pair_congr _ _ _ _ (.eqRefl _)
            (jet_vanish_at _ _ _ _ _ _ init.andE₁ h0 (le_refl _))).eqTrans (empty_product _ _ _ _ _))))
  have lhs1 : Γ ⊢[PRAAx] entry (jetRescale q D R S (succ d) s Y) one ≐ coeffScale q D p s :=
    (jet_rescale_at _ _ _ _ _ _ _ _ h1).eqTrans
      ((mul_pair_congr _ _ _ _ pow1 init.andE₂).eqTrans
        ((coeff_scalar_right _ _ _ _ _ _ _ qpos hD).eqTrans
          (scalar_right_congr _ _ _ ((coeff_mul_comm _ _ _ _ _ _ qpos hD).eqTrans fixed))))
  have rhs1 : Γ ⊢[PRAAx] entry (evalJet q D R S d (succ d) Y g) one ≐
      coeffScale q D p (coeffMul q D R S (entry g one) u) :=
    (eval_low_order_row q D R S d Y g one hq hD hR hd init.andE₁ (le_refl _) h1).eqTrans
      ((mul_pair_congr _ _ _ _ (.eqRefl _) init.andE₂).eqTrans
        ((coeff_scalar_right _ _ _ _ _ _ _ qpos hD).eqTrans
          (scalar_right_congr _ _ _ ((coeff_mul_assoc _ _ _ _ _ _ _ hq hD hR).eqTrans
            (mul_pair_congr _ _ _ _ (.eqRefl _) (unit_square _ _ _ _ hq hD hR))))))
  have row1 := lhs1.eqSymm.eqTrans ((entry_congr real (.eqRefl one)).eqTrans rhs1)
  have pw1 : Γ ⊢[PRAAx] p ≐ pw p one := (pw_one p).eqSymm
  have cancel := scale_power_cancel p k D one s (coeffMul q D R S (entry g one) u) hp
    (lt_of_le_of_lt hd hdk)
    ((scalar_left_congr q D s pw1).eqSymm.eqTrans (row1.eqTrans (scalar_left_congr q D _ pw1)))
  have projs : Γ ⊢[PRAAx] inst2 projectBody (entry g one) x ≐ inst2 projectBody s x :=
    (mapUnitRight _).eqSymm.eqTrans ((project_body _ _ _).eqTrans (cancel.eqSymm.eqTrans
      (project_body _ _ _).eqSymm))
  refine .intro ?_ (.intro ?_ ?_)
  · refine jet_vanish_of_constant _ _ _ _ ?_
    exact (jet_map_at projectBody _ _ _ _ h0).eqTrans ((mapUnitRight _).eqSymm.eqTrans
      ((congrInst2 projectBody row0 (.eqRefl _)).eqTrans hom.andE₁))
  · exact (jet_map_at projectBody _ _ _ _ h1).eqTrans projs
  · dsimp only [U, A, H]
    unfold commuteRows
    ipra_enter [hm] with [hp,hd,hdk,hD,hR,real] using [subst_jetRescale,subst_evalJet,
      subst_translatedCoordinate,subst_scalarAction,subst_jetMap,subst_inst2,subst_residueRelation,
      subst_coeffScalar,LeanProofs.IPRA.Foundations.MasterCertificate.subst_entry,pw,Fermat.subst_prime]
    exact projected_action_rows _ _ _ _ _ _ _ _ _ _ hp hd hdk hD hR real hm

#print axioms project_fixed
#print axioms projected_series_fixed
#print axioms projected_action_rows
#print axioms pred_power_rem
#print axioms projected_realization

end LeanProofs.IPRA.Algebra.DividedPowers.Cleared
