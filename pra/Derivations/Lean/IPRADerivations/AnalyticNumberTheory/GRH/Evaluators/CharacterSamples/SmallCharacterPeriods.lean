import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.TwoResidueCharacterAxis
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.TwoResidueCharacterRows
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.ThreeRealCharacterPeriod
import IPRADerivations.Core.OrderTactics

/-! Read all residues in each literal period for the three nontrivial
moduli with exactly two units. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SmallCharacterPeriods
open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qadd_canonical)
open GaussianRationalSyntheticDivision (qadd_congr)
open GaussianReciprocalHorner (qadd_zero_right)
open GaussianRationalFiniteSum (sum_succ sum_index_congr)
open ChangedLevelPrimePrefix (prefixData)
open CorrectedCharacterWeightedTail (body)
open TwoResidueCharacterAxis (periodLaw)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem three : periodLaw 3 2 :=
  fun M o c K p a b tp tn den ho hd height =>
    ThreeRealCharacterPeriod.block_step M o c K p a b tp tn den ho hd height

private theorem multiple (N d k : PTm n) (hd : Γ ⊢[PRAAx] le one d) (h : Γ ⊢[PRAAx] N ≐ d*k) :
    Γ ⊢[PRAAx] dvd d N :=
  (div_mod_unique_at (Common.pos_of_one_le hd) (h.eqTrans (add_zero _).eqSymm) hd).andE₂

private theorem zero_step (q d o c K p a b tp tn den m u v km kq : PTm n)
    (hpos : Γ ⊢[PRAAx] le one q) (hd : Γ ⊢[PRAAx] le two d) (ho : Γ ⊢[PRAAx] lt o (GeneratedExponentTables.count q))
    (hq : Γ ⊢[PRAAx] q ≐ d*kq) (hm : Γ ⊢[PRAAx] succ m ≐ d*km)
    (prev : Γ ⊢[PRAAx] GaussianRationalFiniteSum.sum body m (prefixData q o c K p a b tp tn den) ≐
      GaussianRationalHorner.qadd u v) :
    Γ ⊢[PRAAx] GaussianRationalFiniteSum.sum body (succ m) (prefixData q o c K p a b tp tn den) ≐
      GaussianRationalHorner.qadd u v := by
  have hd1 : Γ ⊢[PRAAx] le one d := by ipra_le!
  have row := TwoResidueCharacterRows.zero_of_factor q d o c K p a b tp tn den m hpos hd ho
    (multiple q d kq hd1 hq) (multiple (succ m) d km hd1 hm)
  exact (GaussianRationalFiniteSum.sum_succ body m _).eqTrans
    ((qadd_congr prev row).eqTrans (qadd_zero_right _ (qadd_canonical _ _)))

theorem four : periodLaw 4 3 := by
  intro k Δ M o c K p a b tp tn den ho hd height
  have hpos : Δ ⊢[PRAAx] le one (num 4) := by ipra_pos
  have h2 : Δ ⊢[PRAAx] le two (num 2 : PTm k) := by ipra_le!
  have hq2 : Δ ⊢[PRAAx] num 4 ≐ num 2*num 2 := by ipra_ring
  have take1 := (GaussianRationalFiniteSum.sum_succ body (M*num 4) (prefixData (num 4) o c K p a b tp tn den)).eqTrans
    (qadd_congr (.eqRefl _) (TwoResidueCharacterRows.identity (num 4) o c K p a b tp tn den M (M*num 4)
      (by ipra_le!) ho hd height (by ipra_ring)))
  have take2 := zero_step (num 4) (num 2) o c K p a b tp tn den (succ (M*num 4)) _ _ (M*num 2+num 1) (num 2)
    hpos h2 ho hq2 (by ipra_ring) take1
  have take3 := (GaussianRationalFiniteSum.sum_succ body (succ (succ (M*num 4))) _).eqTrans (qadd_congr take2
    (TwoResidueCharacterRows.second (num 4) (num 3) o c K p a b tp tn den M (succ (succ (M*num 4))) hpos
      (by ipra_le!) hd height (by ipra_ring)))
  have take4 := zero_step (num 4) (num 2) o c K p a b tp tn den (succ (succ (succ (M*num 4)))) _ _ (M*num 2+num 2)
    (num 2) hpos h2 ho hq2 (by ipra_ring) take3
  exact (sum_index_congr body (m := succ M*num 4) (l := succ (succ (succ (succ (M*num 4)))))
    (by ipra_ring) (.eqRefl _)).eqTrans take4

theorem six : periodLaw 6 5 := by
  intro k Δ M o c K p a b tp tn den ho hd height
  have hpos : Δ ⊢[PRAAx] le one (num 6) := by ipra_pos
  have h2 : Δ ⊢[PRAAx] le two (num 2 : PTm k) := by ipra_le!
  have h3 : Δ ⊢[PRAAx] le two (num 3 : PTm k) := by ipra_le!
  have hq2 : Δ ⊢[PRAAx] num 6 ≐ num 2*num 3 := by ipra_ring
  have hq3 : Δ ⊢[PRAAx] num 6 ≐ num 3*num 2 := by ipra_ring
  have take1 := (GaussianRationalFiniteSum.sum_succ body (M*num 6) (prefixData (num 6) o c K p a b tp tn den)).eqTrans
    (qadd_congr (.eqRefl _) (TwoResidueCharacterRows.identity (num 6) o c K p a b tp tn den M (M*num 6)
      (by ipra_le!) ho hd height (by ipra_ring)))
  have take2 := zero_step (num 6) (num 2) o c K p a b tp tn den (succ (M*num 6)) _ _ (M*num 3+num 1) (num 3)
    hpos h2 ho hq2 (by ipra_ring) take1
  have take3 := zero_step (num 6) (num 3) o c K p a b tp tn den (succ (succ (M*num 6))) _ _ (M*num 2+num 1)
    (num 2) hpos h3 ho hq3 (by ipra_ring) take2
  have take4 := zero_step (num 6) (num 2) o c K p a b tp tn den (succ (succ (succ (M*num 6)))) _ _
    (M*num 3+num 2) (num 3) hpos h2 ho hq2 (by ipra_ring) take3
  have take5 := (GaussianRationalFiniteSum.sum_succ body (succ (succ (succ (succ (M*num 6))))) _).eqTrans
    (qadd_congr take4 (TwoResidueCharacterRows.second (num 6) (num 5) o c K p a b tp tn den M
      (succ (succ (succ (succ (M*num 6))))) hpos (by ipra_le!) hd height (by ipra_ring)))
  have take6 := zero_step (num 6) (num 2) o c K p a b tp tn den (succ (succ (succ (succ (succ (M*num 6)))))) _ _
    (M*num 3+num 3) (num 3) hpos h2 ho hq2 (by ipra_ring) take5
  exact (sum_index_congr body (m := succ M*num 6) (l := succ (succ (succ (succ (succ (succ (M*num 6)))))))
    (by ipra_ring) (.eqRefl _)).eqTrans take6

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SmallCharacterPeriods
