import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.TwoResidueCharacterAxis
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.TwoResidueCharacterRows
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.ThreeRealCharacterPeriod

/-! Read all residues in each literal period for the three nontrivial
moduli with exactly two units. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SmallCharacterPeriods
open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qadd qadd_canonical)
open GaussianRationalSyntheticDivision (qadd_congr)
open GaussianReciprocalHorner (qadd_zero_right)
open GaussianRationalFiniteSum (sum sum_succ sum_index_congr)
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

theorem four : periodLaw 4 3 := by
  intro k Δ M o c K p a b tp tn den ho hd height
  let q : PTm k := num 4
  let B := M*q
  let x := prefixData q o c K p a b tp tn den
  have hq : Δ ⊢[PRAAx] le two q := le_of_eq_add (d := num 2) (by dsimp only [q]; ipra_ring)
  have pos := le_trans Common.one_le_two hq
  have row1 := TwoResidueCharacterRows.identity q o c K p a b tp tn den M B hq ho hd height (by dsimp only [B]; ipra_ring)
  have take1 := (GaussianRationalFiniteSum.sum_succ body B x).eqTrans (qadd_congr (.eqRefl _) row1)
  have div2 := multiple (Γ := Δ) (succ (succ B)) (num 2) (M*num 2+num 1) Common.one_le_two
    (by dsimp only [B,q]; ipra_ring)
  have row2 := TwoResidueCharacterRows.zero_of_factor q (num 2) o c K p a b tp tn den (succ B) pos
    (le_of_eq_add (d := num 0) (by ipra_ring)) ho
    (multiple q (num 2) (num 2) Common.one_le_two (by dsimp only [q]; ipra_ring)) div2
  have take2 := (GaussianRationalFiniteSum.sum_succ body (succ B) x).eqTrans
    ((qadd_congr take1 row2).eqTrans (qadd_zero_right _ (qadd_canonical _ _)))
  have row3 := TwoResidueCharacterRows.second q (num 3) o c K p a b tp tn den M (succ (succ B)) pos
    (le_refl _) hd height (by dsimp only [B]; ipra_ring)
  have take3 := (GaussianRationalFiniteSum.sum_succ body (succ (succ B)) x).eqTrans (qadd_congr take2 row3)
  have div4 := multiple (Γ := Δ) (succ (succ (succ (succ B)))) (num 2) (M*num 2+num 2) Common.one_le_two
    (by dsimp only [B,q]; ipra_ring)
  have row4 := TwoResidueCharacterRows.zero_of_factor q (num 2) o c K p a b tp tn den (succ (succ (succ B))) pos
    (le_of_eq_add (d := num 0) (by ipra_ring)) ho
    (multiple q (num 2) (num 2) Common.one_le_two (by dsimp only [q]; ipra_ring)) div4
  have take4 := (GaussianRationalFiniteSum.sum_succ body (succ (succ (succ B))) x).eqTrans
    ((qadd_congr take3 row4).eqTrans (qadd_zero_right _ (qadd_canonical _ _)))
  exact (sum_index_congr body (m := succ M*q) (l := (succ (succ (succ (succ B))))) (by dsimp only [B,q]; ipra_ring) (.eqRefl x)).eqTrans take4

theorem six : periodLaw 6 5 := by
  intro k Δ M o c K p a b tp tn den ho hd height
  let q : PTm k := num 6
  let B := M*q
  let x := prefixData q o c K p a b tp tn den
  have hq : Δ ⊢[PRAAx] le two q := le_of_eq_add (d := num 4) (by dsimp only [q]; ipra_ring)
  have pos := le_trans Common.one_le_two hq
  have row1 := TwoResidueCharacterRows.identity q o c K p a b tp tn den M B hq ho hd height (by dsimp only [B]; ipra_ring)
  have take1 := (GaussianRationalFiniteSum.sum_succ body B x).eqTrans (qadd_congr (.eqRefl _) row1)
  have div2 := multiple (Γ := Δ) (succ (succ B)) (num 2) (M*num 3+num 1) Common.one_le_two
    (by dsimp only [B,q]; ipra_ring)
  have row2 := TwoResidueCharacterRows.zero_of_factor q (num 2) o c K p a b tp tn den (succ B) pos
    (le_of_eq_add (d := num 0) (by ipra_ring)) ho
    (multiple q (num 2) (num 3) Common.one_le_two (by dsimp only [q]; ipra_ring)) div2
  have take2 := (GaussianRationalFiniteSum.sum_succ body (succ B) x).eqTrans
    ((qadd_congr take1 row2).eqTrans (qadd_zero_right _ (qadd_canonical _ _)))
  have div3 := multiple (Γ := Δ) (succ (succ (succ B))) (num 3) (M*num 2+num 1) (Common.one_le_succ two)
    (by dsimp only [B,q]; ipra_ring)
  have row3 := TwoResidueCharacterRows.zero_of_factor q (num 3) o c K p a b tp tn den (succ (succ B)) pos
    (le_of_eq_add (d := num 1) (by ipra_ring)) ho
    (multiple q (num 3) (num 2) (Common.one_le_succ two) (by dsimp only [q]; ipra_ring)) div3
  have take3 := (GaussianRationalFiniteSum.sum_succ body (succ (succ B)) x).eqTrans
    ((qadd_congr take2 row3).eqTrans (qadd_zero_right _ (qadd_canonical _ _)))
  have div4 := multiple (Γ := Δ) (succ (succ (succ (succ B)))) (num 2) (M*num 3+num 2) Common.one_le_two
    (by dsimp only [B,q]; ipra_ring)
  have row4 := TwoResidueCharacterRows.zero_of_factor q (num 2) o c K p a b tp tn den (succ (succ (succ B))) pos
    (le_of_eq_add (d := num 0) (by ipra_ring)) ho
    (multiple q (num 2) (num 3) Common.one_le_two (by dsimp only [q]; ipra_ring)) div4
  have take4 := (GaussianRationalFiniteSum.sum_succ body (succ (succ (succ B))) x).eqTrans
    ((qadd_congr take3 row4).eqTrans (qadd_zero_right _ (qadd_canonical _ _)))
  have row5 := TwoResidueCharacterRows.second q (num 5) o c K p a b tp tn den M (succ (succ (succ (succ B)))) pos
    (le_refl _) hd height (by dsimp only [B]; ipra_ring)
  have take5 := (GaussianRationalFiniteSum.sum_succ body (succ (succ (succ (succ B)))) x).eqTrans (qadd_congr take4 row5)
  have div6 := multiple (Γ := Δ) (succ (succ (succ (succ (succ (succ B)))))) (num 2) (M*num 3+num 3) Common.one_le_two
    (by dsimp only [B,q]; ipra_ring)
  have row6 := TwoResidueCharacterRows.zero_of_factor q (num 2) o c K p a b tp tn den (succ (succ (succ (succ (succ B))))) pos
    (le_of_eq_add (d := num 0) (by ipra_ring)) ho
    (multiple q (num 2) (num 3) Common.one_le_two (by dsimp only [q]; ipra_ring)) div6
  have take6 := (GaussianRationalFiniteSum.sum_succ body (succ (succ (succ (succ (succ B))))) x).eqTrans
    ((qadd_congr take5 row6).eqTrans (qadd_zero_right _ (qadd_canonical _ _)))
  exact (sum_index_congr body (m := succ M*q) (l := (succ (succ (succ (succ (succ (succ B))))))) (by dsimp only [B,q]; ipra_ring) (.eqRefl x)).eqTrans take6

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SmallCharacterPeriods
