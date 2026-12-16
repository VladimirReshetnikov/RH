import IPRADerivations.Algebra.DividedPowers.CubicRestriction
import IPRADerivations.Algebra.DividedPowers.ScalarActionMap

/-! # Iterated point addition at two truncation lengths -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 7800

namespace LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open TableRing (atLength)
open Coefficients

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}
  (c : TableContext Γ)

theorem restrict_point_step (a i X Y Z W A B C D : PTm n)
    (hi : Γ ⊢[PRAAx] le i c.N) (pos : Γ ⊢[PRAAx] le one i)
    (hx : Γ ⊢[PRAAx] entry X zero ≐ coeffZero c.q c.F)
    (ha : Γ ⊢[PRAAx] entry A zero ≐ coeffZero c.q c.F)
    (ex : ofJet (atLength c i) X = ofJet (atLength c i) A)
    (ey : ofJet (atLength c i) Y = ofJet (atLength c i) B)
    (ez : ofJet (atLength c i) Z = ofJet (atLength c i) C)
    (ew : ofJet (atLength c i) W = ofJet (atLength c i) D) :
    let t := atLength c i
    Γ ⊢[PRAAx] reduceTable t (addX c.q c.F c.R c.S c.N a X Y Z W) ≐
      reduceTable t (addX c.q c.F c.R c.S i a A B C D) ⋏
      reduceTable t (addY c.q c.F c.R c.S c.N a X Y Z W) ≐
      reduceTable t (addY c.q c.F c.R c.S i a A B C D) := by
  intro t
  have pair := map_point_addition c t (restrictJet c i hi) a a X Y Z W A B C D
    (le_trans pos hi) pos hx ha (restrict_constant c i hi a) ex ey ez ew
  exact .andI ((of_jet_eq t).mp pair.1) ((of_jet_eq t).mp pair.2)

theorem point_restrict (a i X Y A B j : PTm n)
    (hi : Γ ⊢[PRAAx] le i c.N) (pos : Γ ⊢[PRAAx] le one i)
    (hx : Γ ⊢[PRAAx] entry X zero ≐ coeffZero c.q c.F)
    (ha : Γ ⊢[PRAAx] entry A zero ≐ coeffZero c.q c.F)
    (ex : ofJet (atLength c i) X = ofJet (atLength c i) A)
    (ey : ofJet (atLength c i) Y = ofJet (atLength c i) B) :
    let t := atLength c i
    let P := pointIteration c.q c.F c.R c.S c.N a X Y j
    let Q := pointIteration c.q c.F c.R c.S i a A B j
    Γ ⊢[PRAAx] reduceTable t (fstT P) ≐ reduceTable t (fstT Q) ⋏
      reduceTable t (sndT P) ≐ reduceTable t (sndT Q) := by
  have tx := (of_jet_eq _).mp ex
  have ty := (of_jet_eq _).mp ey
  dsimp only [reduceTable,atLength] at tx ty ⊢
  ipra_induct j using [subst_jetAct,subst_coeffUnit,subst_pointIteration]
  · ipra_rw [point_iteration_zero,point_iteration_zero,fst_pair,fst_pair,snd_pair,snd_pair] using [subst_jetAct]
    exact .andI tx ty
  · ipra_step [ih] with [hi,pos,hx,ha,tx,ty] using
      [subst_pointIteration,subst_jetAct,subst_coeffUnit,subst_entry,subst_coeffZero]
    ipra_rw [point_iteration_succ,point_iteration_succ] using [subst_jetAct]
    unfold addPair
    ipra_rw [fst_pair,fst_pair,snd_pair,snd_pair] using [subst_jetAct]
    exact restrict_point_step (withIndex c _) (Syn.shift a) (Syn.shift i) _ _ _ _ _ _ _ _ hi pos hx ha
      ((of_jet_eq _).mpr tx) ((of_jet_eq _).mpr ty) ((of_jet_eq _).mpr ih.andE₁) ((of_jet_eq _).mpr ih.andE₂)

theorem scalar_action_restrict (a m e : PTm n) (he : Γ ⊢[PRAAx] le e c.N) :
    let t := atLength c (succ e)
    ofJet t (scalarAction c.q c.F c.R c.S c.N a m) =
      ofJet t (scalarAction c.q c.F c.R c.S e a m) := by
  intro t
  have pos := table_modulus_pos c
  have hi := Common.lt_succ_of_le he
  let s := atLength c (succ c.N)
  have pair := point_restrict s a (succ e) _ _ _ _ (pred m) hi (Common.lt_succ_of_le (zero_le e))
    (cubic_iteration_initial _ _ _ _ _ _ _ pos) (cubic_iteration_initial _ _ _ _ _ _ _ pos)
    (cubic_restrict c a e he) (restrict_indeterminate s (succ e) hi)
  exact (of_jet_eq t).mpr pair.andE₂

#print axioms scalar_action_restrict

end LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing
