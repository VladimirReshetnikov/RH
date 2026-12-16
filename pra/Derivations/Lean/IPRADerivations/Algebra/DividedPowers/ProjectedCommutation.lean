import IPRADerivations.Algebra.DividedPowers.TranslatedCommutation
import IPRADerivations.Algebra.DividedPowers.TranslatedScalarAction
import IPRADerivations.Algebra.DividedPowers.ScalarActionMap
import IPRADerivations.Algebra.FiniteSeries.EvaluationMap
import IPRADerivations.Algebra.FiniteSeries.PackedMonicProjection
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.DivisorReduction

/-! # Commutation of two actions in the reduction modulo `p`

Reduce the coefficient algebra at precision `p^k` modulo `p` by the
coordinate projection (`full_hom`). The rows of the two compositions of
actions realized on the translated coordinate agree modulo `p`
(`translated_commute`); the projection carries compositions to
compositions (`jet_map_eval`), so the two compositions of the reduced
series agree exactly after multiplication by the unit. For the
multiplication series of two positive integers both reductions are the
multiplication series of the reduced parameter (`scalar_action_map`),
which are fixed by the unit, so the two compositions agree. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.Cleared

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Algebra.FiniteAlgebra (residueRelation residue_relation_lt)
open Primes (prime)
open HeckeColengthResidueSums (scalarVector)
open Coefficients PackedMonicCoefficients
open TableRing (atLength)
open OrdinaryRing
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (base_divides_power)

variable [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  [PackedMonicCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

/-- The reduction modulo `p` of two actions realized on the translated coordinate commute
after multiplication by the unit, in every row `m ≤ d < k`. -/
theorem projected_commute (p k D R S d a r s f g m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] le one d) (hdk : Γ ⊢[PRAAx] lt d k)
    (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) D))
    (hf : Γ ⊢[PRAAx] jetRescale (pw p k) D R S (succ d) r (translatedCoordinate p k D R S d a) ≐
      evalJet (pw p k) D R S d (succ d) (translatedCoordinate p k D R S d a) f)
    (hg : Γ ⊢[PRAAx] jetRescale (pw p k) D R S (succ d) s (translatedCoordinate p k D R S d a) ≐
      evalJet (pw p k) D R S d (succ d) (translatedCoordinate p k D R S d a) g)
    (hm : Γ ⊢[PRAAx] le m d) :
    let q := pw p k
    let U := residueRelation q p D R
    let x := pairT p D
    let red := jetMap projectBody (succ d) x
    let ev := evalJet p D U zero d (succ d)
    let ū := coeffUnit p D U zero
    Γ ⊢[PRAAx] coeffMul p D U zero ū (entry (ev (red f) (red g)) m) ≐
      coeffMul p D U zero ū (entry (ev (red g) (red f)) m) := by
  intro q U x red ev ū
  have hq : Γ ⊢[PRAAx] le two q := prime_power_two p k hp (lt_of_le_of_lt (zero_le d) hdk)
  have hk : Γ ⊢[PRAAx] le one k := lt_of_le_of_lt (zero_le d) hdk
  have hom := full_hom q p D R S zero hq hp.andE₁ (base_divides_power p k hp.andE₁ hk) hD hR
  have hmN : Γ ⊢[PRAAx] lt m (succ d) := Common.lt_succ_of_le hm
  have tc := translated_commute p k D R S d a r s f g m hp hd hdk hD hR hf hg hm
  have side : ∀ A B : PTm n, Γ ⊢[PRAAx] coeffMul p D U zero ū (entry (ev (red A) (red B)) m) ≐
      scalarVector p D one (coeffMul q D R S (coeffUnit q D R S) (entry (evalJet q D R S d (succ d) A B) m)) :=
    fun A B =>
      (mul_pair_congr _ _ _ _ (.eqRefl _) ((entry_congr
        (jet_map_eval projectBody q D R S p D U zero x d (succ d) A B hom).eqSymm (.eqRefl m)).eqTrans
        (jet_map_at projectBody _ _ _ _ hmN))).eqTrans
      ((mul_pair_congr _ _ _ _ hom.andE₂.andE₁.eqSymm (.eqRefl _)).eqTrans
        ((coeff_map_mul projectBody _ _ _ _ _ _ _ _ x _ _ hom).eqSymm.eqTrans (project_body _ _ _)))
  exact (side f g).eqTrans (tc.eqTrans (side g f).eqSymm)

/-- Multiplication by `p` commutes with multiplication by any positive `l` in the reduction
modulo `p`, in every row `m ≤ d < k`. -/
theorem projected_scalar_commute (p k D R S d a l m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] le one d) (hdk : Γ ⊢[PRAAx] lt d k)
    (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) D))
    (hl : Γ ⊢[PRAAx] le one l) (hm : Γ ⊢[PRAAx] le m d) :
    let q := pw p k
    let U := residueRelation q p D R
    let A := inst2 projectBody a (pairT p D)
    let ev := evalJet p D U zero d (succ d)
    let act := scalarAction p D U zero d A
    Γ ⊢[PRAAx] entry (ev (act p) (act l)) m ≐ entry (ev (act l) (act p)) m := by
  intro q U A ev act
  have hq : Γ ⊢[PRAAx] le two q := prime_power_two p k hp (lt_of_le_of_lt (zero_le d) hdk)
  have hk : Γ ⊢[PRAAx] le one k := lt_of_le_of_lt (zero_le d) hdk
  have pos := le_trans Common.one_le_two hp.andE₁
  have hu := residue_relation_lt q p D R pos
  let c : TableContext Γ := ⟨q,D,R,S,d,hq,hD,hR⟩
  let t : TableContext Γ := ⟨p,D,U,zero,d,hp.andE₁,hD,hu⟩
  have hom := full_hom q p D R S zero hq hp.andE₁ (base_divides_power p k hp.andE₁ hk) hD hR
  have hmN : Γ ⊢[PRAAx] lt m (succ d) := Common.lt_succ_of_le hm
  have hf := translated_scalar_action p k D R S d a p hp hq hD hR hd pos
  have hg := translated_scalar_action p k D R S d a l hp hq hD hR hd hl
  have pc := projected_commute p k D R S d a _ _ _ _ m hp hd hdk hD hR hf hg hm
  have mp := scalar_action_map c t projectBody (pairT p D) a p hom
  have ml := scalar_action_map c t projectBody (pairT p D) a l hom
  dsimp only [c,t] at mp ml
  have fixed : ∀ X Y : PTm n,
      (Γ ⊢[PRAAx] jetAct p D U zero (succ d) (coeffUnit p D U zero) Y ≐ Y) →
      (Γ ⊢[PRAAx] coeffMul p D U zero (coeffUnit p D U zero) (entry (ev X Y) m) ≐ entry (ev X Y) m) :=
    fun X Y hY =>
      (jet_act_at _ _ _ _ _ _ _ _ hmN).eqSymm.eqTrans (entry_congr
        ((eval_jet_act _ _ _ _ _ _ _ _ _ hp.andE₁ hD hu).eqSymm.eqTrans
          (eval_jet_congr _ _ _ _ _ _ (.eqRefl _) hY)) (.eqRefl m))
  have fp : Γ ⊢[PRAAx] jetAct p D U zero (succ d) (coeffUnit p D U zero) (act p) ≐ act p :=
    scalar_action_fixed t A p
  have fl : Γ ⊢[PRAAx] jetAct p D U zero (succ d) (coeffUnit p D U zero) (act l) ≐ act l :=
    scalar_action_fixed t A l
  refine (fixed _ _ fl).eqSymm.eqTrans ?_
  refine Prf.eqTrans ?_ (fixed _ _ fp)
  refine (mul_pair_congr _ _ _ _ (.eqRefl _) (entry_congr
    (eval_jet_congr _ _ _ _ _ _ mp.eqSymm ml.eqSymm) (.eqRefl m))).eqTrans ?_
  refine Prf.eqTrans pc ?_
  exact mul_pair_congr _ _ _ _ (.eqRefl _) (entry_congr
    (eval_jet_congr _ _ _ _ _ _ ml mp) (.eqRefl m))

#print axioms projected_commute
#print axioms projected_scalar_commute

end LeanProofs.IPRA.Algebra.DividedPowers.Cleared
