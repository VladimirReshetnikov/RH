import IPRADerivations.Combinatorics.WeightedTests.SpreadLinkEnergy
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPositiveDomination
import IPRADerivations.Analysis.LinearAlgebra.DifferenceTensor.SpreadRamifiedUnit

/-! The Gaussian table in the link estimate is the integer pair
read off the panel itself. Its row sum of squares is exactly the
positive-type coefficient, with no additional scale factor. -/

set_option autoImplicit false
set_option maxHeartbeats 390000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadLinkEnergy

open_ipra
open LeanProofs.IPRA.Analysis.ComplexLogarithmRemainder (normSq subst_normSq subst_code)
open SpreadGramEntries (Coordinates)
open SpreadGramCovariance (data subst_data)
open LeanProofs.IPRA.Analysis.SpreadRamifiedTensor (subst_val)
open SpreadGreedyStack (target subst_target)
open SpreadTranslatedTable (index subst_index packed reference_at numerator_at)
open SpreadPositiveWeight (entries entries_at regroup)
open SpreadResidueCount (total restrict restrict_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

ipra_subst packed

def term (C : Coordinates) (G L d s y t : PTm n) :=
  packed C (index G d zero (rem t d) s (quo t d)) (data G d L (pairT zero y))

ipra_subst term

def panel (C : Coordinates) : PTm 2 :=
  let x := var 1
  let y := sndT (sndT x)
  term C (succ (fstT y)) (target y) (fstT x) (fstT (sndT x)) y (var 0)

theorem table_at (C : Coordinates) (G L d s y t : PTm n)
    (hG : Γ ⊢[PRAAx] succ (fstT y) ≐ G)
    (hL : Γ ⊢[PRAAx] target y ≐ L) :
    Γ ⊢[PRAAx] inst2 (panel C) t (pairT d (pairT s y)) ≐ term C G L d s y t := by
  ipra_eval [panel,subst_term,subst_target]
  ipra_rw [hG,hL] using [subst_term,subst_target]

theorem norm_at (C : Coordinates) (G L d s y t : PTm n)
    (hG : Γ ⊢[PRAAx] succ (fstT y) ≐ G)
    (hL : Γ ⊢[PRAAx] target y ≐ L)
    (hd : Γ ⊢[PRAAx] fstT (sndT y) ≐ d) :
    Γ ⊢[PRAAx] inst2 (normSq (panel C)) t (pairT d (pairT s y)) ≐
      inst2 (SpreadPositiveWeight.body C) t (pairT d (pairT s y)) := by
  have e := (BlockSum.flat_at (entries C) t d (pairT s y)).eqTrans
    ((entries_at C G d y hG hd s _ _).eqTrans
      ((reference_at C G L d _ s _ y hG hL hd).eqTrans (numerator_at _ _ _)))
  refine Prf.eqTrans ?_ e.eqSymm
  change Γ ⊢[PRAAx] Syn.subst ![t,pairT d (pairT s y)] (normSq (panel C)) ≐ normSq (term C G L d s y t)
  rw [subst_normSq]
  change Γ ⊢[PRAAx] normSq (inst2 (panel C) t (pairT d (pairT s y))) ≐ _
  ipra_rw [table_at _ _ _ _ _ _ _ hG hL] using [subst_normSq,subst_term]

theorem coefficient_eq (C : Coordinates) (s y : PTm n)
    (hd : Γ ⊢[PRAAx] le one (fstT (sndT y))) :
    Γ ⊢[PRAAx] inst2 (coefficient (panel C)) s y ≐ inst2 (SpreadPositiveWeight.coefficient C) s y := by
  rw [read]
  refine Prf.eqTrans ?_ (regroup C (succ (fstT y)) _ y (.eqRefl _) (.eqRefl _) s hd)
  unfold row
  apply sum_congr_bounded
  ipra_enter [_hi]
  exact norm_at C _ _ _ _ _ _ (.eqRefl _) (.eqRefl _) (.eqRefl _)

theorem panel_energy (C : Coordinates) (f h : PTm 2) (G y z u : PTm n)
    (hd : Γ ⊢[PRAAx] le one (fstT (sndT y))) :
    Γ ⊢[PRAAx] energy (panel C) f h G y z u ≐
      total (restrict (SpreadPositiveWeight.coefficient C) f) h G (pairT y z) u := by
  unfold energy total
  ipra_sum_lin on G [_hs] with [hd]
  ipra_rw [restrict_at _ h _ _ _,restrict_at _ h _ _ _,restrict_at _ f _ _ _,restrict_at _ f _ _ _,
    coefficient_eq C _ _ hd]

#print axioms panel_energy

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadLinkEnergy
