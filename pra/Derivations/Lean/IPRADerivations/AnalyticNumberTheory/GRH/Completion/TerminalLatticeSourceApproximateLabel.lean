import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSourceShared

/-! # Locate a bounded approximate root on the common observation mesh

The product witness selects a solver slot. Inverting the reference
matching reads that very slot in the observed table, so the conversion
of the index consumes no precision.
-/

set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSource

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open private subst_preimage from IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.FiniteInjectionInverse
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalHorner (evaluate)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalProductWitness (selected selected_range selected_distance subst_selected)
open TerminalEulerQuotient (original)
open TerminalGeneratorSeparation (label)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def nearLabel (F m u y D : PTm n) :=
  let Z := points F m (shared F m u)
  label (reference F m) Z m (anchor F m) (selected Z m y one D)

ipra_subst nearLabel [label,subst_preimage,TerminalGeneratorCover.subst_data,subst_selected,
  subst_reference,subst_points,subst_shared,subst_anchor]

theorem shared_covers (F m u : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] le u (shared F m u) := by
  have h : Γ ⊢[PRAAx] le u (budget F m (anchor F m+u)) := by
    refine le_trans (le_add_left u (anchor F m)) (le_trans (le_base_pw hm) ?_)
    unfold budget resolution
    exact le_trans (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right _ (le_add_left _ _)))
      (le_succ_self _)
  exact le_trans h (le_trans (le_add_left _ _) (le_add_right _ _))

theorem observed_near (F m u y H D : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (rank : Γ ⊢[PRAAx] TerminalEulerRank.test F m)
    (hh : Γ ⊢[PRAAx] le one H) (hd : Γ ⊢[PRAAx] le one D)
    (hu : Γ ⊢[PRAAx] le (resolution m H D) u)
    (hy : Γ ⊢[PRAAx] bounded y H one)
    (err : Γ ⊢[PRAAx] bounded (evaluate (original F m) y) one (resolution m H D)) :
    let j := nearLabel F m u y D
    Γ ⊢[PRAAx] lt j m ⋏ distanceBounded y (entry (observed F m u) j) one D := by
  intro j
  let S := shared F m u
  let Z := points F m S
  let s := selected Z m y one D
  have h := small F m H D S y hm hh hd (le_trans hu (shared_covers F m u hm)) hy err
  have p := labels F m S hm rank (le_trans (budget_mono F m _ _ (le_add_right _ u))
    (le_trans (le_add_left _ _) (le_add_right _ _)))
  have r := TerminalGeneratorSeparation.read (reference F m) Z m (anchor F m) s
    p.andE₁ p.andE₂.andE₁ (selected_range _ _ _ _ _ hm hd h)
  have hj : Γ ⊢[PRAAx] lt j m := r.andE₁
  have eq : Γ ⊢[PRAAx] entry (observed F m u) j ≐ entry Z s :=
    (table_at F m S j hj).eqTrans (entry_congr (.eqRefl Z) r.andE₂.andE₁)
  exact .andI hj (distance_congr (.eqRefl _) eq.eqSymm (.eqRefl _) (.eqRefl _)
    (selected_distance _ _ _ _ _ hm hd h))

#print axioms shared_covers
#print axioms observed_near

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSource
