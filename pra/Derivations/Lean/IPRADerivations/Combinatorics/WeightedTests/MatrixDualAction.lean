import IPRADerivations.Combinatorics.WeightedTests.MatrixDualTransport

/-! # Derive both orbit transports and the adjoint test from the primal data

The relative index must lie in the list. The two tables of original
vectors and their action may differ, as can their values at the origin. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 35000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Slots

open_ipra
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum
  (boundedRange subst_boundedRange range_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {A D E p : PTm 2} {G q d f z u g h j v : PTm n}

def relativeRange (p : PTm 2) (G u : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift G) ⟶ boundedRange p (Syn.shift G) (pairT (var 0) (Syn.shift u)))

ipra_subst relativeRange [Syn.shift_subst,Syn.subst_shift,subst_boundedRange]

theorem relative_in_range (range : Γ ⊢[PRAAx] relativeRange p G u)
    (hg : Γ ⊢[PRAAx] lt g G) (hh : Γ ⊢[PRAAx] lt h G) :
    Γ ⊢[PRAAx] lt (inst2 p h (pairT g u)) G := by
  refine range_at p _ _ _ ?_ hh
  ipra_elim range at g with [hg] using [relativeRange,subst_boundedRange,subst_pairT]

theorem compositions (tr : Γ ⊢[PRAAx] transports p A D G q d f u z)
    (hg : Γ ⊢[PRAAx] lt g G) (hh : Γ ⊢[PRAAx] lt h G) (hj : Γ ⊢[PRAAx] lt j f) :
    Γ ⊢[PRAAx] composes A D q d z g (inst2 p h (pairT g u)) h j ⋏
      composes A D q d z g zero g j := by
  unfold composes
  refine .andI ?_ ?_
  · ipra_enter [hv] with [tr,hg,hh,hj] using [subst_transports,subst_valAt,subst_inst2,subst_pairT,pw]
    exact (transports_at tr hg hh hj hv).andE₁
  · ipra_enter [hv] with [tr,hg,hh,hj] using [subst_transports,subst_valAt,pw]
    exact (transports_at tr hg hh hj hv).andE₂

theorem dual_transports (hq : Γ ⊢[PRAAx] le two q)
    (range : Γ ⊢[PRAAx] relativeRange p G u)
    (unitsA : Γ ⊢[PRAAx] units A G q d f (space q d z))
    (adj : Γ ⊢[PRAAx] adjointOn D E G q d f (space q d z))
    (tr : Γ ⊢[PRAAx] transports p A D G q d f u (space q d z)) :
    Γ ⊢[PRAAx] transports p (dualRows A) E G q d f u (space q d z) := by
  unfold transports transportsRow transportsPair transportsSlot
  ipra_enter [hg,hh,hj,hv] with [hq,range,unitsA,adj,tr] using [subst_transports,
    subst_relativeRange,subst_units,subst_adjointOn,subst_transportAt,subst_space,pw]
  have cmp := compositions tr hg hh hj
  have rel := relative_in_range range hg hh
  have base := le_trans (Common.one_le_succ _) hg
  exact .andI (dual_compose hq unitsA adj hg rel hh hj hv cmp.andE₁)
    (dual_compose (s := zero) hq unitsA adj hg base hg hj hv cmp.andE₂)

theorem computed_transports (hq : Γ ⊢[PRAAx] le two q)
    (range : Γ ⊢[PRAAx] relativeRange p G u)
    (unitsA : Γ ⊢[PRAAx] units A G q d f (space q d z))
    (unitsD : Γ ⊢[PRAAx] units D G q d f (space q d z))
    (tr : Γ ⊢[PRAAx] transports p A D G q d f u (space q d z)) :
    let w := space q d z
    Γ ⊢[PRAAx] transports p (dualRows A) (dualRows D) G q d f u w ⋏
      adjointOn D (dualRows D) G q d f w := by
  have adj := computed_adjoint hq unitsD
  exact .andI (dual_transports hq range unitsA adj tr) adj

#print axioms dual_transports
#print axioms computed_transports

end LeanProofs.IPRA.Combinatorics.WeightedTests.Slots
