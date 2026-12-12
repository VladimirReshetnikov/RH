import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceFamily

/-! The paired indices at consecutive ranks read an actual
split layout for every trace component, independently of the
number of components or the chosen complement. -/

set_option autoImplicit false
set_option maxHeartbeats 100000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborTraceFamily.Family

open_ipra
open LeanProofs.IPRA.Analysis
open SourceCoefficientReductionSignedScalar (signed subst_signed)
open SpreadNeighborSplitForm (layout subst_compatible)
open SpreadNeighborTraceScale (scaled subst_scaled)
open SpreadNeighborDiscriminantMatrix (scales subst_scale)
open SpreadNeighborRepeatedTrace (lastBlock subst_lastBlock)
open SpreadNeighborIdentity (normal)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem grows (F : Family) (i x : PTm n) :
    Γ ⊢[PRAAx] le (inst1 F.size (pairT i x)) (inst1 F.size (pairT (succ i) x)) :=
  le_of_eq_add (size_step F i x)

private theorem transport {X Y U V x y u v s M N : PTm n}
    (a : Γ ⊢[PRAAx] X ≐ x) (b : Γ ⊢[PRAAx] Y ≐ y) (c : Γ ⊢[PRAAx] U ≐ u)
    (d : Γ ⊢[PRAAx] V ≐ v) (e : Γ ⊢[PRAAx] SpreadNeighborSplitForm.compatible x y u v s M N) :
    Γ ⊢[PRAAx] SpreadNeighborSplitForm.compatible X Y U V s M N := by
  ipra_rw [a,b,c,d] using [subst_compatible]
  exact e

theorem layouts (F : Family) (i x t u L : PTm n) :
    let z := pairT i x
    let y := pairT (succ i) x
    Γ ⊢[PRAAx] layout F.forms L (inst1 F.size z) (inst1 F.size y)
      (pairT t z) (pairT u z) (pairT t y) (pairT u y) (inst1 F.adjust z) := by
  intro z y
  unfold z y
  ipra_enter [hj] using [subst_compatible,subst_inst1]
  exact transport (F.ambient_at _ _ _) (F.ambient_at _ _ _) (F.split_at _ _ _ _) (F.split_at _ _ _ _)
    (SpreadNeighborAssembledForm.layout _ _ _ _ (F.grows _ _))

theorem unscaled_tail (F : Family) (j t i x : PTm n)
    (hc : Γ ⊢[PRAAx] normal (inst2 F.reference j x) (F.width x)) :
    let z := pairT i x
    let y := pairT (succ i) x
    Γ ⊢[PRAAx] lastBlock (inst2 F.forms j (pairT one (pairT t y)))
      (inst2 F.reference j x) (inst1 F.size z) (F.width x) := by
  intro z y
  unfold y
  ipra_rw [split_at] using [subst_lastBlock]
  unfold enlarged
  ipra_rw [snd_pair] using [subst_lastBlock,SpreadNeighborAssembledForm.subst_append,subst_inst2]
  exact SpreadNeighborAssembledForm.tail _ _ (F.size_step i x) hc

theorem scaled_at (F : Family) (j t y : PTm n) :
    Γ ⊢[PRAAx] scaled (inst2 F.forms j (pairT zero (pairT t y)))
      (inst2 F.ordinary j (pairT t y)) (signed (F.price y) zero) (inst1 F.size y) := by
  ipra_rw [ambient_at] using [subst_scaled]
  exact scales _ _ _

theorem current (F : Family) (j t i x : PTm n)
    (hp : Γ ⊢[PRAAx] Primes.prime (inst1 F.split (pairT i x))) :
    let p := inst1 F.split (pairT i x)
    let y := pairT (succ i) x
    Γ ⊢[PRAAx] scaled (inst2 F.forms j (pairT zero (pairT t y)))
      (inst2 F.ordinary j (pairT t y)) (signed (p*p) zero) (inst1 F.size y) := by
  intro p y
  have g := F.scaled_at (Γ := Γ) j t (pairT (succ i) x)
  ipra_rw [F.price_at i x hp] at g using [subst_scaled,subst_signed]
  exact g

#print axioms layouts
#print axioms unscaled_tail
#print axioms current

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborTraceFamily.Family
