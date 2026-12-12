import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitSupport

/-! State the two character identities separately. The first is
only required on the listed support. The Fourier identity is
required whenever I+B is in the group, even off the list. -/

set_option autoImplicit false
set_option maxHeartbeats 205000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit

open_ipra exports
open SpreadSingular
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum
  (contract subst_contract boundedRange inverseLaw subst_boundedRange subst_inverseLaw)
open SpreadClassMass (unitPhase subst_unitPhase)
open LeanProofs.IPRA.Analysis.GaussianRationalNaturalScale (natScale subst_natScale)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def values (A L Y : PTm 2) (p N s V z y : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift V) ⟶
    let a := inst2 A (var 0) (Syn.shift z)
    let u := inst2 L (var 0) (Syn.shift z)
    belongs (Syn.shift p) (Syn.shift N) (Syn.shift s) (affine (Syn.shift p) (Syn.shift N) (Syn.shift s) a) ⋏
    lt u (Syn.shift p) ⋏
    inst2 Y (affineRank (Syn.shift p) (Syn.shift N) (Syn.shift s) a) (Syn.shift y) ≐
      unitPhase (Syn.shift p) zero u)

def inversion (X Y : PTm 2) (p N s H z y : PTm n) :=
  Fm.all (lt (var 0) (volume (Syn.shift p) (Syn.shift N) (Syn.shift s)) ⟶
    belongs (Syn.shift p) (Syn.shift N) (Syn.shift s)
      (affine (Syn.shift p) (Syn.shift N) (Syn.shift s) (var 0)) ⟶
    fourier X (Syn.shift p) (Syn.shift N) (Syn.shift s) (var 0) (Syn.shift H) (Syn.shift z) ≐
      natScale (Syn.shift H)
        (inst2 Y (affineRank (Syn.shift p) (Syn.shift N) (Syn.shift s) (var 0)) (Syn.shift y)))

ipra_subst values [Syn.subst_shift,Syn.shift_subst]
ipra_subst inversion [Syn.subst_shift,Syn.shift_subst]

theorem moved_inversion (X Y : PTm 2) (p N s H z y a r : PTm n)
    (f : Γ ⊢[PRAAx] field p N) (hr : Γ ⊢[PRAAx] belongs p N s r)
    (ha : Γ ⊢[PRAAx] belongs p N s (affine p N s a))
    (inv : Γ ⊢[PRAAx] inversion X Y p N s H z y) :
    let b := twoSided p N s r (reciprocal p N s r) a
    Γ ⊢[PRAAx] fourier X p N s b H z ≐ natScale H (inst2 Y (affineRank p N s b) y) := by
  intro b
  have bound : Γ ⊢[PRAAx] lt b (volume p N s) := product_lt _ _ _ _ _ f.andE₁ f.andE₂.andE₁
  have member := change_belongs _ _ _ _ _ _ f hr (inverse_belongs _ _ _ _ f hr) ha
  ipra_rw [affine_change p N s r a f hr] at member using [subst_belongs]
  ipra_elim inv at b with [bound,member]
    using [inversion,subst_volume,subst_belongs,subst_affine,subst_fourier,subst_natScale,subst_affineRank]

#print axioms moved_inversion

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
