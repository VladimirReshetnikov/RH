import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedBasisProduct
import IPRADerivations.Core.PredecessorBounds
import IPRADerivations.Foundations.ApproximateWitness
import IPRADerivations.Foundations.GuardedTotalization

/-! # The least conjugate of a packed matrix

Search through the packed square matrices once, using the frame test
to replace singular candidates by the identity. Every resulting score
is a conjugate. Uniqueness of the inverse ensures the search includes
the score of every change of basis. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 21000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra
open LeanProofs.IPRA.Foundations.ApproximateWitness (argmin subst_argmin argmin_spec argmin_minimal)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_one sel_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p m K L : PTm n}

def orbitCandidate (p m K : PTm n) :=
  sel (frameTest p m m K) K (unit p m)

ipra_subst orbitCandidate [sel,subst_frameTest,subst_unit]

private def orbitScore : PTm 2 :=
  let p := fstT (fstT (var 1))
  let m := sndT (fstT (var 1))
  let K := orbitCandidate p m (var 0)
  conjugate p m K (frameInverse p m m K) (sndT (var 1))

def orbitBasis (p m X : PTm n) :=
  orbitCandidate p m (argmin orbitScore (pred (size p m m)) (pairT (pairT p m) X))

def orbitMinimum (p m X : PTm n) :=
  let K := orbitBasis p m X
  conjugate p m K (frameInverse p m m K) X

ipra_subst orbitBasis [subst_orbitCandidate,subst_argmin,PTm.subst_pred,subst_size,subst_pairT]
ipra_subst orbitMinimum [subst_conjugate,subst_frameInverse,subst_orbitBasis]

theorem basisChange.frameInverse_eq (hp : Γ ⊢[PRAAx] le two p)
    (b : Γ ⊢[PRAAx] basisChange p m K L) :
    Γ ⊢[PRAAx] frameInverse p m m K ≐ L := by
  have f := frameInverse_spec (frameTest_of b.andE₂.andE₁ b.andE₂.andE₂)
  exact (mul_restore hp (basisChange_reverse hp b) f.andE₁).eqSymm.eqTrans
    ((mul_eq _ _ _ _ f.andE₂ (.eqRefl _)).eqTrans (unit_mul hp b.andE₂.andE₁))

theorem orbitCandidate.basis (hp : Γ ⊢[PRAAx] le two p) (hk : Γ ⊢[PRAAx] lt K (size p m m)) :
    let U := orbitCandidate p m K
    Γ ⊢[PRAAx] basisChange p m U (frameInverse p m m U) := by
  intro U
  unfold U orbitCandidate
  ipra_rcases frameTest_cases p m m K as miss | hit with [hp,hk]
  · ipra_rw [sel_zero miss] using [subst_basisChange,subst_frameInverse]
    have b := basisChange_unit m hp
    exact .andI b.andE₁ (frameInverse_spec (frameTest_of b.andE₂.andE₁ b.andE₂.andE₂))
  ipra_rw [sel_one hit] using [subst_basisChange,subst_frameInverse]
  exact .andI hk (frameInverse_spec hit)

private theorem orbitScore_at (p m X K : PTm n) :
    let U := orbitCandidate p m K
    Γ ⊢[PRAAx] inst2 orbitScore K (pairT (pairT p m) X) ≐
      conjugate p m U (frameInverse p m m U) X := by
  dsimp only
  ipra_eval! [orbitScore,subst_conjugate,subst_frameInverse,subst_orbitCandidate]

/-- The minimizing conjugator and its computed inverse are a change of basis. -/
theorem orbitMinimum.basis (m X : PTm n) (hp : Γ ⊢[PRAAx] le two p) :
    let K := orbitBasis p m X
    Γ ⊢[PRAAx] basisChange p m K (frameInverse p m m K) := by
  have pos := zero_lt m m (le_trans Common.one_le_two hp)
  have hit := argmin_spec (Γ := Γ) orbitScore (pred (size p m m)) (pairT (pairT p m) X)
  exact orbitCandidate.basis hp (lt_of_le_of_lt hit.andE₁ (Common.pred_lt (Common.pos_of_one_le pos)))

theorem orbitMinimum.spec (m X : PTm n) (hp : Γ ⊢[PRAAx] le two p) :
    let K := orbitBasis p m X
    let L := frameInverse p m m K
    Γ ⊢[PRAAx] basisChange p m K L ⋏ orbitMinimum p m X ≐ conjugate p m K L X :=
  .andI (orbitMinimum.basis m X hp) (.eqRefl _)

theorem orbitMinimum.lt (m X : PTm n) (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] lt (orbitMinimum p m X) (size p m m) :=
  conjugate_lt m _ _ X (le_trans Common.one_le_two hp)

theorem orbitMinimum.le_conjugate (X : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (b : Γ ⊢[PRAAx] basisChange p m K L) :
    Γ ⊢[PRAAx] le (orbitMinimum p m X) (conjugate p m K L X) := by
  have hit := argmin_minimal orbitScore (x := pairT (pairT p m) X) (Common.le_pred_of_lt b.andE₁)
  refine le_congr (orbitScore_at _ _ _ _) ((orbitScore_at p m X K).eqTrans ?_) hit
  unfold orbitCandidate
  ipra_rw [sel_one (frameTest_of b.andE₂.andE₁ b.andE₂.andE₂),basisChange.frameInverse_eq hp b]
    using [subst_conjugate,subst_frameInverse]

#print axioms basisChange.frameInverse_eq
#print axioms orbitCandidate.basis
#print axioms orbitMinimum.basis
#print axioms orbitMinimum.spec
#print axioms orbitMinimum.lt
#print axioms orbitMinimum.le_conjugate

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
