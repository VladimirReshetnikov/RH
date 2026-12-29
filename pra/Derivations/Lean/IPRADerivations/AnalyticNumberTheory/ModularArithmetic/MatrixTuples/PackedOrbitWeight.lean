import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedOrbitMinimum
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedUnitClass
import IPRADerivations.Analysis.RationalArithmetic.RationalDivision

/-! # Central weights from least packed conjugates

Composing changes of basis gives one inequality between the two
orbit minima. The inverse change gives the other one. Reading any
table at the minimum therefore gives an exactly central weight. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 21500

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra
open LeanProofs.IPRA.Analysis.RationalArgmin (subst_rationalEq)
open LeanProofs.IPRA.Analysis.RationalDivision (rationalEq_of_eq)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p m X K L : PTm n}

private theorem minimum_le_moved (X : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (b : Γ ⊢[PRAAx] basisChange p m K L) :
    Γ ⊢[PRAAx] le (orbitMinimum p m X) (orbitMinimum p m (conjugate p m K L X)) := by
  have s := orbitMinimum.basis m (conjugate p m K L X) hp
  exact le_congr (.eqRefl _) (conjugate_comp m K L _ _ X (le_trans Common.one_le_two hp))
    (orbitMinimum.le_conjugate X hp (basisChange_comp hp b s))

theorem orbitMinimum_invariant (hp : Γ ⊢[PRAAx] le two p)
    (b : Γ ⊢[PRAAx] basisChange p m K L) (hx : Γ ⊢[PRAAx] lt X (size p m m)) :
    Γ ⊢[PRAAx] orbitMinimum p m (conjugate p m K L X) ≐ orbitMinimum p m X := by
  have rev : Γ ⊢[PRAAx] basisChange p m L K :=
    .andI b.andE₂.andE₁ (.andI b.andE₁ (basisChange_reverse hp b))
  have e := minimum_le_moved (conjugate p m K L X) hp rev
  ipra_rw [conjugate_inverse hp b.andE₂.andE₂ hx] at e using [subst_orbitMinimum]
  exact le_antisymm e (minimum_le_moved X hp b)

theorem orbitMinimum_frame (hp : Γ ⊢[PRAAx] le two p)
    (hx : Γ ⊢[PRAAx] lt X (size p m m)) (tx : Γ ⊢[PRAAx] frameTest p m m X ≐ one) :
    Γ ⊢[PRAAx] frameTest p m m (orbitMinimum p m X) ≐ one :=
  conjugate_frame hp (orbitMinimum.basis m X hp) hx tx

def orbitArgs (p m u : PTm n) := pairT (pairT p m) u

ipra_subst orbitArgs [subst_pairT]

def orbitWeight (D : PTm 2) : PTm 2 :=
  let dims := fstT (var 1)
  inst2 D (orbitMinimum (fstT dims) (sndT dims) (var 0)) (sndT (var 1))

theorem orbitWeight_at (D : PTm 2) (p m u X : PTm n) :
    Γ ⊢[PRAAx] inst2 (orbitWeight D) X (orbitArgs p m u) ≐ inst2 D (orbitMinimum p m X) u := by
  ipra_eval! [orbitWeight,orbitArgs,subst_inst2,subst_orbitMinimum]

theorem orbitWeight_invariant (D : PTm 2) (u : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (b : Γ ⊢[PRAAx] basisChange p m K L) (hx : Γ ⊢[PRAAx] lt X (size p m m)) :
    Γ ⊢[PRAAx] inst2 (orbitWeight D) (conjugate p m K L X) (orbitArgs p m u) ≐
      inst2 (orbitWeight D) X (orbitArgs p m u) :=
  ipra_chain [orbitWeight_at D p m u _,congrInst2 D (orbitMinimum_invariant hp b hx) (.eqRefl u),
    ← orbitWeight_at D p m u X]

theorem orbitWeight_central (D : PTm 2) (m u : PTm n) (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] centralUnits (orbitWeight D) p m (orbitArgs p m u) := by
  apply centralUnits_of_conjugateUnits hp
  dsimp only [conjugateUnits,conjugateUnitRow]
  ipra_enter [hk,tk,hx,_tx] with [hp] using [subst_size,subst_frameTest,subst_rationalEq,
    subst_inst2,subst_conjugate,subst_frameInverse,subst_orbitArgs]
  exact rationalEq_of_eq (orbitWeight_invariant D _ hp (.andI hk (frameInverse_spec tk)) hx)

#print axioms orbitMinimum_invariant
#print axioms orbitMinimum_frame
#print axioms orbitWeight_at
#print axioms orbitWeight_invariant
#print axioms orbitWeight_central

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
