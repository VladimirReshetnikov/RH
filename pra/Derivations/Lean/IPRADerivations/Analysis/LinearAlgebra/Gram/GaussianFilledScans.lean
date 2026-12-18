import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalMomentFilledRows
import IPRADerivations.Analysis.LinearAlgebra.Gram.GaussianRetainedScans

/-! # Two lists of individual norm tests for four Gaussian pair scans

An individual norm estimate is independent of which of the two
masks keeps a pair. Use it on both diagonal and mixed scans. -/

set_option autoImplicit false
set_option maxHeartbeats 1950000
set_option maxRecDepth 30000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.RetainedTables

open_ipra
open GaussianMatrixEnergy (KeyedTerms)
open RationalMatrixAlgebra (identityMat)

variable {n : ℕ} {Γ : List (Fm PTm n)} (u : RetainedTables n) (S : ScanReference n)
  (a : MomentParameters n) (ℓ M : PTm n) (c d : Cut 2) (p : KeyedTerms n)

def filled : RetainedTables n :=
  ⟨u.realDiagonal.filled a false c p.labels p.real,
   u.imagDiagonal.filled a false d p.labels p.imag,
   u.realMixed.filled a true c p.labels p.real,
   u.imagMixed.filled a true d p.labels p.imag⟩

def terms :=
  let test := fun e X y =>
    (a.counted S).prices e X one one (identityMat a.m) M p.length y zero zero
  test c p.real p.realArg ⋏ test d p.imag p.imagArg

def diagrams :=
  let test := fun (t : RetainedRows n) mix e Y y =>
    t.diagrams S a ℓ mix e p.labels Y p.length M p.labelArg y
  test u.realDiagonal false c p.real p.realArg ⋏ test u.imagDiagonal false d p.imag p.imagArg ⋏
    test u.realMixed true c p.real p.realArg ⋏ test u.imagMixed true d p.imag p.imagArg

theorem filled_checks (h : Γ ⊢[PRAAx] a.clocks) (price : Γ ⊢[PRAAx] a.paid)
    (count : Γ ⊢[PRAAx] le (S.width*S.classes*a.C) a.identityAmount)
    (norms : Γ ⊢[PRAAx] terms S a M c d p)
    (rows : Γ ⊢[PRAAx] u.diagrams S a ℓ M c d p) :
    Γ ⊢[PRAAx] (u.filled a c d p).tables.checks (S.atCost a) a ℓ M p := by
  have run (t : RetainedRows n) (mix : Bool) (e : Cut 2) (Y : PTm 2) (y : PTm n) :=
    t.filled_tests S a ℓ mix e p.labels Y p.length M p.labelArg y h price count
  refine (u.filled a c d p).checks (S.atCost a) a ℓ M p h ?_
  exact .andI (run _ _ _ _ _ norms.andE₁ rows.andE₁)
    (.andI (run _ _ _ _ _ norms.andE₂ rows.andE₂.andE₁)
      (.andI (run _ _ _ _ _ norms.andE₁ rows.andE₂.andE₂.andE₁)
        (run _ _ _ _ _ norms.andE₂ rows.andE₂.andE₂.andE₂)))

#print axioms filled_checks

end LeanProofs.IPRA.Analysis.PairedDiscriminants.RetainedTables
