import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalMomentScanCosts
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianKeyedMoment

/-! # A common reference family for both Gaussian coordinates

Instantiate the positive pair filter four times. The programs read
the same key table and comparison parameters, while the positive
pairings and their counts can differ by coordinate. -/

set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 23000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants

open_ipra
open GaussianMatrixEnergy (KeyedTerms KeyedScans)

structure CoordinateTables (n : ℕ) where
  realDiagonal : CoordinateRows n
  imagDiagonal : CoordinateRows n
  realMixed : CoordinateRows n
  imagMixed : CoordinateRows n

namespace CoordinateTables

variable {n : ℕ} {Γ : List (Fm PTm n)} (u : CoordinateTables n) (S : ScanReference n)
  (a : MomentParameters n) (ℓ M : PTm n) (p : KeyedTerms n)

def scans : KeyedScans n :=
  let make := fun (t : CoordinateRows n) mix Y y => t.scan S a ℓ mix p.labels Y
    p.length M p.labelArg y
  ⟨make u.realDiagonal false p.real p.realArg, make u.imagDiagonal false p.imag p.imagArg,
   make u.realMixed true p.real p.realArg, make u.imagMixed true p.imag p.imagArg⟩

def checks :=
  let test := fun (t : CoordinateRows n) mix Y y => t.checks S a ℓ mix p.labels Y
    p.length M p.labelArg y
  test u.realDiagonal false p.real p.realArg ⋏ test u.imagDiagonal false p.imag p.imagArg ⋏
    test u.realMixed true p.real p.realArg ⋏ test u.imagMixed true p.imag p.imagArg

theorem costs (h : Γ ⊢[PRAAx] a.clocks) (price : Γ ⊢[PRAAx] a.paid)
    (hl : Γ ⊢[PRAAx] le one ℓ) (ref : Γ ⊢[PRAAx] S.valid a)
    (ok : Γ ⊢[PRAAx] u.checks S a ℓ M p) :
    Γ ⊢[PRAAx] p.checks (u.scans S a ℓ M p) M a.m
      (a.divisor*pw ℓ (two*(a.k*a.f))) (pw a.b (two*(a.k*a.f))*a.amount)
      (pw a.b (a.k*a.f)) a.identityAmount := by
  have run (t : CoordinateRows n) (mix : Bool) (Y : PTm 2) (y : PTm n) :=
    t.full S a ℓ mix p.labels Y p.length M p.labelArg y (succ p.length) h price hl ref
  exact .andI (run _ _ _ _ ok.andE₁) (.andI (run _ _ _ _ ok.andE₂.andE₁)
    (.andI (run _ _ _ _ ok.andE₂.andE₂.andE₁) (run _ _ _ _ ok.andE₂.andE₂.andE₂)))

#print axioms costs

end CoordinateTables

end LeanProofs.IPRA.Analysis.PairedDiscriminants
