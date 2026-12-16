import IPRADerivations.Combinatorics.WeightedTests.SpreadCoordinateBalance
import IPRADerivations.Combinatorics.WeightedTests.SpreadResidueValues

/-! # Reduce the orbit pairing test to its geometric data

A dual reading contains its modulus, dimension and bounded vector.
The range and balance clauses follow uniformly for those readings. -/

set_option autoImplicit false
set_option maxHeartbeats 680000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open Primes (prime)
open GRH.SpreadResidueOrbit (evaluate subst_evaluate stabilizes compatible)
open GRH.SpreadResidueKernel (subst_balance subst_range)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {p X Y : PTm 2} {G q d u r g h : PTm n}

def dualReading (q d y : PTm n) :=
  (y ≐ dualCode q d (fstT y)) ⋏ lt (fstT y) (pw q d)

def readings (X Y : PTm 2) (G q d r : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift G) ⟶
    lt (inst2 X (var 0) (Syn.shift r)) (pw (Syn.shift q) (Syn.shift d)) ⋏
    dualReading (Syn.shift q) (Syn.shift d) (inst2 Y (var 0) (Syn.shift r)))

def preservesAt (p X Y : PTm 2) (G u r g : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift G) ⟶
    evaluate pairing X Y (inst2 p (var 0) (pairT (Syn.shift g) (Syn.shift u))) (Syn.shift r) ≐
      inst2 pairing (inst2 X (Syn.shift g) (Syn.shift r)) (inst2 Y (var 0) (Syn.shift r)))

def preserves (p X Y : PTm 2) (G u r : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift G) ⟶
    preservesAt p X Y (Syn.shift G) (Syn.shift u) (Syn.shift r) (var 0))

def orbitData (p X Y : PTm 2) (G q d u r : PTm n) :=
  readings X Y G q d r ⋏ preserves p X Y G u r

ipra_subst dualReading
ipra_subst readings [Syn.shift_subst,Syn.subst_shift]
ipra_subst preservesAt [Syn.shift_subst,Syn.subst_shift]
ipra_subst preserves [Syn.shift_subst,Syn.subst_shift]
ipra_subst orbitData

theorem readings_at (a : Γ ⊢[PRAAx] readings X Y G q d r) (hg : Γ ⊢[PRAAx] lt g G) :
    Γ ⊢[PRAAx] lt (inst2 X g r) (pw q d) ⋏ dualReading q d (inst2 Y g r) := by
  ipra_elim a at g with [hg] using [readings,subst_dualReading,subst_inst2]

theorem compatible_of_orbit (hp : Γ ⊢[PRAAx] prime q)
    (a : Γ ⊢[PRAAx] orbitData p X Y G q d u r)
    (hg : Γ ⊢[PRAAx] lt g G) (hh : Γ ⊢[PRAAx] lt h G)
    (sx : Γ ⊢[PRAAx] stabilizes X (inst2 p h (pairT g u)) r ≐ eqb (inst2 X h r) (inst2 X g r))
    (sy : Γ ⊢[PRAAx] stabilizes Y (inst2 p h (pairT g u)) r ≐ eqb (inst2 Y h r) (inst2 Y g r)) :
    Γ ⊢[PRAAx] compatible pairing X Y (pw q d) q g h (inst2 p h (pairT g u)) r := by
  have first := readings_at a.andE₁ hg
  have x := first.andE₂
  have y := (readings_at a.andE₁ hh).andE₂
  refine .andI first.andE₁ (.andI ?_ (.andI ?_ (.andI sx (.andI sy ?_))))
  · ipra_rw [x.andE₁] using [subst_range]
    exact pairing_range _ _ (le_trans Common.one_le_two hp.andE₁)
  · ipra_rw [x.andE₁,y.andE₁] using [subst_balance]
    exact coordinate_balance hp x.andE₂ y.andE₂
  · have row : Γ ⊢[PRAAx] preservesAt p X Y G u r g := by
      ipra_elim a.andE₂ at g with [hg] using [preserves,subst_preservesAt]
    ipra_elim row at h with [hh] using [preservesAt,subst_evaluate,subst_inst2,subst_pairT]

#print axioms compatible_of_orbit

end LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot
