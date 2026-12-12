import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborRankWeights
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadMassSquareSeries

/-! One rank of the mass inequality, on the actual finite programs.
Use the weakest allowed density cut 1/2 directly. The previous
mass is evaluated at the preceding rank and contains the very
weights used for each of its reverse labels. -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRankWeights.Program

open_ipra
open SpreadMassOrbit (mass subst_mass)
open SpreadMassClocks (top bottom)
open SpreadMassSquareSeries (localStep)
open SpreadNeighborAtlas (count)
open SpreadNeighborRelative (table)
open SpreadNeighborFiniteAtlas (family)
open SpreadNeighborRepresentative (indexed)
open SpreadNeighborWeightedAtlas (allocate sufficient)
open SpreadNeighborOrientedAtlas (tables tests)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def baseTables (A : Program) := allocate A.ambient A.source
def atlas (A : Program) := family (tables A.baseTables A.params A.source)
def classes (A : Program) := table (indexed A.atlas)
def total (A : Program) : PTm 2 :=
  let y := pairT (var 0) (var 1)
  mass A.weights (inst1 A.counts y) y
def charts (A : Program) (p i f x : PTm n) :=
  let y := pairT (succ i) x
  tests A.baseTables A.params A.source p i f (inst1 A.counts (pairT i x))
    (inst1 A.frameRows y) (inst1 A.params.forms y) (inst1 A.base.size y) (inst1 A.params.limit y) y
def shell (A : Program) (p i f x D a : PTm n) :=
  let y := pairT (succ i) x
  SpreadMassSquare.shell A.classes (inst1 A.counts y) y p D f i one two a

theorem total_at (A : Program) (i x : PTm n) :
    inst2 A.total i x = mass A.weights (inst1 A.counts (pairT i x)) (pairT i x) := by
  ipra_eval [total,subst_mass,subst_inst1]

variable {A : Program} {i x p D f W a : PTm n}

theorem estimate (W : PTm n) (h : Γ ⊢[PRAAx] A.frames x)
    (hi : Γ ⊢[PRAAx] le one i) (ht : Γ ⊢[PRAAx] lt (succ i) (inst1 A.height x))
    (hp : Γ ⊢[PRAAx] Primes.prime p) (room : Γ ⊢[PRAAx] le (succ (num 4*f)) p)
    (hf : Γ ⊢[PRAAx] le one f) (hd : Γ ⊢[PRAAx] le one D)
    (g : Γ ⊢[PRAAx] A.charts p i f x) (c : Γ ⊢[PRAAx] A.shell p i f x D a) :
    Γ ⊢[PRAAx] localStep A.total x (top D f W a) (bottom W a) f i := by
  let y := pairT (succ i) x
  let J := inst1 A.counts (pairT i x)
  have r := sufficient hp (adjacent h ht) g
  have u : Γ ⊢[PRAAx] SpreadMassSquare.copies A.classes A.weights J
      (SpreadMassNeighbors.degree p i f) y (pairT i x) := by
    have m : Γ ⊢[PRAAx] SpreadMassSquare.copies A.classes A.weights J
        (SpreadMassNeighbors.degree p i f) y (inst1 previous (pairT (succ i) x)) := r.andE₂.andE₂
    ipra_rw [previous_at] at m using [SpreadMassSquare.subst_copies]
    exact m
  unfold localStep
  rw [total_at,total_at]
  exact SpreadNeighborIntegralAtlas.estimate (B := A.atlas) A.weights (pairT i x) D one two W a
    hp hi room (denominator_positive _ h) hf hd (le_refl _) (le_congr (.eqRefl _)
      (Common.mul_one_right _).eqSymm (le_refl _)) r.andE₁ r.andE₂.andE₁ u c

#print axioms estimate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRankWeights.Program
