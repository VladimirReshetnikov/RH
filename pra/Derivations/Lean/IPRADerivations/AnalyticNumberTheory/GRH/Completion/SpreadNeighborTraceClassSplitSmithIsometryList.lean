import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithInversePair

/-! An index in the isometry list returns a forward map and
its integral inverse. The grid stride is the actual reverse
map count. A zero stride contributes an empty list. -/

set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith

open_ipra exports
open SpreadNeighborSplitChart (halfRank)
open SpreadNeighborSplitWeak (width)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.FilteredEnumeration (rank sel eqK equalizer_incl)
open LeanProofs.IPRA.Foundations.FiniteSetExponential (fst_lt snd_lt)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p k q l i : PTm n}

def both : PTm 2 := pairT one one

theorem both_at (w y : PTm n) : Γ ⊢[PRAAx] inst2 both w y ≐ pairT one one := by
  ipra_eval [both]

def rectangle (s e p k q l : PTm n) :=
  mapCount s e p k q l * mapCount s e q l p k

def isoCount (s e p k q l : PTm n) :=
  rank (eqK inverseTest both) (rectangle s e p k q l) (inverseArgs s e p k q l)

def isoWord (s e p k q l i : PTm n) :=
  sel (eqK inverseTest both) i (rectangle s e p k q l) (inverseArgs s e p k q l)

def forward (s e p k q l i : PTm n) :=
  mapAt s e p k q l (quo (isoWord s e p k q l i) (mapCount s e q l p k))

def backward (s e p k q l i : PTm n) :=
  mapAt s e q l p k (rem (isoWord s e p k q l i) (mapCount s e q l p k))

def isometry (s e p k q l X Y : PTm n) :=
  maps s e p k q l X ⋏ maps s e q l p k Y ⋏ inversePair X Y (width s e)

theorem coordinates (s e : PTm n) (h : Γ ⊢[PRAAx] lt i (isoCount s e p k q l)) :
    let b := mapCount s e q l p k
    let w := isoWord s e p k q l i
    Γ ⊢[PRAAx] lt (quo w b) (mapCount s e p k q l) ⋏ lt (rem w b) b := by
  intro b w
  have d := (equalizer_incl inverseTest both h).andE₁
  have z := Common.pos_of_one_le (OrderTactics.one_le_of_mul_right
    (le_trans (Common.one_le_succ w) d))
  exact .andI (fst_lt z d) (snd_lt z w)

theorem iso_sound (s e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hk : Γ ⊢[PRAAx] le k (halfRank s e)) (hq : Γ ⊢[PRAAx] prime q)
    (hl : Γ ⊢[PRAAx] le l (halfRank s e))
    (h : Γ ⊢[PRAAx] lt i (isoCount s e p k q l)) :
    Γ ⊢[PRAAx] isometry s e p k q l (forward s e p k q l i) (backward s e p k q l i) := by
  have t := coordinates s e h
  have a := (equalizer_incl inverseTest both h).andE₂
  have r := (inverse_test s e p k q l (isoWord s e p k q l i)).eqSymm.eqTrans
    (a.eqTrans (both_at _ _))
  exact .andI (map_sound s e hp hk hq hl t.andE₁)
    (.andI (map_sound s e hq hl hp hk t.andE₂) (inverse_of_bits r))

#print axioms both_at
#print axioms coordinates
#print axioms iso_sound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith
