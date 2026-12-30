import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.TraceBoxPairing
import IPRADerivations.Combinatorics.SignedBoxAddresses

/-! # Reading a trace box and its integral columns from one word

The fixed data end in the radius and word. The raw array reads a
single digit at an absolute index. Each integral column also takes
a slot index, prepended to the same data. These programs are total
even on words outside the support. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceBox

open_ipra
open LeanProofs.IPRA.Combinatorics.SignedBoxGrid (slotData subst_slotData column)
open LeanProofs.IPRA.Combinatorics.SignedBoxShell (first subst_first represents)
open LeanProofs.IPRA.DiophantineNumberTheory.QuadraticTracePairing.Columns (a)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def wordData (L N P r s w : PTm n) :=
  pairT L (pairT N (pairT P (pairT r (pairT s w))))

ipra_subst wordData

def rawWord : ZB :=
  ZB.bundle (k := 5) ⟨first (var 5) (var 6) (var 0),var 5⟩

def integralA : ZB :=
  ZB.bundle (k := 6) ((a (column false) (column true)).val (var 0)
    (coords (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) (var 1)))

def integralB : ZB :=
  ZB.bundle (k := 6) ((column true).val (var 0)
    (slotData (var 2) (var 3) (var 6) (var 7) (var 1)))

theorem rawWord_at (L N P r s w i : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (rawWord.val i (wordData L N P r s w)) ⟨first s w i,s⟩ := by
  have h := ZB.bundle_at (Γ := Γ) (k := 5)
    ⟨first (var 5) (var 6) (var 0),var 5⟩ i ![L,N,P,r,s,w]
  simp only [ZT.subst,subst_first] at h
  exact h

theorem word_represents (L N P r s w : PTm n) :
    Γ ⊢[PRAAx] represents rawWord (L*N) (wordData L N P r s w) s w := by
  unfold represents
  ipra_enter [_hi] using [subst_wordData]
  exact ZT.eq_symm (rawWord_at _ _ _ _ _ _ _)

theorem integralA_at (L N P r s w j i : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (integralA.val i (pairT j (wordData L N P r s w)))
      ((a (column false) (column true)).val i (coords L N P r s w j)) := by
  have h := ZB.bundle_at (Γ := Γ) (k := 6)
    ((a (column false) (column true)).val (var 0)
      (coords (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) (var 1)))
    i ![j,L,N,P,r,s,w]
  rw [ZB.subst_val,subst_coords] at h
  exact h

theorem integralB_at (L N P r s w j i : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (integralB.val i (pairT j (wordData L N P r s w)))
      ((column true).val i (slotData L N s w j)) := by
  have h := ZB.bundle_at (Γ := Γ) (k := 6)
    ((column true).val (var 0) (slotData (var 2) (var 3) (var 6) (var 7) (var 1)))
    i ![j,L,N,P,r,s,w]
  rw [ZB.subst_val,subst_slotData] at h
  exact h

#print axioms subst_wordData
#print axioms rawWord_at
#print axioms word_represents
#print axioms integralA_at
#print axioms integralB_at

end LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceBox
