import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborLines
import IPRADerivations.Foundations.ConstantRadixPacking

/-! Disjoint labels for zero, order-p and primitive reverse
functionals. The low digits stop before the pivot j; in the
primitive case the i high digits omit the pivot. Pack one
such label per place inside the proved degree bound. -/

set_option autoImplicit false
set_option maxHeartbeats 390000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborLabels

open_ipra
open LeanProofs.IPRA.Foundations.ConstantRadixPacking (packed packed_lt packed_digit)
open SpreadMassNeighbors (lines localCount degree)
open SpreadNeighborLines (label fits unique)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def torsion (p j a : PTm n) := succ (label p j a)

def primitive (p i j a b : PTm n) := succ (lines p i+(pw p i*label p j a+b))

def valid (p i j a : PTm n) := le j i ⋏ lt a (pw p j)

def slots (tag : PTm 2) (p i f x : PTm n) := Fm.all (lt (var 0) (Syn.shift f) ⟶
  lt (inst2 tag (var 0) (Syn.shift x)) (localCount (Syn.shift p) (Syn.shift i)))

def code (tag : PTm 2) (p i f x : PTm n) := packed tag f x (localCount p i)

ipra_subst torsion [SpreadNeighborLines.subst_label]
ipra_subst primitive [SpreadNeighborLines.subst_label,SpreadMassNeighbors.subst_lines]
ipra_subst valid
ipra_subst slots [SpreadMassNeighbors.subst_localCount,Syn.subst_shift,Syn.shift_subst]
ipra_subst code [Foundations.ConstantRadixPacking.subst_packed,SpreadMassNeighbors.subst_localCount]

theorem torsion_lt (p i j a : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (h : Γ ⊢[PRAAx] valid p i j a) :
    Γ ⊢[PRAAx] lt (torsion p j a) (localCount p i) := by
  unfold torsion localCount
  ipra_le sl (fits _ _ _ _ hp h.andE₁ h.andE₂) + 𝔞 (pw p i)*𝔞 (lines p i)

theorem primitive_lt (p i j a b : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (h : Γ ⊢[PRAAx] valid p i j a) (hb : Γ ⊢[PRAAx] lt b (pw p i)) :
    Γ ⊢[PRAAx] lt (primitive p i j a b) (localCount p i) := by
  unfold primitive localCount
  ipra_le 𝔞 (pw p i)*sl (fits _ _ _ _ hp h.andE₁ h.andE₂)+sl hb

theorem separate (p i j a k c d : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (h : Γ ⊢[PRAAx] valid p i j a) :
    Γ ⊢[PRAAx] lt (torsion p j a) (primitive p i k c d) := by
  unfold torsion primitive
  ipra_le sl (fits _ _ _ _ hp h.andE₁ h.andE₂) + 𝔞 (pw p i)*𝔞 (label p k c)+𝔞 d

theorem torsion_unique (p i j a k c : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (h : Γ ⊢[PRAAx] valid p i j a) (h' : Γ ⊢[PRAAx] valid p i k c)
    (same : Γ ⊢[PRAAx] torsion p j a ≐ torsion p k c) :
    Γ ⊢[PRAAx] (j ≐ k) ⋏ (a ≐ c) :=
  unique _ _ _ _ _ hp h.andE₂ h'.andE₂ (succ_inj same)

theorem primitive_unique (p i j a b k c d : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (h : Γ ⊢[PRAAx] valid p i j a) (hb : Γ ⊢[PRAAx] lt b (pw p i))
    (h' : Γ ⊢[PRAAx] valid p i k c) (hd : Γ ⊢[PRAAx] lt d (pw p i))
    (same : Γ ⊢[PRAAx] primitive p i j a b ≐ primitive p i k c d) :
    Γ ⊢[PRAAx] (j ≐ k) ⋏ (a ≐ c) ⋏ (b ≐ d) := by
  have parts := euclid_unique (add_left_cancel (succ_inj same)) hb hd
  have low := unique _ _ _ _ _ hp h.andE₂ h'.andE₂ parts.andE₁
  exact .andI low.andE₁ (.andI low.andE₂ parts.andE₂)

theorem fitting (tag : PTm 2) (p i f x : PTm n)
    (h : Γ ⊢[PRAAx] slots tag p i f x) :
    Γ ⊢[PRAAx] lt (code tag p i f x) (degree p i f) := by
  refine packed_lt tag f x (localCount p i) ?_
  simpa only [slots,Syn.shift,SpreadMassNeighbors.subst_localCount] using h

theorem read (tag : PTm 2) (p i f x j : PTm n)
    (h : Γ ⊢[PRAAx] slots tag p i f x) (hj : Γ ⊢[PRAAx] lt j f) :
    Γ ⊢[PRAAx] rem (quo (code tag p i f x) (pw (localCount p i) j))
      (localCount p i) ≐ inst2 tag j x := by
  refine packed_digit tag f x (localCount p i) j ?_ hj
  simpa only [slots,Syn.shift,SpreadMassNeighbors.subst_localCount] using h

#print axioms primitive_unique
#print axioms fitting
#print axioms read

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborLabels
