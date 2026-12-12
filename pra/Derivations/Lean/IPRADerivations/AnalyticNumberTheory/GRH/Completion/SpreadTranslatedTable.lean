import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadGramEntries
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadAdjoint

/-! An unrestricted translate and the corresponding block of the
cleared coordinate array. The coefficient denominator is shared
across all entries of the block. -/

set_option autoImplicit false
set_option maxHeartbeats 300000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadTranslatedTable

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalHorner (represents subst_represents)
open ComplexLogarithmRemainder (code subst_code)
open SpreadGramEntries (Coordinates)
open FiniteGramEnergy (entry)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def value (X : Coordinates) (i j x : PTm n) :=
  code (entry X.re i j x) (entry X.im i j x)

theorem subst_coordinate {m : ℕ} (σ : Fin n → PTm m) (f : ZB3) (i j x : PTm n) :
    ZT.subst σ (entry f i j x) = entry f (Syn.subst σ i) (Syn.subst σ j) (Syn.subst σ x) := by
  simp [entry,ZT.subst]

ipra_subst value [subst_coordinate]

def row (X : Coordinates) (Y d g x R i : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift d) ⟶
    represents (cell (Syn.shift Y) (Syn.shift i) (var 0))
      (value X (Syn.shift i) (Syn.shift g*Syn.shift d+var 0) (Syn.shift x)) (Syn.shift R))

def clears (X : Coordinates) (Y L d g x R : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift L) ⟶ row X (Syn.shift Y) (Syn.shift d) (Syn.shift g) (Syn.shift x)
    (Syn.shift R) (var 0))

ipra_subst row [Syn.subst_shift,Syn.shift_subst]
ipra_subst clears [Syn.subst_shift,Syn.shift_subst]

theorem at_cell (X : Coordinates) (Y L d g x R i j : PTm n)
    (h : Γ ⊢[PRAAx] clears X Y L d g x R)
    (hi : Γ ⊢[PRAAx] lt i L) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] represents (cell Y i j)
      (code (entry X.re i (g*d+j) x) (entry X.im i (g*d+j) x)) R := by
  have r : Γ ⊢[PRAAx] row X Y d g x R i := by
    ipra_elim h at i with [hi] using [clears,subst_row]
  change Γ ⊢[PRAAx] represents _ (value X i (g*d+j) x) R
  ipra_elim r at j with [hj] using [row,subst_cell,subst_value,subst_represents]

#print axioms at_cell

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadTranslatedTable
