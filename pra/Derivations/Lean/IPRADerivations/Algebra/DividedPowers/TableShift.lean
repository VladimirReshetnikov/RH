import IPRADerivations.Algebra.DividedPowers.TableDifferential

/-! # Shift divided-power tables into a bounded induction step

One new variable and two hypotheses enter the context. The ring map
on tables shifts the coefficient parameters and the precision as well
as the table itself. It preserves both values and derivative readings. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open Coefficients

variable {n : ℕ} {Γ : List (Fm PTm n)}

def shifted (c : TableContext Γ) (φ ψ : Fm PTm (n+1)) : TableContext (φ :: ψ :: Γ.map Fm.shift) where
  q := Syn.shift c.q
  F := Syn.shift c.F
  R := Syn.shift c.R
  S := Syn.shift c.S
  N := Syn.shift c.N
  hq := by simpa [Syn.shift] using (Order.shift_le c.hq).wk2
  hF := by simpa [Syn.shift] using (Order.shift_le c.hF).wk2
  hR := by simpa only [Syn.shift,pw,subst_ap2] using (Order.shift_lt c.hR).wk2

variable [Coefficients] (c : TableContext Γ) (φ ψ : Fm PTm (n+1))

private theorem shift_reduction (X Y : PTm n)
    (h : Γ ⊢[PRAAx] reduceTable c X ≐ reduceTable c Y) :
    φ :: ψ :: Γ.map Fm.shift ⊢[PRAAx]
      reduceTable (shifted c φ ψ) (Syn.shift X) ≐ reduceTable (shifted c φ ψ) (Syn.shift Y) := by
  have hs := Order.shift_eq h
  simp only [reduceTable,Syn.shift,subst_jetAct,subst_coeffUnit] at hs
  exact hs.wk2

variable [ModularCoefficients]

def shiftHom : Carrier c →+* Carrier (shifted c φ ψ) where
  toFun := Quotient.map Syn.shift (shift_reduction c φ ψ)
  map_zero' := by
    change ofTable (shifted c φ ψ) (Syn.shift (jetZero c.q c.F c.N)) = 0
    rw [Syn.shift,subst_jetZero]
    rfl
  map_one' := by
    change ofTable (shifted c φ ψ) (Syn.shift (jetUnit c.q c.F c.R c.S c.N)) = 1
    rw [Syn.shift,subst_jetUnit]
    rfl
  map_add' a b := by
    induction a using table_ind c
    induction b using table_ind c
    rename_i X Y
    change ofTable (shifted c φ ψ) (Syn.shift (jetAdd c.q c.F c.N X Y)) = _
    rw [Syn.shift,subst_jetAdd]
    rfl
  map_mul' a b := by
    induction a using table_ind c
    induction b using table_ind c
    rename_i X Y
    change ofTable (shifted c φ ψ) (Syn.shift (tableMul c.q c.F c.R c.S c.N X Y)) = _
    rw [Syn.shift,subst_tableMul]
    rfl

theorem shift_table (X : PTm n) :
    shiftHom c φ ψ (ofTable c X) = ofTable (shifted c φ ψ) (Syn.shift X) := rfl

theorem shift_slope (X : PTm n) :
    shiftHom c φ ψ (slope c X) = slope (shifted c φ ψ) (Syn.shift X) := by
  rw [slope,shift_table,Syn.shift,subst_tableDiff]
  rfl

#print axioms shifted
#print axioms shiftHom
#print axioms shift_table
#print axioms shift_slope

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
