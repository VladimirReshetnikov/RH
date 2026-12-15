import IPRADerivations.Algebra.DividedPowers.TableCoefficient

/-! # Change the proof context of a divided-power table

A stronger context may identify more representatives. The identity
on table codes therefore induces a ring map on the quotients. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ Δ : List (Fm PTm n)}
  (c : TableContext Γ) (lift : ∀ {f}, (Γ ⊢[PRAAx] f) → (Δ ⊢[PRAAx] f))

def changeContext : TableContext Δ :=
  ⟨c.q,c.F,c.R,c.S,c.N,lift c.hq,lift c.hF,lift c.hR⟩

def contextHom : Carrier c →+* Carrier (changeContext c lift) where
  toFun := Quotient.map id fun _ _ h => lift h
  map_zero' := rfl
  map_one' := rfl
  map_add' x y := by
    induction x using table_ind c
    induction y using table_ind c
    rfl
  map_mul' x y := by
    induction x using table_ind c
    induction y using table_ind c
    rfl

theorem contextHom_table (A : PTm n) :
    contextHom c lift (ofTable c A) = ofTable (changeContext c lift) A := rfl

theorem contextHom_constant (a : PTm n) :
    contextHom c lift (constantTable c a) = constantTable (changeContext c lift) a := rfl

#print axioms contextHom
#print axioms contextHom_table
#print axioms contextHom_constant

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
