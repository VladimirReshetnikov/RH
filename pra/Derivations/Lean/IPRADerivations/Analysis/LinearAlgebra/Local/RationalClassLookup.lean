import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassLabels
import IPRADerivations.Foundations.BoundedLabelNumber

/-! # Recovering a class label from a pair of tags

A seed supplies a witness to the search for any active class.
The two labels need only agree at that witness. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassImage

open_ipra
open LeanProofs.IPRA.Foundations.BoundedClasses

variable {Γ : List (Fm PTm 1)} {b : ClassImage} {a u l j : PTm 1} {i : PTm 1}

def lookup (b : ClassImage) (i j : PTm 1) :=
  pairNumber (b.column b.F) (b.column b.G) b.rows i j (var 0)

theorem lookup_lt (ord : Γ ⊢[PRAAx] orderData b.E b.e b.d b.D) (i j : PTm 1) :
    Γ ⊢[PRAAx] lt (b.lookup i j) b.card :=
  pairNumber_lt _ _ i j _ (rows_pos ord)

theorem lookup_eq (ord : Γ ⊢[PRAAx] orderData b.E b.e b.d b.D)
    (on : Γ ⊢[PRAAx] classBit b.E b.e b.d b.D a ≐ one)
    (f : Γ ⊢[PRAAx] inst2 b.F a (var 0) ≐ i) (g : Γ ⊢[PRAAx] inst2 b.G a (var 0) ≐ j) :
    Γ ⊢[PRAAx] b.lookup i j ≐ b.label a := by
  ipra_rcases seed_spec ord on as ⟨hs,eq⟩
  refine pairNumber_eq (F := b.column b.F) (G := b.column b.G) (y := var 0) hs ?_ ?_
  · rw [column_at]
    exact (congrInst2 _ eq (.eqRefl _)).eqTrans f
  · rw [column_at]
    exact (congrInst2 _ eq (.eqRefl _)).eqTrans g

#print axioms lookup_lt
#print axioms lookup_eq

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassImage
