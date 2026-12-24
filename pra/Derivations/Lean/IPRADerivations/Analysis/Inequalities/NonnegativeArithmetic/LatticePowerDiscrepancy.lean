import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.BoundaryPower
import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.ClassCountDiscrepancy

/-! # Power saving for a family of lattice counts

The number h of classes and the full lattice count S may depend on
the threshold. The constant H bounds the resulting error coefficient
for every pair from the family. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.LatticeCount

open_ipra
open LeanProofs.IPRA.Foundations
open CloseExtrema (close_mono)
open GeneratedModels (theory)
open ModelCompleteness (PRAModel)

def surface (v d : PTm 1) : PTm 1 := pw (IntegerRoot.root v d) (pred d)

def family (M : PRAModel) (x : M.V) (d v H : PTm 1) (P : PTm 1 → Prop) : Prop :=
  ∃ S A B J h, increasing M x S ∧ le (two*h*(A+B+J)) H ∈ theory M x ∧
    dilationError M x S d v (A * surface v d) ∧
    ∀ t, P t → classBlock M x S d v (B * surface v d) (J * surface v d) h t

variable {M : PRAModel} {x : M.V} {d v H V W : PTm 1} {P : PTm 1 → Prop}

theorem family.power (data : family M x d v H P) (hd : le one d ∈ theory M x)
    (left : P V) (right : P W) :
    le (pw (monus V W) d) (pw H d * pw v (pred d)) ∈ theory M x := by
  obtain ⟨S,A,B,J,h,mono,cost,base,blocks⟩ := data
  ipra_derive [hd,cost,bound := (blocks V left).compare (blocks W right) base mono hd]
  apply boundary_power_of_close hd
  refine close_mono bound ?_
  exact le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_right (surface v d) cost)

#print axioms family.power

end LeanProofs.IPRA.Analysis.LatticeCount
