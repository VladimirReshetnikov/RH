import IPRADerivations.Algebra.DividedPowers.OrdinaryConstants
import IPRADerivations.Algebra.DividedPowers.TableRestriction
import IPRADerivations.Algebra.FiniteSeries.JetMapSums

/-! # Transport of ordinary jets along a coefficient homomorphism

A change in the coefficient modulus or width preserves the truncation
length. Reduction of representatives commutes with transport because
the coefficient homomorphism preserves the unit. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open TableRing (atLength)
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}
variable (c b : TableContext Γ) (f : PTm 2) (x : PTm n)
  (hom : Γ ⊢[PRAAx] coeffHom f c.q c.F c.R c.S b.q b.F b.R b.S x)

include hom in
theorem jet_map_reduce (A : PTm n) :
    Γ ⊢[PRAAx] jetMap f c.N x (reduceTable c A) ≐
      reduceTable (atLength b c.N) (jetMap f c.N x A) :=
  (jet_map_act _ _ _ _ _ _ _ _ _ _ _ _ _ hom).eqTrans
    (jet_act_congr _ _ _ _ _ hom.andE₂.andE₁ (.eqRefl _))

variable [ModularCoefficients]

def jetMapHom : Jet c →+* Jet (atLength b c.N) where
  toFun a := Quotient.lift
    (fun A => ofJet (atLength b c.N) (jetMap f c.N x A))
    (fun A B h => (of_jet_eq _).2 ((jet_map_reduce c b f x hom A).eqSymm.eqTrans
      ((jet_map_congr f _ _ h).eqTrans (jet_map_reduce c b f x hom B)))) a.val
  map_zero' := of_jet_congr _ (jet_map_zero _ _ _ _ _ _ _ _ _ _ _ hom)
  map_one' := of_jet_congr _ (jet_map_unit _ _ _ _ _ _ _ _ _ _ _ hom)
  map_add' a d := by
    induction a using jet_ind c
    induction d using jet_ind c
    exact of_jet_congr _ (jet_map_add _ _ _ _ _ _ _ _ _ _ _ _ _ hom)
  map_mul' a d := by
    induction a using jet_ind c
    induction d using jet_ind c
    exact of_jet_congr _ (jet_map_mul _ _ _ _ _ _ _ _ _ _ _ _ _ hom)

theorem jetMapHom_ofJet (A : PTm n) :
    jetMapHom c b f x hom (ofJet c A) = ofJet (atLength b c.N) (jetMap f c.N x A) := rfl

theorem jetMapHom_constant (a : PTm n) :
    jetMapHom c b f x hom (constant c a) = constant (atLength b c.N) (inst2 f a x) :=
  of_jet_congr _ (jet_map_const _ _ _ _ _ _ _ _ _ _ _ _ hom)

theorem jetMapHom_indeterminate :
    jetMapHom c b f x hom (ofJet c (indeterminateJet c.q c.F c.R c.S c.N)) =
      ofJet (atLength b c.N) (indeterminateJet b.q b.F b.R b.S c.N) :=
  of_jet_congr _ (jet_map_indeterminate _ _ _ _ _ _ _ _ _ _ _ hom)

#print axioms jet_map_reduce
#print axioms jetMapHom
#print axioms jetMapHom_ofJet
#print axioms jetMapHom_constant
#print axioms jetMapHom_indeterminate

end LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing
