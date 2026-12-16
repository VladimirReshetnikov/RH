import IPRADerivations.Algebra.DividedPowers.OrdinaryMap
import IPRADerivations.Algebra.DividedPowers.OrdinaryCubic
import IPRADerivations.Algebra.DividedPowers.PointMultiples

/-! # Transport of the cubic coordinate under coefficient homomorphisms

Each step of the bounded iteration is a polynomial identity in
the ordinary jet ring. This works when the modulus changes. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open TableRing (atLength)
open Coefficients

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}
  (c b : TableContext Γ) (f : PTm 2) (x : PTm n)
  (hom : Γ ⊢[PRAAx] coeffHom f c.q c.F c.R c.S b.q b.F b.R b.S x)

omit [ModularCoefficients] in
theorem of_jet_cubic_step (a Y X : PTm n) :
    let j := ofJet c
    j (cubicStep c.q c.F c.R c.S c.N a Y X) =
      j Y * j Y + constant c a * (j X * j Y) + -(j X * j X * j X) := by
  simp only [cubicStep,of_jet_add,of_jet_mul,of_jet_act,of_jet_neg]

include hom in
theorem map_cubic_step (a X Z : PTm n)
    (h : jetMapHom c b f x hom (ofJet c X) = ofJet (atLength b c.N) Z) :
    let Y := indeterminateJet c.q c.F c.R c.S c.N
    let T := indeterminateJet b.q b.F b.R b.S c.N
    jetMapHom c b f x hom (ofJet c (cubicStep c.q c.F c.R c.S c.N a Y X)) =
      ofJet (atLength b c.N) (cubicStep b.q b.F b.R b.S c.N (inst2 f a x) T Z) := by
  intro Y T
  rw [of_jet_cubic_step, of_jet_cubic_step]
  simp only [map_add, map_mul, map_neg, h, Y, T, jetMapHom_constant, jetMapHom_indeterminate]

/-- Equality after mapping and normalizing the representatives. -/
def jetTransport (f : PTm 2) (q F R S x N A B : PTm n) :=
  let norm := jetAct q F R S N (coeffUnit q F R S)
  norm (jetMap f N x A) ≐ norm B

omit [Coefficients] [ModularCoefficients] in
ipra_subst jetTransport [subst_jetAct,subst_coeffUnit,subst_jetMap]

theorem jet_transport_iff (A B : PTm n) :
    (Γ ⊢[PRAAx] jetTransport f b.q b.F b.R b.S x c.N A B) ↔
      jetMapHom c b f x hom (ofJet c A) = ofJet (atLength b c.N) B :=
  (of_jet_eq (atLength b c.N)).symm

include hom in
theorem cubic_transport (a i : PTm n) :
    Γ ⊢[PRAAx] jetTransport f b.q b.F b.R b.S x (succ c.N)
      (cubicIteration c.q c.F c.R c.S c.N a i)
      (cubicIteration b.q b.F b.R b.S c.N (inst2 f a x) i) := by
  ipra_induct i using [subst_jetTransport,subst_cubicIteration,subst_inst2]
  · ipra_rw [cubic_iteration_zero,cubic_iteration_zero] using [subst_jetTransport]
    unfold jetTransport
    exact jet_act_congr _ _ _ _ _ (.eqRefl _) (jet_map_zero _ _ _ _ _ _ _ _ _ _ _ hom)
  · ipra_step [ih] with [hom] using [subst_jetTransport,subst_cubicIteration,subst_inst2,subst_coeffHom]
    ipra_rw [cubic_iteration_succ,cubic_iteration_succ] using [subst_jetTransport]
    refine (jet_transport_iff (atLength (withIndex c _) (succ (Syn.shift c.N))) (withIndex b _)
      f (Syn.shift x) hom _ _).mpr ?_
    refine map_cubic_step _ _ _ _ hom (Syn.shift a) _ _ ?_
    exact (jet_transport_iff _ _ _ _ hom _ _).mp ih

#print axioms cubic_transport

end LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing
