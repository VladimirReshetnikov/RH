import IPRADerivations.Algebra.DividedPowers.CubicIterationMap

/-! # Transport of ordinary point addition and its iterates

The program for inversion uses the coefficient modulus. Compare
the two inverses by their defining identity in the target ring. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open TableRing (atLength)
open Coefficients

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}
  (c b : TableContext Γ) (f : PTm 2) (x : PTm n)
  (hom : Γ ⊢[PRAAx] coeffHom f c.q c.F c.R c.S b.q b.F b.R b.S x)

include hom in
theorem map_inverse_product (X Z A C : PTm n) (hn : Γ ⊢[PRAAx] le one c.N)
    (hx : Γ ⊢[PRAAx] entry X zero ≐ coeffZero c.q c.F)
    (ha : Γ ⊢[PRAAx] entry A zero ≐ coeffZero b.q b.F)
    (ex : jetMapHom c b f x hom (ofJet c X) = ofJet (atLength b c.N) A)
    (ez : jetMapHom c b f x hom (ofJet c Z) = ofJet (atLength b c.N) C) :
    jetMapHom c b f x hom (ofJet c (inverseProduct c.q c.F c.R c.S c.N X Z)) =
      ofJet (atLength b c.N) (inverseProduct b.q b.F b.R b.S c.N A C) := by
  have l := congrArg (jetMapHom c b f x hom) (inverse_product c X Z hn hx)
  rw [map_mul, map_sub, map_one, map_mul, ex, ez] at l
  have r := inverse_product (atLength b c.N) A C hn ha
  exact left_inv_eq_right_inv l ((_root_.mul_comm _ _).trans r)

include hom in
theorem transport_add (a X Y Z W A B C D : PTm n) (hn : Γ ⊢[PRAAx] le one c.N)
    (hx : Γ ⊢[PRAAx] entry X zero ≐ coeffZero c.q c.F)
    (ha : Γ ⊢[PRAAx] entry A zero ≐ coeffZero b.q b.F)
    (tx : Γ ⊢[PRAAx] jetTransport f b.q b.F b.R b.S x c.N X A)
    (ty : Γ ⊢[PRAAx] jetTransport f b.q b.F b.R b.S x c.N Y B)
    (tz : Γ ⊢[PRAAx] jetTransport f b.q b.F b.R b.S x c.N Z C)
    (tw : Γ ⊢[PRAAx] jetTransport f b.q b.F b.R b.S x c.N W D) :
    let T := jetTransport f b.q b.F b.R b.S x c.N
    let u := inst2 f a x
    Γ ⊢[PRAAx] T (addX c.q c.F c.R c.S c.N a X Y Z W) (addX b.q b.F b.R b.S c.N u A B C D) ⋏
      T (addY c.q c.F c.R c.S c.N a X Y Z W) (addY b.q b.F b.R b.S c.N u A B C D) := by
  intro T u
  have ex := (jet_transport_iff c b f x hom _ _).mp tx
  have ey := (jet_transport_iff c b f x hom _ _).mp ty
  have ez := (jet_transport_iff c b f x hom _ _).mp tz
  have ew := (jet_transport_iff c b f x hom _ _).mp tw
  have ei := map_inverse_product c b f x hom X Z A C hn hx ha ex ez
  have ec := jetMapHom_constant c b f x hom a
  unfold constant at ec
  refine .andI ((jet_transport_iff c b f x hom _ _).mpr ?_) ((jet_transport_iff c b f x hom _ _).mpr ?_)
  · rw [of_jet_addX, of_jet_addX]
    simp only [u, Euler.numX, map_add, map_mul, map_one, map_ofNat, map_pow, ei, ec, ex, ey, ez, ew]
  · rw [of_jet_addY, of_jet_addY]
    simp only [u, Euler.numY, Euler.den, map_add, map_sub, map_mul, map_one, map_ofNat, map_pow, ei, ec, ex, ey, ez, ew]

include hom in
theorem transport_iteration (a X Y A B i : PTm n) (hn : Γ ⊢[PRAAx] le one c.N)
    (hx : Γ ⊢[PRAAx] entry X zero ≐ coeffZero c.q c.F)
    (ha : Γ ⊢[PRAAx] entry A zero ≐ coeffZero b.q b.F)
    (tx : Γ ⊢[PRAAx] jetTransport f b.q b.F b.R b.S x c.N X A)
    (ty : Γ ⊢[PRAAx] jetTransport f b.q b.F b.R b.S x c.N Y B) :
    let P := pointIteration c.q c.F c.R c.S c.N a X Y i
    let Q := pointIteration b.q b.F b.R b.S c.N (inst2 f a x) A B i
    let T := jetTransport f b.q b.F b.R b.S x c.N
    Γ ⊢[PRAAx] T (fstT P) (fstT Q) ⋏ T (sndT P) (sndT Q) := by
  dsimp only
  ipra_induct i using [subst_pointIteration,subst_jetTransport,subst_inst2]
  · ipra_rw [point_iteration_zero,point_iteration_zero,fst_pair,fst_pair,snd_pair,snd_pair]
      using [subst_jetTransport]
    exact .andI tx ty
  · ipra_step [ih] with [hom,hn,hx,ha,tx,ty] using
      [subst_pointIteration,subst_jetTransport,subst_inst2,subst_coeffHom,subst_entry,subst_coeffZero]
    ipra_rw [point_iteration_succ,point_iteration_succ] using [subst_jetTransport]
    unfold addPair
    ipra_rw [fst_pair,fst_pair,snd_pair,snd_pair] using [subst_jetTransport]
    exact transport_add (withIndex c _) (withIndex b _) f (Syn.shift x) hom
      (Syn.shift a) _ _ _ _ _ _ _ _ hn hx ha tx ty ih.andE₁ ih.andE₂

#print axioms map_inverse_product
#print axioms transport_add
#print axioms transport_iteration

end LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing
