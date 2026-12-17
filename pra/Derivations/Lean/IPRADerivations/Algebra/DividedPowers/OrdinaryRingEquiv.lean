import IPRADerivations.Algebra.DividedPowers.OrdinaryMap
import IPRADerivations.Algebra.DividedPowers.TableRingEquiv

/-! # Mutually inverse coefficient homomorphisms give an isomorphism of ordinary series rings

The counterpart of `TableRing.tableRingEquiv` for the ring `Jet c` of ordinary
truncated series. If `g ∘ f` is the reduction `v ↦ 1·v` of the packet of `c`,
then the homomorphism of series rings induced by `g` is a left inverse of the
one induced by `f` (`jetMapHom_left_inverse`); with both laws the two rings
are isomorphic (`jetRingEquiv`). The laws are the last two conjuncts of
`FiniteSeries.monic_presentation_iso`, so the series rings of two monic
presentations of one algebra are isomorphic, and a statement about series over
one presentation is equivalent to the transported statement over the other. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open TableRing (atLength coeffLeftInverse coeff_left_inverse_at subst_coeffLeftInverse
  of_table_reduced_entries)
open Coefficients

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

/-- If `g ∘ f` is the reduction of the packet of `c`, the series map of `g` is a left inverse of
the series map of `f`. -/
theorem jetMapHom_left_inverse (c b : TableContext Γ) (f g : PTm 2) (x y : PTm n)
    (homf : Γ ⊢[PRAAx] coeffHom f c.q c.F c.R c.S b.q b.F b.R b.S x)
    (homg : Γ ⊢[PRAAx] coeffHom g b.q b.F b.R b.S c.q c.F c.R c.S y)
    (inv : Γ ⊢[PRAAx] coeffLeftInverse f g c.q c.F x y) (e : Jet c) :
    jetMapHom (atLength b c.N) c g y homg (jetMapHom c b f x homf e) = e := by
  induction e using jet_ind c with
  | _ A =>
    refine congrArg Jet.mk (of_table_reduced_entries c
      (jetMap g c.N y (jetMap f c.N x A)) A ?_)
    ipra_enter [hi] with [inv] using [subst_jetMap,subst_coeffLeftInverse]
    refine (jet_map_at g _ _ _ _ hi).eqTrans ?_
    refine (congrInst2 g (jet_map_at f _ _ _ _ hi) (.eqRefl _)).eqTrans ?_
    exact coeff_left_inverse_at inv _

/-- Mutually inverse coefficient homomorphisms induce an isomorphism of the rings of ordinary
truncated series. -/
def jetRingEquiv (c b : TableContext Γ) (f g : PTm 2) (x y : PTm n)
    (homf : Γ ⊢[PRAAx] coeffHom f c.q c.F c.R c.S b.q b.F b.R b.S x)
    (homg : Γ ⊢[PRAAx] coeffHom g b.q b.F b.R b.S c.q c.F c.R c.S y)
    (invL : Γ ⊢[PRAAx] coeffLeftInverse f g c.q c.F x y)
    (invR : Γ ⊢[PRAAx] coeffLeftInverse g f b.q b.F y x) :
    Jet c ≃+* Jet (atLength b c.N) :=
  RingEquiv.ofRingHom (jetMapHom c b f x homf) (jetMapHom (atLength b c.N) c g y homg)
    (RingHom.ext fun e =>
      jetMapHom_left_inverse (atLength b c.N) c g f y x homg homf invR e)
    (RingHom.ext fun e => jetMapHom_left_inverse c b f g x y homf homg invL e)

#print axioms jetMapHom_left_inverse
#print axioms jetRingEquiv

end LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing
