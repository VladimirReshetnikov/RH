import IPRADerivations.Algebra.DividedPowers.OrdinaryMap
import IPRADerivations.Algebra.DividedPowers.TableExactness

/-! # Exactness passes from coefficient packets to rings of ordinary series

The counterpart of `TableExactness` for `Jet c`. For a coefficient
homomorphism `f` with a section `σ` and a kernel cofactor `κ` for an element
`g` with `f g = 0`, the induced homomorphism `jetMapHom` of the rings of
ordinary truncated series is onto (`jetMapHom_section`,
`jetMapHom_surjective`), its kernel is the principal ideal of the constant `g`
(`jetMapHom_ker_eq_span`), and the target is the quotient
(`jetQuotientEquiv`). -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open TableRing (atLength coeffLeftInverse coeffKernelLaw coefficientMap coefficientMap_section
  coefficientMap_kernel)
open Coefficients

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}
variable (c b : TableContext Γ) (f : PTm 2) (x : PTm n)
  (hom : Γ ⊢[PRAAx] coeffHom f c.q c.F c.R c.S b.q b.F b.R b.S x)

/-- A section on vectors gives a preimage of every class of series. -/
theorem jetMapHom_section (σ : PTm 2) (y : PTm n)
    (sec : Γ ⊢[PRAAx] coeffLeftInverse σ f b.q b.F y x) (Z : PTm n) :
    jetMapHom c b f x hom (ofJet c (jetMap σ c.N y Z)) = ofJet (atLength b c.N) Z :=
  congrArg Jet.mk
    (coefficientMap_section c (atLength b c.N) f x hom (le_refl c.N) σ y sec Z)

theorem jetMapHom_surjective (σ : PTm 2) (y : PTm n)
    (sec : Γ ⊢[PRAAx] coeffLeftInverse σ f b.q b.F y x) :
    Function.Surjective (jetMapHom c b f x hom) := fun e => by
  induction e using jet_ind (atLength b c.N) with
  | _ Z => exact ⟨_, jetMapHom_section c b f x hom σ y sec Z⟩

/-- With a kernel cofactor for `g` and `f g = 0`, the kernel of the induced map of series rings is
the principal ideal of the constant `g`. -/
theorem jetMapHom_ker_eq_span (κ : PTm 2) (g z : PTm n)
    (ker : Γ ⊢[PRAAx] coeffKernelLaw f κ c.q c.F c.R c.S b.q b.F g x z)
    (hg : Γ ⊢[PRAAx] inst2 f g x ≐ coeffZero b.q b.F) :
    RingHom.ker (jetMapHom c b f x hom) = Ideal.span {constant c g} := by
  ext e
  rw [RingHom.mem_ker, Ideal.mem_span_singleton']
  constructor
  · intro h
    induction e using jet_ind c with
    | _ Y =>
      have ht : coefficientMap c (atLength b c.N) f x hom (le_refl c.N)
          (TableRing.ofTable c Y) = 0 := congrArg Jet.val h
      have k := coefficientMap_kernel c (atLength b c.N) f x hom (le_refl c.N) (le_refl c.N)
        κ g z ker Y ht
      refine ⟨ofJet c (jetMap κ c.N z (reduceTable c Y)), ?_⟩
      rw [_root_.mul_comm, ← of_jet_act]
      exact congrArg Jet.mk ((TableRing.of_table_act c g _).trans k.symm)
  · rintro ⟨a, rfl⟩
    rw [map_mul, jetMapHom_constant, constant_congr _ hg]
    have z0 : constant (atLength b c.N) (coeffZero b.q b.F) = 0 :=
      congrArg Jet.mk (TableRing.constant_table_zero (atLength b c.N))
    rw [z0]
    exact MulZeroClass.mul_zero _

/-- The target series ring is the quotient of the source series ring by the constant `g`. -/
noncomputable def jetQuotientEquiv (σ κ : PTm 2) (g y z : PTm n)
    (sec : Γ ⊢[PRAAx] coeffLeftInverse σ f b.q b.F y x)
    (ker : Γ ⊢[PRAAx] coeffKernelLaw f κ c.q c.F c.R c.S b.q b.F g x z)
    (hg : Γ ⊢[PRAAx] inst2 f g x ≐ coeffZero b.q b.F) :
    (Jet c ⧸ Ideal.span {constant c g}) ≃+* Jet (atLength b c.N) :=
  (Ideal.quotEquivOfEq (jetMapHom_ker_eq_span c b f x hom κ g z ker hg).symm).trans
    (RingHom.quotientKerEquivOfSurjective (jetMapHom_surjective c b f x hom σ y sec))

#print axioms jetMapHom_section
#print axioms jetMapHom_surjective
#print axioms jetMapHom_ker_eq_span
#print axioms jetQuotientEquiv

end LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing
