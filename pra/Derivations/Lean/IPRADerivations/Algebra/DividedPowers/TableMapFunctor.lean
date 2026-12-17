import IPRADerivations.Algebra.DividedPowers.TableCoefficientMap
import IPRADerivations.Algebra.DividedPowers.TableRestriction
import IPRADerivations.Algebra.FiniteSeries.CoefficientMapComposition
import IPRADerivations.Algebra.FiniteSeries.FourierRows

/-! # The table ring is functorial in the coefficient packet

`coefficientMap` sends a coefficient homomorphism to a ring homomorphism of
the rings of divided-power tables. It respects composition and identities:

* `coefficientMap_comp`: the map of `composeBody f g` (first `f`, then `g`)
  is the composite of the maps of `f` and of `g`;
* `coefficientMap_identity`: the map of the identity body, into a shorter
  table of the same packet, is `restrict`.

So a transport in several steps, for instance a reduction of the modulus
followed by an evaluation into an extension, is the transport along the
composite homomorphism. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open Coefficients

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

/-- The map of a composite coefficient homomorphism is the composite of the maps. -/
theorem coefficientMap_comp (c b d : TableContext Γ) (f g : PTm 2) (x y : PTm n)
    (homf : Γ ⊢[PRAAx] coeffHom f c.q c.F c.R c.S b.q b.F b.R b.S x)
    (homg : Γ ⊢[PRAAx] coeffHom g b.q b.F b.R b.S d.q d.F d.R d.S y)
    (len₁ : Γ ⊢[PRAAx] le b.N c.N) (len₂ : Γ ⊢[PRAAx] le d.N b.N) (e : Carrier c) :
    coefficientMap b d g y homg len₂ (coefficientMap c b f x homf len₁ e) =
      coefficientMap c d (composeBody f g) (pairT x y)
        (coeff_hom_comp f g _ _ _ _ _ _ _ _ _ _ _ _ x y homf homg) (le_trans len₂ len₁) e := by
  induction e using table_ind c with
  | _ A =>
    apply of_table_prefix
    ipra_enter [hi] with [len₁,len₂] using [subst_jetMap,subst_pairT]
    have hb := lt_of_lt_of_le hi len₂
    have hc := lt_of_lt_of_le hb len₁
    refine (jet_map_at g _ _ _ _ hb).eqTrans (Prf.eqTrans ?_
      (jet_map_at (composeBody f g) _ _ _ _ hc).eqSymm)
    exact (congrInst2 g (jet_map_at f _ _ _ _ hc) (.eqRefl _)).eqTrans
      (compose_body f g _ _ _).eqSymm

/-- The map of the identity body into a shorter table of the same packet is the restriction. -/
theorem coefficientMap_identity (c : TableContext Γ) (i x : PTm n)
    (hi : Γ ⊢[PRAAx] le i c.N) (e : Carrier c) :
    coefficientMap c (atLength c i) (var 0) x (coeff_hom_identity c.q c.F c.R c.S x) hi e =
      restrict c i hi e := by
  induction e using table_ind c with
  | _ A =>
    apply of_table_prefix
    ipra_enter [hl] with [hi] using [subst_jetMap]
    exact jet_map_at (var 0) _ _ _ _ (lt_of_lt_of_le hl hi)

#print axioms coefficientMap_comp
#print axioms coefficientMap_identity

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
