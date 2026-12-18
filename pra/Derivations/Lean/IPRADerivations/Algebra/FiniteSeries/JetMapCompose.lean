import IPRADerivations.Algebra.FiniteSeries.CoefficientMapComposition
import IPRADerivations.Algebra.FiniteSeries.TowerResidueHom

/-! # The composite of two coefficient maps on series

`composeBody f g` is the composite body, first `f` then `g`
(`compose_body`). On series it acts entry by entry, so:

* `jet_map_compose`: `jetMap (composeBody f g) N (x, y) A` is
  `jetMap g N y (jetMap f N x A)`;
* `jet_map_compose_congr`: two series with the same image under `f` have the
  same image under the composite;
* `tower_residue_of_projection`: for the residue map of a ramified tower,
  which is reduction modulo `p` followed by evaluation at the generator of the
  residue packet, two series that agree in all coordinates modulo `p` have the
  same residue jet.

The last statement says that agreement of residue jets, the hypothesis of the
tower lift, is implied by agreement of all coordinates modulo `p`. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_eq_of_entries)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (basis)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- An entry of the image under the composite body. -/
theorem jet_map_compose_at (f g : PTm 2) (N x y A i : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] entry (jetMap (composeBody f g) N (pairT x y) A) i ≐
      entry (jetMap g N y (jetMap f N x A)) i :=
  (jet_map_at (composeBody f g) N (pairT x y) A i hi).eqTrans
    ((compose_body f g (entry A i) x y).eqTrans
      ((congrInst2 g (jet_map_at f N x A i hi) (.eqRefl y)).eqSymm.eqTrans
        (jet_map_at g N y (jetMap f N x A) i hi).eqSymm))

/-- The image under the composite body is the image of the image. -/
theorem jet_map_compose (f g : PTm 2) (N x y A : PTm n) :
    Γ ⊢[PRAAx] jetMap (composeBody f g) N (pairT x y) A ≐ jetMap g N y (jetMap f N x A) := by
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hi] using [subst_jetMap,subst_entry]
  exact jet_map_compose_at f g _ _ _ _ _ hi

/-- Two series with the same image under `f` have the same image under `composeBody f g`. -/
theorem jet_map_compose_congr (f g : PTm 2) (N x y : PTm n) {A B : PTm n}
    (h : Γ ⊢[PRAAx] jetMap f N x A ≐ jetMap f N x B) :
    Γ ⊢[PRAAx] jetMap (composeBody f g) N (pairT x y) A ≐
      jetMap (composeBody f g) N (pairT x y) B :=
  (jet_map_compose f g N x y A).eqTrans
    ((jet_map_congr g N y h).eqTrans (jet_map_compose f g N x y B).eqSymm)

variable [Coefficients]

/-- Two series that agree in all coordinates modulo `p` have the same residue jet in the residue
packet of a ramified tower. -/
theorem tower_residue_of_projection (p F G r T N : PTm n) {A B : PTm n}
    (h : Γ ⊢[PRAAx] projectJet p F N A ≐ projectJet p F N B) :
    Γ ⊢[PRAAx] jetMap (composeBody projectBody packedEvalBody) N
        (pairT (pairT p F) (packedEvalData p G r T (basis p G one) F)) A ≐
      jetMap (composeBody projectBody packedEvalBody) N
        (pairT (pairT p F) (packedEvalData p G r T (basis p G one) F)) B :=
  jet_map_compose_congr projectBody packedEvalBody N (pairT p F) _ h

#print axioms jet_map_compose_at
#print axioms jet_map_compose
#print axioms jet_map_compose_congr
#print axioms tower_residue_of_projection

end LeanProofs.IPRA.Algebra.FiniteSeries
