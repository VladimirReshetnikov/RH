import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaProjectAtom
import IPRADerivations.Algebra.FiniteSeries.HenselRootsAndUnits

/-! # The image of a coupling atom under a coefficient homomorphism

`project_atom` reads the projection of a coupling atom to the truncated
parameter packet as one scalar action on a power of a routed sum. Two of its
three steps (`degree_list_atom`, `coupling_atom_power`) hold in every packet.
The middle step, `project_degree_list`, is stated for the projection only.

* `degree_list_hom`: every coefficient homomorphism maps a packed occurrence
  list to the list with the image coefficient; the addresses do not change.
* `coupling_atom_hom`: for a coefficient homomorphism `f` to a packet
  `(p, G, r, T)` whose modulus is the prime `p`, the image of the word table
  of a coupling atom with coefficient `Z` is the action of `f Z` on the
  `p^j`-th power of the routed sum computed in `(p, G, r, T)`.

With the residue map of a ramified tower as `f` this is the projection of an
atom to the residue packet `(ℤ/p)[y]/(f₀(y)^I)`, whose residue field has any
degree. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra
open Coefficients
open Primes (prime)
open Fermat (subst_prime)
open MinorSubst (volume subst_volume)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open HeckeColengthResidueSums (scalarVector subst_scalarVector)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- A coefficient homomorphism maps a packed occurrence list to the list with the image
coefficient. -/
theorem degree_list_hom (f : PTm 2) (q F R S p G r T x d U P V h : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hp : Γ ⊢[PRAAx] le two p) (hG : Γ ⊢[PRAAx] le one G) (hr : Γ ⊢[PRAAx] lt r (pw p G))
    (hom : Γ ⊢[PRAAx] coeffHom f q F R S p G r T x) :
    Γ ⊢[PRAAx] jetMap f (wordLength d U) x (degreeList d U q F P V h) ≐
      degreeList d U p G P (inst2 f V x) h := by
  letI : UnitalCoefficients :=
    ⟨fun q F R S A hq hF hR => MonicCoefficients.monic_unit_action q F R S A hq hF hR⟩
  unfold degreeList
  refine jet_map_occurrences f degreeAddress listVector degreeAddress listVector
    q F R S p G r T x (wordLength d U) (count P)
    (listData d U q F P V h) (listData d U p G P (inst2 f V x) h) hom ?_ ?_
  · ipra_enter [_hj] using [subst_count,subst_listData,subst_inst2]
    exact (degree_address_at _ _ _ _ _ _ _ _).eqTrans (degree_address_at _ _ _ _ _ _ _ _).eqSymm
  · ipra_enter [_hj] with [hq,hF,hR,hp,hG,hr,hom] using
      [subst_count,subst_listData,subst_inst2,subst_coeffHom]
    refine (congrInst2 f (list_vector_at _ _ _ _ _ _ _ _) (.eqRefl _)).eqTrans
      (Prf.eqTrans ?_ (list_vector_at _ _ _ _ _ _ _ _).eqSymm)
    exact coeff_map_scale_of_hom f _ _ _ _ _ _ _ _ _ one _ hq hF hR hp hG hr hom

/-- The image of a coupling atom under a coefficient homomorphism to a packet of modulus `p` is
one action on a power of a routed sum. -/
theorem coupling_atom_hom (f : PTm 2) (p d Q b m T' B e j q F R S G r T x Z : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (perm : Γ ⊢[PRAAx] siteMap T' B Q)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] le one G) (hr : Γ ⊢[PRAAx] lt r (pw p G))
    (hom : Γ ⊢[PRAAx] coeffHom f q F R S p G r T x) :
    let L := volume Q b m
    let N := wordLength d L
    let routed := degreeList d L p G (gammaWords d Q b m T' (pw p e))
      (unit (monicPacket p G r T)) (pw p e + one)
    Γ ⊢[PRAAx] jetMap f N x (wordTable d L q F (couplingAtom p d Q b m T' e j q F Z)) ≐
      jetAct p G r T N (inst2 f Z x) (jetPower p G r T N routed (pw p j)) := by
  dsimp only
  have hq1 := le_trans Common.one_le_two hq
  have hp2 := hp.andE₁
  have pos := le_trans Common.one_le_two hp2
  refine (jet_map_congr f _ _ (degree_list_atom p d Q b m T' B e j q F Z hp perm hq1)).eqTrans ?_
  refine (degree_list_hom f q F R S p G r T x d (volume Q b m) _ Z _ hq hF hR hp2 hG hr
    hom).eqTrans ?_
  refine (degree_list_atom p d Q b m T' B e j p G (inst2 f Z x) hp perm pos).eqSymm.eqTrans ?_
  exact coupling_atom_power p d Q b m T' B e j p G r T (inst2 f Z x) hp perm hp2 hG hr

#print axioms degree_list_hom
#print axioms coupling_atom_hom

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
