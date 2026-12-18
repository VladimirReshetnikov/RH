import IPRADerivations.Foundations.SequenceImageArray
import IPRADerivations.Algebra.FiniteSeries.JetMapWordSums
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaHomAtom
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaCouplingTransfer

/-! # The coupling exponent is natural in the coefficient packet

The coupling exponent of a routed network is a double sum of coupling atoms
whose coefficients `Λ[i][j]` are elements of the coefficient packet. A
coefficient homomorphism `f` to a packet `(p, G, ρ, σ)` of prime modulus `p`
maps it to the same construction in the target packet, with the image
coefficients.

* `columnImage`, `arrayImage` (`Foundations/SequenceImageArray`): the entries of
  `Λ'` are the images under `f` of the entries of `Λ`, for the routes `i < r`
  and the indices `j < d`.
* `xi_word_row_hom`, `xi_words_hom`: the image of one row and of the whole
  double sum.
* `coupling_exponent_hom`: the statement for a routed network.
* `coupling_exponent_hom_array`: the same with the array of images
  `imageArray f Λ x r d` as the coefficients of the target, with no hypothesis
  on the coefficients.

`project_xi_words` is the case of the degree-one projection, where it reads
the image as an explicit double sum. Here no new sum is defined: the image is
the coupling exponent of the target packet. The residue map of a ramified
tower is such a homomorphism, with a residue field of any degree. -/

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
open LeanProofs.IPRA.Foundations.SequenceImageArray (columnImage arrayImage imageArray
  array_image_map)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The image of one row of the coupling exponent. -/
theorem xi_word_row_hom (f : PTm 2) (p d Q b m E T B Λ Λ' q F R S G ρ σ x r j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (perm : Γ ⊢[PRAAx] routes T B Q r)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] le one G) (hρ : Γ ⊢[PRAAx] lt ρ (pw p G))
    (hom : Γ ⊢[PRAAx] coeffHom f q F R S p G ρ σ x)
    (col : Γ ⊢[PRAAx] columnImage f Λ Λ' x r j) :
    let L := volume Q b m
    Γ ⊢[PRAAx] jetMap f (wordLength d L) x
        (wordTable d L q F (xiWordRow p d Q b m E T Λ q F r j)) ≐
      wordTable d L p G (xiWordRow p d Q b m E T Λ' p G r j) := by
  dsimp only
  unfold xiWordRow
  unfold columnImage at col
  refine jet_map_word_sum f xiEdgeBody q F R S p G ρ σ x d (volume Q b m) r _ _ hom ?_
  ipra_enter [hi] with [hp,perm,hq,hF,hR,hG,hρ,hom] using
    [subst_prime,subst_routes,subst_coeffHom,subst_volume,subst_xiWordData]
  have c := col.allOpen.wk.impE hi
  have site := (route_at _ _ _ _ _ perm hi).andE₁
  ipra_rw [xi_edge_at,xi_edge_at] using [subst_jetMap,subst_wordTable]
  refine (coupling_atom_hom f _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp site hq hF hR hG hρ
    hom).eqTrans ?_
  refine Prf.eqTrans ?_ (coupling_atom_power _ _ _ _ _ _ _ _ _ _ _ _ (Syn.shift σ) _ hp site
    hp.andE₁ hG hρ).eqSymm
  exact jet_act_congr _ _ _ _ _ c.eqSymm (.eqRefl _)

/-- The image of the whole double sum. -/
theorem xi_words_hom (f : PTm 2) (p d Q b m E T B Λ Λ' q F R S G ρ σ x r : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (perm : Γ ⊢[PRAAx] routes T B Q r)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] le one G) (hρ : Γ ⊢[PRAAx] lt ρ (pw p G))
    (hom : Γ ⊢[PRAAx] coeffHom f q F R S p G ρ σ x)
    (image : Γ ⊢[PRAAx] arrayImage f Λ Λ' x r d) :
    let L := volume Q b m
    Γ ⊢[PRAAx] jetMap f (wordLength d L) x
        (wordTable d L q F (xiWords p d Q b m E T Λ q F r)) ≐
      wordTable d L p G (xiWords p d Q b m E T Λ' p G r) := by
  dsimp only
  unfold xiWords
  unfold arrayImage at image
  refine jet_map_word_sum f xiPowerBody q F R S p G ρ σ x d (volume Q b m) d _ _ hom ?_
  ipra_enter [hj] with [hp,perm,hq,hF,hR,hG,hρ,hom] using
    [subst_prime,subst_routes,subst_coeffHom,subst_volume,subst_xiWordData]
  ipra_rw [xi_power_at,xi_power_at] using [subst_jetMap,subst_wordTable]
  exact xi_word_row_hom f _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp perm hq hF hR hG hρ hom
    (image.allOpen.wk.impE hj)

/-- A coefficient homomorphism to a packet of modulus `p` maps the coupling exponent of a routed
network to the coupling exponent of the target packet with the image coefficients. -/
theorem coupling_exponent_hom (a : FamilyNetwork n) (f : PTm 2)
    (b d q F R S G ρ σ x Λ Λ' : PTm n)
    (hp : Γ ⊢[PRAAx] prime a.p) (perm : Γ ⊢[PRAAx] a.permutation)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] le one G) (hρ : Γ ⊢[PRAAx] lt ρ (pw a.p G))
    (hom : Γ ⊢[PRAAx] coeffHom f q F R S a.p G ρ σ x)
    (image : Γ ⊢[PRAAx] arrayImage f Λ Λ' x a.r d) :
    let L := volume a.Q b a.m
    Γ ⊢[PRAAx] jetMap f (wordLength d L) x
        (wordTable d L q F (couplingExponent a b d q F Λ)) ≐
      wordTable d L a.p G (couplingExponent a b d a.p G Λ') :=
  xi_words_hom f a.p d a.Q b a.m a.edges a.forward a.inverse Λ Λ' q F R S G ρ σ x a.r
    hp perm hq hF hR hG hρ hom image

/-- The image of the coupling exponent, with the array of images as the coefficients. -/
theorem coupling_exponent_hom_array (a : FamilyNetwork n) (f : PTm 2)
    (b d q F R S G ρ σ x Λ : PTm n)
    (hp : Γ ⊢[PRAAx] prime a.p) (perm : Γ ⊢[PRAAx] a.permutation)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] le one G) (hρ : Γ ⊢[PRAAx] lt ρ (pw a.p G))
    (hom : Γ ⊢[PRAAx] coeffHom f q F R S a.p G ρ σ x) :
    let L := volume a.Q b a.m
    Γ ⊢[PRAAx] jetMap f (wordLength d L) x
        (wordTable d L q F (couplingExponent a b d q F Λ)) ≐
      wordTable d L a.p G (couplingExponent a b d a.p G (imageArray f Λ x a.r d)) :=
  coupling_exponent_hom a f b d q F R S G ρ σ x Λ _ hp perm hq hF hR hG hρ hom
    (array_image_map f Λ x a.r d)

#print axioms xi_word_row_hom
#print axioms coupling_exponent_hom_array
#print axioms xi_words_hom
#print axioms coupling_exponent_hom

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
