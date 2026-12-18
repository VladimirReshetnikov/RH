import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaProjectNetwork
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaCouplingTransfer
import IPRADerivations.Algebra.FiniteSeries.ShiftedSquareRoot

/-! # The coupling exponent in a packet of prime modulus

`project_xi_words` reads the projection of the coupling exponent from a
parameter packet of modulus `p^(2d)` as the explicit double sum
`projectedCoupling`, whose terms are scalar actions on Frobenius powers of
routed sums. That sum does not involve the relation of the packet.

Here the same reading is proved with no projection, for the coupling exponent
computed in any packet of modulus `p` and width `I`:

* `degree_list_reduced`: a packed occurrence list depends on its coefficient
  only through its reduction.
* `prime_atom_projected`, `prime_row_projected`, `prime_words_projected`: the
  word table of an atom, of a row and of the whole double sum, computed with
  modulus `p`, is the projected atom, row and coupling.
* `prime_exponent_projected`: the statement for a routed network.

So a statement about the coupling exponent of a residue packet, of a residue
field of any degree, is a statement about `projectedCoupling` at the width of
that packet, the object that `network_resolution` resolves for an arbitrary
monic relation. -/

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

/-- A packed occurrence list depends on its coefficient only through its reduction. -/
theorem degree_list_reduced (d U q F P V h : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] degreeList d U q F P V h ≐ degreeList d U q F P (scalarVector q F one V) h := by
  unfold degreeList
  refine eval_occurrences_congr degreeAddress listVector degreeAddress listVector q F
    (wordLength d U) (count P) _ _ ?_
  ipra_enter [_hi] with [hq] using [subst_count,subst_listData,subst_scalarVector]
  refine .andI ((degree_address_at _ _ _ _ _ _ _ _).eqTrans
    (degree_address_at _ _ _ _ _ _ _ _).eqSymm) ?_
  refine (list_vector_at _ _ _ _ _ _ _ _).eqTrans
    (Prf.eqTrans ?_ (list_vector_at _ _ _ _ _ _ _ _).eqSymm)
  exact (FiniteSeries.one_scaled _ _ one _ hq).eqSymm

/-- In a packet of modulus `p` the word table of a coupling atom is the projected atom. -/
theorem prime_atom_projected (p d Q b m T B e j I V : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (perm : Γ ⊢[PRAAx] siteMap T B Q) (hI : Γ ⊢[PRAAx] le one I) :
    let L := volume Q b m
    Γ ⊢[PRAAx] wordTable d L p I (couplingAtom p d Q b m T e j p I V) ≐
      projectedAtom p d Q b m T e j I V := by
  dsimp only
  have pos := le_trans Common.one_le_two hp.andE₁
  refine (degree_list_atom p d Q b m T B e j p I V hp perm pos).eqTrans ?_
  refine (degree_list_reduced d (volume Q b m) p I _ V _ pos).eqTrans ?_
  refine (degree_list_atom p d Q b m T B e j p I _ hp perm pos).eqSymm.eqTrans ?_
  exact coupling_atom_power p d Q b m T B e j p I zero zero _ hp perm hp.andE₁ hI (pw_one_le pos I)

/-- The word table of one row, computed with modulus `p`, is the projected row. -/
theorem prime_row_projected (p d Q b m E T B Λ I r j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (perm : Γ ⊢[PRAAx] routes T B Q r) (hI : Γ ⊢[PRAAx] le one I) :
    let L := volume Q b m
    Γ ⊢[PRAAx] wordTable d L p I (xiWordRow p d Q b m E T Λ p I r j) ≐
      projectedRow p d Q b m E T Λ I r j := by
  dsimp only
  unfold xiWordRow projectedRow
  refine (word_table_sum xiEdgeBody d (volume Q b m) p I r _).eqTrans ?_
  refine jet_sum_congr _ _ _ _ _ _ _ _ ?_
  ipra_enter [hi] with [hp,perm,hI] using
    [subst_prime,subst_routes,subst_volume,subst_xiWordData,subst_wordLiftData]
  refine (word_lift_at xiEdgeBody _ _ _ _ _ _).eqTrans ?_
  ipra_rw [xi_edge_at,projected_edge_at] using [subst_wordTable]
  exact prime_atom_projected _ _ _ _ _ _ _ _ _ _ _ hp (route_at _ _ _ _ _ perm hi).andE₁ hI

/-- The word table of the whole double sum, computed with modulus `p`, is the projected
coupling. -/
theorem prime_words_projected (p d Q b m E T B Λ I r : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (perm : Γ ⊢[PRAAx] routes T B Q r) (hI : Γ ⊢[PRAAx] le one I) :
    let L := volume Q b m
    Γ ⊢[PRAAx] wordTable d L p I (xiWords p d Q b m E T Λ p I r) ≐
      projectedCoupling p d Q b m E T Λ I r := by
  dsimp only
  unfold xiWords projectedCoupling
  refine (word_table_sum xiPowerBody d (volume Q b m) p I d _).eqTrans ?_
  refine jet_sum_congr _ _ _ _ _ _ _ _ ?_
  ipra_enter [_hj] with [hp,perm,hI] using
    [subst_prime,subst_routes,subst_volume,subst_xiWordData,subst_wordLiftData]
  refine (word_lift_at xiPowerBody _ _ _ _ _ _).eqTrans ?_
  ipra_rw [xi_power_at,projected_power_at] using [subst_wordTable]
  exact prime_row_projected _ _ _ _ _ _ _ _ _ _ _ _ hp perm hI

/-- The coupling exponent of a routed network in a packet of modulus `p` is the projected
coupling at the width of the packet. -/
theorem prime_exponent_projected (a : FamilyNetwork n) (b d I Λ : PTm n)
    (hp : Γ ⊢[PRAAx] prime a.p) (perm : Γ ⊢[PRAAx] a.permutation)
    (hI : Γ ⊢[PRAAx] le one I) :
    let L := volume a.Q b a.m
    Γ ⊢[PRAAx] wordTable d L a.p I (couplingExponent a b d a.p I Λ) ≐
      projectedCoupling a.p d a.Q b a.m a.edges a.forward Λ I a.r :=
  prime_words_projected a.p d a.Q b a.m a.edges a.forward a.inverse Λ I a.r hp perm hI

#print axioms degree_list_reduced
#print axioms prime_atom_projected
#print axioms prime_row_projected
#print axioms prime_words_projected
#print axioms prime_exponent_projected

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
