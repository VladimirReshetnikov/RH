import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMonomialProduct
import IPRADerivations.Foundations.KroneckerSubstitution

/-! Evaluate a word of multiplicities by an actual product of powers
in the prescribed lifted algebra. A bound on the weighted degree
suffices, including on indices with zero multiplicity. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 6600

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open HeckeColengthResidueUnitSearch (coordinateVector subst_coordinateVector)
open TerminalFillingKronecker (weightedCounts subst_weightedCounts)
open private weightedCountsBody weighted_counts_body_at from IPRADerivations.Foundations.KroneckerSubstitution
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def powersData (p F S H A x : PTm n) :=
  pairT (pairT (pairT p F) (pairT S H)) (pairT A x)
ipra_subst powersData

def powersBody (w : PTm 2) : PTm 2 :=
  let q := fstT (fstT (var 1))
  let z := sndT (fstT (var 1))
  let r := sndT (var 1)
  liftPower (fstT q) (sndT q) (fstT z) (sndT z)
    (coordinateVector (sndT q) (inst2 w (var 0) (sndT r))) (entry (fstT r) (var 0))

theorem powers_body_at (w : PTm 2) (p F S H A x i : PTm n) :
    Γ ⊢[PRAAx] inst2 (powersBody w) i (powersData p F S H A x) ≐
      liftPower p F S H (coordinateVector F (inst2 w i x)) (entry A i) := by
  ipra_eval [powersBody,powersData,subst_liftPower,subst_coordinateVector,subst_inst2,subst_entry]
  have r : Γ ⊢[PRAAx] sndT (sndT (powersData p F S H A x)) ≐ x :=
    (snd_pair _ _).sndE
  have e := monomial_congr F (congrInst2 w (.eqRefl i) r)
  change Γ ⊢[PRAAx] liftPower p F S H (coordinateVector F (inst2 w i
    (sndT (sndT (powersData p F S H A x))))) (entry A i) ≐ _
  ipra_rw [e] using [subst_liftPower]

def monomialPowers (w : PTm 2) (p F S H A x N : PTm n) :=
  liftedProduct (powersBody w) p F S H N (powersData p F S H A x)
ipra_subst monomialPowers [subst_liftedProduct,subst_powersData]

theorem monomial_powers (w : PTm 2) (p F S H A x N : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (low : Γ ⊢[PRAAx] lt (weightedCounts w A x N) F) :
    Γ ⊢[PRAAx] monomialPowers w p F S H A x N ≐ coordinateVector F (weightedCounts w A x N) := by
  apply lifted_product_monomial (powersBody w) (weightedCountsBody w) p F S H N _ _ hp low
  unfold monomialFactors
  ipra_enter [hi] with [hp,low] using [Fermat.subst_prime,subst_powersData,subst_weightedCounts]
  ipra_scope i sh Δ shifting [p,F,S,H,A,x,N]
  have last := (weighted_counts_body_at (Γ := Δ) w A' x' i).eqTrans (mul_comm _ _)
  have sub := sum_term_le (weightedCountsBody w) (x := pairT A' x') hi
  have fits := lt_congr last (.eqRefl _) (lt_of_le_of_lt sub low)
  exact (powers_body_at w p' F' S' H' A' x' i).eqTrans
    ((lift_power_monomial p' F' S' H' _ _ hp fits).eqTrans (monomial_congr F' last.eqSymm))

#print axioms powers_body_at
#print axioms monomial_powers

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
