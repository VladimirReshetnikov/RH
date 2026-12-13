import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMultinomialSelect

/-! The column contraction occurring in the multinomial expansion
of the coupling. At a pure vector the sum is the lifted pairing. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7600

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthResidueAdd (sumVector subst_sumVector)
open HeckeColengthResidueSums (scalarVector subst_scalarVector scalar_vector_at)
open HeckeColengthPrimePrecision (rem_of_multiple_precision)
open TerminalFillingKronecker (totalDegree)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def monomialTerm (p D S H A X Y N j k : PTm n) :=
  liftMul p D S H (liftMonomial p D S H X k A N) (cell Y j k)
ipra_subst monomialTerm

def addMonomialTerm (p D S H A X Y N j k Z : PTm n) :=
  let P := liftPacket p D S H
  sumVector (modulus P) (width P) Z (monomialTerm p D S H A X Y N j k)
ipra_subst addMonomialTerm [subst_sumVector,subst_liftPacket,subst_monomialTerm,width,modulus]

private def contractionData (p D S H A X Y N j : PTm n) :=
  pairT (pairT (pairT p D) (pairT S H)) (pairT A (pairT (pairT X N) (pairT Y j)))

private def contractionBase : PTm 1 :=
  let a := fstT (var 0)
  liftZero (fstT (fstT a)) (sndT (fstT a)) (sndT (sndT a))

private def contractionNext : PTm 3 :=
  let a := fstT (var 2)
  let b := sndT (var 2)
  let c := sndT b
  addMonomialTerm (fstT (fstT a)) (sndT (fstT a)) (fstT (sndT a)) (sndT (sndT a)) (fstT b)
    (fstT (fstT c)) (fstT (sndT c)) (sndT (fstT c)) (sndT (sndT c)) (var 0) (var 1)

def contraction (p D S H A X Y N j m : PTm n) :=
  ap2 (rec2 contractionBase contractionNext) m (contractionData p D S H A X Y N j)
ipra_subst contraction [contractionData]

theorem contraction_zero (p D S H A X Y N j : PTm n) :
    Γ ⊢[PRAAx] contraction p D S H A X Y N j zero ≐ liftZero p D H := by
  refine (rec2_zero contractionBase contractionNext (contractionData p D S H A X Y N j)).eqTrans ?_
  ipra_eval [contractionData,contractionBase,subst_liftZero]

theorem contraction_next (p D S H A X Y N j k : PTm n) :
    Γ ⊢[PRAAx] contraction p D S H A X Y N j (succ k) ≐
      addMonomialTerm p D S H A X Y N j k (contraction p D S H A X Y N j k) := by
  refine (rec2_succ contractionBase contractionNext k (contractionData p D S H A X Y N j)).eqTrans ?_
  change Γ ⊢[PRAAx] inst3 contractionNext k (contraction p D S H A X Y N j k) (contractionData p D S H A X Y N j) ≐ _
  ipra_eval [contractionData,contractionNext,subst_addMonomialTerm]

theorem contraction_pure (p D S H e X Y A N i j m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (degree : Γ ⊢[PRAAx] totalDegree A N ≐ pw p e)
    (h : Γ ⊢[PRAAx] pureAt A N (pw p e) i) :
    Γ ⊢[PRAAx] contraction p D S H A X Y N j m ≐ liftPairing p D S H e X Y i j m := by
  ipra_induct m using [subst_contraction,subst_liftPairing]
  · exact (contraction_zero _ _ _ _ _ _ _ _ _).eqTrans (lift_pairing_zero _ _ _ _ _ _ _ _ _).eqSymm
  · ipra_step [ih] with [hp,degree,h] using [Fermat.subst_prime,totalDegree,pw,
      subst_pureAt,subst_contraction,subst_liftPairing]
    ipra_scope k sh Δ shifting [p,D,S,H,X,Y,A,N,e,i]
    refine (contraction_next _ _ _ _ _ _ _ _ _ _).eqTrans (Prf.eqTrans ?_
      (lift_pairing_next _ _ _ _ _ _ _ _ _ _).eqSymm)
    dsimp only [addMonomialTerm,addTerm,monomialTerm,liftPairedTerm]
    ipra_rw [ih,lift_monomial_pure p' D' S' H' X' k A' N' e' i' hp degree h] using
      [subst_sumVector,subst_liftMul]

#print axioms contraction_zero
#print axioms contraction_next
#print axioms contraction_pure

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
