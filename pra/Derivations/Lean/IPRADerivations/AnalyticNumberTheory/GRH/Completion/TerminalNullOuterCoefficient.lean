import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullOuterFactors

/-! Compute the full coefficient with height-indexed source rows X
and a fixed partner row j in Y. Mixed heights contribute multiples
of p. At a pure height the entire code is the inner coefficient. -/

set_option autoImplicit false
set_option maxHeartbeats 1730000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Foundations.MasterCertificate
  (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthResidueAdd (sumVector subst_sumVector)
open HeckeColengthResidueSums (scalarVector subst_scalarVector)
open TerminalFillingKronecker (totalDegree)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}
def outerTerm (p D S H A X Y N j k : PTm n) :=
  liftMul p D S H (outerMonomial p D S H A X N k) (cell Y j k)
ipra_subst outerTerm

def addOuterTerm (p D S H A X Y N j k Z : PTm n) :=
  let P := liftPacket p D S H
  sumVector (modulus P) (width P) Z (outerTerm p D S H A X Y N j k)
ipra_subst addOuterTerm [subst_sumVector,subst_liftPacket,subst_outerTerm,width,modulus]

private def outerContractionData (p D S H A X Y N j : PTm n) :=
  pairT (pairT (pairT p D) (pairT S H)) (pairT A (pairT (pairT X N) (pairT Y j)))

private def outerContractionBase : PTm 1 :=
  let a := fstT (var 0)
  liftZero (fstT (fstT a)) (sndT (fstT a)) (sndT (sndT a))

private def outerContractionNext : PTm 3 :=
  let a := fstT (var 2)
  let b := sndT (var 2)
  let c := sndT b
  addOuterTerm (fstT (fstT a)) (sndT (fstT a)) (fstT (sndT a)) (sndT (sndT a)) (fstT b)
    (fstT (fstT c)) (fstT (sndT c)) (sndT (fstT c)) (sndT (sndT c)) (var 0) (var 1)

def outerContraction (p D S H A X Y N j m : PTm n) :=
  ap2 (rec2 outerContractionBase outerContractionNext) m (outerContractionData p D S H A X Y N j)
ipra_subst outerContraction [outerContractionData]

theorem outer_contraction_zero (p D S H A X Y N j : PTm n) :
    Γ ⊢[PRAAx] outerContraction p D S H A X Y N j zero ≐ liftZero p D H := by
  refine (rec2_zero outerContractionBase outerContractionNext (outerContractionData p D S H A X Y N j)).eqTrans ?_
  ipra_eval [outerContractionData,outerContractionBase,subst_liftZero]

theorem outer_contraction_next (p D S H A X Y N j k : PTm n) :
    Γ ⊢[PRAAx] outerContraction p D S H A X Y N j (succ k) ≐
      addOuterTerm p D S H A X Y N j k (outerContraction p D S H A X Y N j k) := by
  refine (rec2_succ outerContractionBase outerContractionNext k (outerContractionData p D S H A X Y N j)).eqTrans ?_
  change Γ ⊢[PRAAx] inst3 outerContractionNext k (outerContraction p D S H A X Y N j k) (outerContractionData p D S H A X Y N j) ≐ _
  ipra_eval [outerContractionData,outerContractionNext,subst_addOuterTerm]

theorem outer_contraction_pure (p F S H e C X Y N i j m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (degree : Γ ⊢[PRAAx] outerDegree C N ≐ pw p e)
    (pure : Γ ⊢[PRAAx] pureAt (heightDegrees C N) N (pw p e) i) :
    Γ ⊢[PRAAx] outerContraction p F S H C X Y N j m ≐
      contraction p F S H (entry C (succ i)) (entry X (succ i)) Y (succ i) j m := by
  ipra_induct m using [subst_outerContraction,subst_contraction,subst_entry]
  · exact (outer_contraction_zero _ _ _ _ _ _ _ _ _).eqTrans
      (contraction_zero _ _ _ _ _ _ _ _ _).eqSymm
  · ipra_step [ih] with [hp,degree,pure] using [Fermat.subst_prime,subst_outerDegree,pw,
      subst_pureAt,subst_heightDegrees,subst_outerContraction,subst_contraction,subst_entry]
    ipra_scope k sh Δ shifting [p,F,S,H,e,C,X,N,i]
    refine (outer_contraction_next _ _ _ _ _ _ _ _ _ _).eqTrans (Prf.eqTrans ?_
      (contraction_next _ _ _ _ _ _ _ _ _ _).eqSymm)
    dsimp only [addOuterTerm,addMonomialTerm,outerTerm,monomialTerm]
    ipra_rw [ih,outer_monomial_pure p' F' S' H' e' C' X' N' k i' hp degree pure] using
      [subst_sumVector,subst_liftMul]

def outerCoefficient (p F S H C X Y N j m : PTm n) :=
  scalarVector (pw p (succ H)) F (outerScale C N) (outerContraction p F S H C X Y N j m)
ipra_subst outerCoefficient

theorem outer_coefficient_mixed (p F S H C X Y N j m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (mixed : Γ ⊢[PRAAx] dvd p (multinomial (heightDegrees C N) N)) :
    Γ ⊢[PRAAx] multiple p F (outerCoefficient p F S H C X Y N j m) :=
  scalar_multiple _ _ _ _ _ hp (.orI₁ (outer_scale_mixed _ _ _ hp mixed))

theorem outer_coefficient_pure (p F S H e C X Y N i j m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (degree : Γ ⊢[PRAAx] outerDegree C N ≐ pw p e)
    (pure : Γ ⊢[PRAAx] pureAt (heightDegrees C N) N (pw p e) i)
    (oneCoeff : Γ ⊢[PRAAx] multinomial (heightDegrees C N) N ≐ one) :
    Γ ⊢[PRAAx] outerCoefficient p F S H C X Y N j m ≐
      couplingCoefficient p F S H (entry C (succ i)) (entry X (succ i)) Y (succ i) j m := by
  unfold outerCoefficient couplingCoefficient liftWeighted
  ipra_rw [outer_scale_pure _ _ _ _ _ hp degree pure oneCoeff,
    outer_contraction_pure p F S H e C X Y N i j m hp degree pure] using [subst_scalarVector]

#print axioms outer_contraction_zero
#print axioms outer_contraction_next
#print axioms outer_contraction_pure
#print axioms outer_coefficient_mixed
#print axioms outer_coefficient_pure

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
