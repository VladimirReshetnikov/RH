import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorMomentNetwork

/-! Read divisibility of a visibly natural moment at the integer
numerator. A unit coordinate then survives at every lift precision. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorMoment

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open SpreadCodedPAdicIntegrality (sDivisible sDivisible_congr)
open GaussianRationalSyntheticBounds (natCode natCode_represents)
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_congr zabs_ofNat)
open RationalSupMetric (numeratorOf)
open RationalIntegerNormalization (normalize_unit_denominator)
open HeckeColengthResidueUnitSearch (coordinateVector coordinate_vector_at)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem numerator_nat (x : PTm n) :
    Γ ⊢[PRAAx] zabs (numeratorOf (natCode x)) ≐ x := by
  refine Prf.eqTrans ?_ (zabs_ofNat _)
  apply zabs_congr
  have e := ZT.toZ_eq (natCode_represents (Γ := Γ) x)
  have d := natEq (normalize_unit_denominator (Γ := Γ) (ZT.ofNat x))
  simp only [natCode,ZT.toZ_mul,ZT.toZ_ofNat,d,Q.mk_one,map_one,_root_.mul_one] at e
  rw [ZT.toZ_ofNat]
  exact e.symm

theorem reflect (p k z x : PTm n) (h : Γ ⊢[PRAAx] z ≐ visibleNat x)
    (hd : Γ ⊢[PRAAx] sDivisible p k (fstT z)) :
    Γ ⊢[PRAAx] rem x (pw p k) ≐ zero :=
  dvd_congr (numerator_nat x) (sDivisible_congr p k
    ((congrFst h).eqTrans (natural_real _)) hd).andE₂

theorem unit_survives (p F H i : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hi : Γ ⊢[PRAAx] lt i F) :
    Γ ⊢[PRAAx] neg (rem (entry (coordinateVector F i) i) (pw p (succ H)) ≐ zero) := by
  have hit := (coordinate_vector_at F i i hi).eqTrans (eqb_of_eq (.eqRefl _))
  have large := le_trans hp.andE₁ (le_base_pw (Common.one_le_succ H))
  exact .impI ((ValuationMul.not_dvd_one large).wk.impE (dvd_congr hit.wk Prf.hyp0))

#print axioms numerator_nat
#print axioms reflect
#print axioms unit_survives

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorMoment
