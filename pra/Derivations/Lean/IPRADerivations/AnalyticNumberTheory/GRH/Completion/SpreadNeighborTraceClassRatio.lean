import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassMobius

/-! Keep the totient quotient cleared during the trace calculation.
All updates below are integer identities, so the simple-prime sign
change does not require a modulus or a rational division. -/

set_option autoImplicit false
set_option maxHeartbeats 145000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborCyclotomic

open_ipra
open LeanProofs.IPRA.Analysis

open SourceCoefficientReductionSignedScalar (signed signed_congr_parts subst_signed)
open LeanProofs.IPRA.Foundations
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.FilteredEnumeration (rank rank_zero rank_succ sel_spec sel_rank)
open LeanProofs.IPRA.AnalyticNumberTheory.EulerProduct (eB inst2_e pB F₁ F₂ PP inst2_pB inst2_F₁ inst2_F₂)
open LeanProofs.IPRA.AnalyticNumberTheory.FactorVector (R R_succ subst_R subst_val)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (isP isP_01 prime_of_isP val val_dvd val_not_dvd val_eq_succ_pred_of_dvd)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)

variable {n : ℕ} {Γ : List (Fm PTm n)} {i k p q : PTm n}

open LeanProofs.IPRA.DiophantineNumberTheory.Coprime
open LeanProofs.IPRA.AnalyticNumberTheory.ValuationAdd (dvd_of_le_val le_val_of_dvd)
open SpreadNeighborIdeal (step subst_step)
open SourceCoefficientReductionSignedScalar (signed_congr signed_mul signed_zero)
open LeanProofs.IPRA.AnalyticNumberTheory.Mobius (muP muN om sq)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalSyntheticDivision (qmul_congr)

variable {e d g : PTm n}

open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianReciprocalHorner (qmul_associative)
open SpreadNeighborDeterminantScaling (natural_mul)

def ratio (z a b r s : PTm n) :=
  qmul (signed a zero) z ≐ signed (b*r) (b*s)

ipra_subst ratio [subst_signed,subst_qmul]

variable {z a b r s u v : PTm n}

private theorem switch (a b c : PTm n) :
    Γ ⊢[PRAAx] qmul a (qmul b c) ≐ qmul b (qmul a c) :=
  (qmul_associative _ _ _).eqSymm.eqTrans
    ((qmul_congr (qmul_commutative a b) (.eqRefl _)).eqTrans (qmul_associative _ _ _))

theorem ratio_keep (t : PTm n) (h : Γ ⊢[PRAAx] ratio z a b r s) :
    Γ ⊢[PRAAx] ratio (qmul z (signed t zero)) a (b*t) r s := by
  refine (qmul_associative _ _ _).eqSymm.eqTrans ((qmul_congr h (.eqRefl _)).eqTrans
    ((signed_mul _ _ _ _).eqTrans ?_))
  exact signed_congr (by ipra_ring)

theorem ratio_flip (u v : PTm n) (h : Γ ⊢[PRAAx] ratio z a b r s) :
    Γ ⊢[PRAAx] ratio (qmul z (signed zero u)) (a*v) (b*(u*v)) s r := by
  refine (qmul_congr (natural_mul _ _).eqSymm (.eqRefl _)).eqTrans
    ((qmul_associative _ _ _).eqTrans ((switch (signed a zero) (signed v zero) _).eqTrans ?_))
  refine (qmul_congr (.eqRefl _) ((qmul_associative _ _ _).eqSymm.eqTrans
    ((qmul_congr h (.eqRefl _)).eqTrans (signed_mul _ _ _ _)))).eqTrans
    ((signed_mul _ _ _ _).eqTrans ?_)
  exact signed_congr (by ipra_ring)

theorem ratio_zero (z a b : PTm n) :
    Γ ⊢[PRAAx] ratio (qmul z (signed zero zero)) a b zero zero := by
  unfold ratio
  have e : Γ ⊢[PRAAx] qmul z (signed zero zero) ≐ GaussianRationalHorner.qzero :=
    (qmul_congr (.eqRefl z) signed_zero).eqTrans (GaussianRationalSyntheticDivision.qmul_zero_right z)
  refine (qmul_congr (.eqRefl _) e).eqTrans
    ((GaussianRationalSyntheticDivision.qmul_zero_right _).eqTrans (Prf.eqSymm ?_))
  exact (signed_congr_parts (mul_zero b) (mul_zero b)).eqTrans signed_zero

theorem ratio_initial (q k d : PTm n) :
    Γ ⊢[PRAAx] ratio (ramanujan primeList powerList zero q k zero)
      (degree primeList powerList zero d) (degree primeList powerList zero q)
      (muP zero d) (muN zero d) := by
  have b : Γ ⊢[PRAAx] om zero d ≐ zero := sum_zero _ _
  have c : Γ ⊢[PRAAx] sq zero d ≐ zero := sum_zero _ _
  have x : Γ ⊢[PRAAx] muP zero d ≐ one := by
    unfold muP
    ipra_rw [b,c,rem_zero,eqb_of_eq (.eqRefl zero),one_mul]
  have y : Γ ⊢[PRAAx] muN zero d ≐ zero := by
    unfold muN
    ipra_rw [b,rem_zero,eqb_of_ne Mobius.zero_ne_one',mul_zero]
  have m (a : PTm n) : Γ ⊢[PRAAx] degree primeList powerList zero a ≐ one := prod_zero _ _
  ipra_rw [ramanujan_zero,m q,m d,x,y] using [subst_ratio]
  unfold ratio
  ipra_rw [one_mul,one_mul] using [subst_signed]
  exact (qmul_congr (.eqRefl _) SourceCoefficientReductionSignedScalar.signed_one.eqSymm).eqTrans
    ((natural_mul _ _).eqTrans (signed_congr_parts (one_mul _) (.eqRefl _)))

#print axioms ratio_keep
#print axioms ratio_flip
#print axioms ratio_zero
#print axioms ratio_initial

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborCyclotomic
