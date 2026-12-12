import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborIntegralDeterminant
import IPRADerivations.Analysis.LinearAlgebra.Determinants.SpecialMatrices.GaussianScalarIdentityDeterminant

/-! Replace column t of the identity by column j of G. The
identity-permutation term of the resulting determinant is the
canonical recoding of G[t,j], including at the first and last
possible positions of the replacement. -/

set_option autoImplicit false
set_option maxHeartbeats 185000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborCramerColumn

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_zero sel_one)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit_bound)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (delta subst_delta)
open GaussianRationalSyntheticDivision (qone subst_qone qmul_congr)
open GaussianRationalFiniteProduct (qprod product_index_congr product_split product_succ
  offset_at raw_one_left)
open GaussianRationalProductAlgebra (product_one_of_terms)
open GaussianTranslatedNonconstant (recode recode_canonical)
open GaussianScalarDeterminant (rawProduct factorData subst_factorData factorBody factor_body_at)
open GaussianScalarIdentityDeterminant (identityWord subst_identityWord identity_digit)
open SpreadNeighborPartMatrix (table subst_table at_cell)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N t i k : PTm n}

def body : PTm 2 :=
  let i := fstT (var 1)
  let y := sndT (var 1)
  let G := fstT y
  let t := fstT (sndT y)
  let j := sndT (sndT y)
  sel (eqb (var 0) t) (cell G i j) (delta i (var 0))

def replace (G N t j : PTm n) := table body N (pairT G (pairT t j))

ipra_subst replace [subst_table]

theorem lookup (G t j : PTm n) (hi : Γ ⊢[PRAAx] lt i N) (hk : Γ ⊢[PRAAx] lt k N) :
    Γ ⊢[PRAAx] cell (replace G N t j) i k ≐ sel (eqb k t) (cell G i j) (delta i k) := by
  refine (at_cell body _ hi hk).eqTrans ?_
  ipra_eval [body,sel,subst_cell,subst_delta]

theorem hit (G j : PTm n) (hi : Γ ⊢[PRAAx] lt i N) (ht : Γ ⊢[PRAAx] lt t N) :
    Γ ⊢[PRAAx] cell (replace G N t j) i t ≐ cell G i j :=
  (lookup _ _ _ hi ht).eqTrans (sel_one (eqb_of_eq (.eqRefl _)))

theorem miss (G j : PTm n) (hi : Γ ⊢[PRAAx] lt i N) (hk : Γ ⊢[PRAAx] lt k N)
    (h : Γ ⊢[PRAAx] neg (k ≐ t)) :
    Γ ⊢[PRAAx] cell (replace G N t j) i k ≐ delta i k :=
  (lookup _ _ _ hi hk).eqTrans (sel_zero (eqb_of_ne h))

theorem ordinary_factor (G j : PTm n) (hk : Γ ⊢[PRAAx] lt k N) (h : Γ ⊢[PRAAx] neg (k ≐ t)) :
    Γ ⊢[PRAAx] inst2 factorBody k (factorData (replace G N t j) N (identityWord N)) ≐ qone :=
  (factor_body_at _ _ _ _).eqTrans ((miss _ _ (digit_bound _ _ _ hk) hk h).eqTrans
    (GaussianRationalLagrangeCardinals.delta_equal _ _ (identity_digit _ _ hk)))

theorem diagonal (G j : PTm n) (ht : Γ ⊢[PRAAx] lt t N) :
    Γ ⊢[PRAAx] rawProduct (replace G N t j) N (identityWord N) ≐ recode (cell G t j) := by
  let x := factorData (replace G N t j) N (identityWord N)
  have a : Γ ⊢[PRAAx] qprod factorBody t x ≐ qone := by
    apply product_one_of_terms
    unfold x
    ipra_enter [hi] with [ht] using [subst_factorData,subst_replace,subst_identityWord,subst_qone]
    exact ordinary_factor _ _ (lt_of_lt_of_le hi (le_of_lt ht)) (Common.ne_of_lt hi)
  have b : Γ ⊢[PRAAx] qprod (offB factorBody) (monus N (succ t)) (pairT (succ t) x) ≐ qone := by
    apply product_one_of_terms
    have e := eq_add_of_le ht
    unfold x
    ipra_enter [hi] with [e] using [subst_factorData,subst_replace,subst_identityWord,subst_qone]
    refine (offset_at _ _ _ _).eqTrans (ordinary_factor _ _ ?_ ?_)
    · exact lt_congr (.eqRefl _) e.eqSymm (by ipra_le sl hi)
    · exact Order.ne_symm (Common.ne_of_lt (by ipra_le!))
  have c : Γ ⊢[PRAAx] inst2 factorBody t x ≐ cell G t j := by
    refine (factor_body_at _ _ _ _).eqTrans ((hit _ _ (digit_bound _ _ _ ht) ht).eqTrans ?_)
    ipra_rw [identity_digit _ _ ht] using [subst_cell]
  exact (product_index_congr factorBody (eq_add_of_le ht) (.eqRefl x)).eqTrans
    ((product_split _ _ _ _).eqTrans ((qmul_congr ((product_succ _ _ _).eqTrans
      ((qmul_congr a c).eqTrans (raw_one_left _))) b).eqTrans
        (GaussianReciprocalHorner.qmul_one_right _ (recode_canonical _))))

#print axioms diagonal

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborCramerColumn
