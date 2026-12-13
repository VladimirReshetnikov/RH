import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftDualWordPositive

/-! Subtract one from a chosen positive coordinate, tracking both total degree and encoded exponent. -/

set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftDual

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open TerminalFillingTraceLabelCounts (degreeCounts subst_degreeCounts)
open TerminalFillingKronecker (substitutedExponent totalDegree)
open MinorSubst (degreeWord subst_degreeWord)
open ReplayLinear (multiplicity subst_multiplicity)
open private degreeBody degree_body_at exponentBody exponent_body_at from
  IPRADerivations.Foundations.KroneckerSubstitution
open TerminalFillingKronecker (mergeCounts merged_counts_at merge_counts_total_degree merge_counts_exponent)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def subtractBody : PTm 2 :=
  monus (entry (fstT (var 1)) (var 0)) (eqb (sndT (var 1)) (var 0))

def subtractAt (A N i : PTm n) := sequence subtractBody N (pairT A i)
ipra_subst subtractAt [subst_sequence]

theorem subtract_at (A N i j : PTm n) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] entry (subtractAt A N i) j ≐ monus (entry A j) (eqb i j) := by
  refine (sequence_decode _ hj).eqTrans ?_
  ipra_eval [subtractBody,subst_entry,subst_eqb]

theorem subtract_digit (A N i j : PTm n) (pos : Γ ⊢[PRAAx] le one (entry A i))
    (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] entry (subtractAt A N i) j + eqb i j ≐ entry A j := by
  have h : Γ ⊢[PRAAx] le (eqb i j) (entry A j) := by
    ipra_cases (eq_or_ne i j) as [e,ne] with [pos]
    · exact le_congr (eqb_of_eq e).eqSymm (entry_congr (.eqRefl _) e) pos
    exact le_congr (eqb_of_ne ne).eqSymm (.eqRefl _) (zero_le _)
  exact (congrAdd (subtract_at _ _ _ _ hj) (.eqRefl _)).eqTrans
    ((add_comm _ _).eqTrans (eq_add_of_le h).eqSymm)


theorem merge_subtract_at (A N i j : PTm n) (pos : Γ ⊢[PRAAx] le one (entry A i))
    (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] entry (mergeCounts (subtractAt A N i) (pointPowers N i one) N) j ≐ entry A j := by
  refine (merged_counts_at _ _ _ _ hj).eqTrans (Prf.eqTrans ?_ (subtract_digit _ _ _ _ pos hj))
  exact congrAdd (.eqRefl _) ((point_powers_at _ _ _ _ hj).eqTrans (Common.mul_one_right _))

theorem subtract_degree (A N i : PTm n) (hi : Γ ⊢[PRAAx] lt i N)
    (pos : Γ ⊢[PRAAx] le one (entry A i)) :
    Γ ⊢[PRAAx] totalDegree (subtractAt A N i) N + one ≐ totalDegree A N := by
  refine (congrAdd (.eqRefl _) (point_degree _ _ _ hi).eqSymm).eqTrans
    ((merge_counts_total_degree _ _ _).eqSymm.eqTrans ?_)
  refine sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hj] with [pos] using [subst_subtractAt,subst_pointPowers,subst_entry,
    TerminalFillingKronecker.subst_mergeCounts]
  rw [degree_body_at,degree_body_at]
  exact merge_subtract_at _ _ _ _ pos hj

theorem subtract_exponent (A b N i : PTm n) (hi : Γ ⊢[PRAAx] lt i N)
    (pos : Γ ⊢[PRAAx] le one (entry A i)) :
    Γ ⊢[PRAAx] substitutedExponent (subtractAt A N i) b N + pw b i ≐
      substitutedExponent A b N := by
  refine (congrAdd (.eqRefl _) (point_exponent _ _ _ hi).eqSymm).eqTrans
    ((merge_counts_exponent _ _ _ _).eqSymm.eqTrans ?_)
  refine sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hj] with [pos] using [subst_subtractAt,subst_pointPowers,subst_entry,
    TerminalFillingKronecker.subst_mergeCounts]
  exact (exponent_body_at _ _ _).eqTrans ((congrMul (merge_subtract_at _ _ _ _ pos hj)
    (.eqRefl _)).eqTrans (exponent_body_at _ _ _).eqSymm)

#print axioms subtract_at
#print axioms subtract_digit
#print axioms merge_subtract_at
#print axioms subtract_degree
#print axioms subtract_exponent

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftDual
