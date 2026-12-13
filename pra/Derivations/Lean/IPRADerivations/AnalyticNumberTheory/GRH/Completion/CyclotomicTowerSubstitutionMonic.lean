import IPRADerivations.Analysis.Polynomials.Horner.GaussianRationalHornerLeadingSplit
import IPRADerivations.Analysis.Polynomials.RootFinding.Reconstruction.MonicReduction.GaussianRationalMonicReduction
import IPRADerivations.Analysis.Polynomials.RootFinding.Reconstruction.MonicReduction.GaussianRationalMonicRemainderUniqueness
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.GaussianRationalSumAlgebra

/-! Monic polynomials of equal degree agree coefficientwise if one
divides the other. Subtracting their common leading term gives two
remainders of length e for the same dividend. Uniqueness applies to
these canonical tails even when the original coefficients were raw. -/

set_option autoImplicit false
set_option maxHeartbeats 260000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicTowerSubstitution

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (evaluate qadd qmul horner_canonical)
open GaussianRationalSyntheticDivision (qone qone_canonical qmul_congr qadd_congr)
open GaussianRationalHornerLeadingSplit (leadingTerm lowerCoefficients lower_length lower_at evaluation_split)
open GaussianRationalMonicReduction (singleton singleton_length singleton_evaluation)
open GaussianRationalMonicRemainderUniqueness (sameDecomposition remainder_coefficients_unique_lengths)
open GaussianRationalPolynomialDegree (tail_canonical)
open GaussianTranslatedNonconstant (recode recode_eq recode_congr)
open GaussianReciprocalHorner (qadd_commutative qmul_one_right)
open GaussianRationalSumAlgebra (qadd_associative)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length entry_congr subst_length)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem swap_tails {x y : PTm n} (a b : PTm n) (h : Γ ⊢[PRAAx] x ≐ y) :
    Γ ⊢[PRAAx] qadd (qadd x a) b ≐ qadd (qadd y b) a :=
  (qadd_associative _ _ _).eqTrans ((qadd_congr h (qadd_commutative _ _)).eqTrans
    (qadd_associative _ _ _).eqSymm)

theorem monic_balance (W S C e z : PTm n)
    (hW : Γ ⊢[PRAAx] length W ≐ succ e) (leadW : Γ ⊢[PRAAx] entry W zero ≐ qone)
    (hS : Γ ⊢[PRAAx] length S ≐ succ e) (leadS : Γ ⊢[PRAAx] entry S zero ≐ qone)
    (factor : Γ ⊢[PRAAx] evaluate S z ≐ qmul (evaluate W z) (evaluate C z)) :
    Γ ⊢[PRAAx] qadd (qmul (evaluate W z) (evaluate C z)) (evaluate (lowerCoefficients W e) z) ≐
      qadd (qmul (evaluate W z) (evaluate (singleton qone) z)) (evaluate (lowerCoefficients S e) z) := by
  have a : Γ ⊢[PRAAx] leadingTerm S z e ≐ leadingTerm W z e :=
    qmul_congr (leadS.eqTrans leadW.eqSymm) (.eqRefl _)
  have b := (singleton_evaluation (Γ := Γ) qone z).eqTrans (recode_eq _ qone_canonical)
  have u := (qmul_congr (.eqRefl (evaluate W z)) b).eqTrans
    (qmul_one_right _ (horner_canonical _ _ _))
  refine (qadd_congr (factor.eqSymm.eqTrans (evaluation_split S z e hS)) (.eqRefl _)).eqTrans ?_
  exact (swap_tails _ _ a).eqTrans
    (qadd_congr (u.eqTrans (evaluation_split W z e hW)).eqSymm (.eqRefl _))

theorem monic_tails (W S C e c : PTm n)
    (hW : Γ ⊢[PRAAx] length W ≐ succ e) (leadW : Γ ⊢[PRAAx] entry W zero ≐ qone)
    (hS : Γ ⊢[PRAAx] length S ≐ succ e) (leadS : Γ ⊢[PRAAx] entry S zero ≐ qone)
    (hC : Γ ⊢[PRAAx] length C ≐ succ c)
    (factor : Γ ⊢[PRAAx] .all (evaluate (Syn.shift S) (var 0) ≐
      qmul (evaluate (Syn.shift W) (var 0)) (evaluate (Syn.shift C) (var 0)))) :
    Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift e) ⟶
      entry (Syn.shift (lowerCoefficients W e)) (var 0) ≐
      entry (Syn.shift (lowerCoefficients S e)) (var 0)) := by
  refine remainder_coefficients_unique_lengths W C (singleton qone)
    (lowerCoefficients W e) (lowerCoefficients S e) e c zero hW leadW hC (singleton_length _)
    (lower_length _ _) (lower_length _ _) (tail_canonical _ _ _) (tail_canonical _ _ _) ?_
  unfold sameDecomposition
  ipra_enter with [hW,leadW,hS,leadS] using [subst_length,subst_entry]
  exact monic_balance _ _ _ _ _ hW leadW hS leadS factor.allOpen

theorem monic_entry (W S C e c i : PTm n)
    (hW : Γ ⊢[PRAAx] length W ≐ succ e) (leadW : Γ ⊢[PRAAx] entry W zero ≐ qone)
    (hS : Γ ⊢[PRAAx] length S ≐ succ e) (leadS : Γ ⊢[PRAAx] entry S zero ≐ qone)
    (hC : Γ ⊢[PRAAx] length C ≐ succ c)
    (factor : Γ ⊢[PRAAx] .all (evaluate (Syn.shift S) (var 0) ≐
      qmul (evaluate (Syn.shift W) (var 0)) (evaluate (Syn.shift C) (var 0))))
    (hi : Γ ⊢[PRAAx] le i e) :
    Γ ⊢[PRAAx] recode (entry W i) ≐ recode (entry S i) := by
  have t := monic_tails W S C e c hW leadW hS leadS hC factor
  refine Prf.orE (lt_or_le zero i) ?_ ?_
  · have d : lt zero i :: Γ ⊢[PRAAx] i ≐ succ (pred i) := Common.pos_of_one_le Prf.hyp0
    have k : lt zero i :: Γ ⊢[PRAAx] lt (pred i) e := le_congr d (.eqRefl _) hi.wk
    have u : lt zero i :: Γ ⊢[PRAAx] entry (lowerCoefficients W e) (pred i) ≐
        entry (lowerCoefficients S e) (pred i) := by
      have v := t.wk (ψ := lt zero i)
      ipra_elim v at (pred i) with [k] using [subst_entry]
    exact (recode_congr (entry_congr (.eqRefl _) d)).eqTrans
      ((lower_at _ _ _ k).eqSymm.eqTrans (u.eqTrans ((lower_at _ _ _ k).eqTrans
        (recode_congr (entry_congr (.eqRefl _) d.eqSymm)))))
  · have d : le i zero :: Γ ⊢[PRAAx] i ≐ zero := le_antisymm Prf.hyp0 (zero_le _)
    exact recode_congr ((entry_congr (.eqRefl _) d).eqTrans
      ((leadW.wk.eqTrans leadS.wk.eqSymm).eqTrans (entry_congr (.eqRefl _) d.eqSymm)))

#print axioms monic_balance
#print axioms monic_tails
#print axioms monic_entry

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicTowerSubstitution
