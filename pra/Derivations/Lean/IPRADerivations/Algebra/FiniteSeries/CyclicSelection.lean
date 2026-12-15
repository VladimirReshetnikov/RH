import IPRADerivations.Algebra.FiniteSeries.CyclicWeightedTrace
import IPRADerivations.Foundations.GcdSubstitution

/-! # Recover a common value on primitive powers at a composite period -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_eq_of_entries)
open MonicCoefficients
open LeanProofs.IPRA.Foundations.GcdSubstitution (subst_gcd)
open LeanProofs.IPRA.Algebra.PolynomialWords (weightedRoot subst_weightedRoot)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

/-- The selector has constant term one and kills every nonprimitive power. -/
def cyclicSelector (q F R S Z m B : PTm n) :=
  entry B zero ≐ one ⋏ Fm.all (lt (var 0) (Syn.shift m) ⟶
    neg (gcd (var 0) (Syn.shift m) ≐ one) ⟶
    inst2 packedEvalBody (Syn.shift B) (cyclicPoint (Syn.shift q) (Syn.shift F) (Syn.shift R)
      (Syn.shift S) (Syn.shift Z) (Syn.shift m) (var 0)) ≐ coeffZero (Syn.shift q) (Syn.shift F))
theorem subst_cyclicSelector {l : ℕ} (σ : Fin n → PTm l) (q F R S Z m B : PTm n) :
    (cyclicSelector q F R S Z m B).subst σ = cyclicSelector (Syn.subst σ q) (Syn.subst σ F)
      (Syn.subst σ R) (Syn.subst σ S) (Syn.subst σ Z) (Syn.subst σ m) (Syn.subst σ B) := by
  simp only [cyclicSelector,Fm.subst_and,PTm.subst_monus,Fm.subst_all,Fm.subst_imp,Fm.subst_eq,neg,Fm.subst_bot,subst_entry,
    subst_inst2,subst_cyclicPoint,subst_coeffZero,subst_gcd,one,lt,le,PTm.subst_succ,PTm.subst_zero,
    Syn.subst_var,Syn.up_zero,Syn.up_succ,Syn.subst_shift,Syn.shift_subst]

def cyclicRead (q m A B : PTm n) :=
  entry (coeffMul q m (weightedRoot q one one) zero A B) zero
omit [Coefficients] in
ipra_subst cyclicRead [subst_entry,subst_coeffMul,subst_weightedRoot]

theorem cyclic_selection [ModularCoefficients] [CoordinateCoefficients] [MonicCoefficients]
    [UnitReduction] (q F R S Z m u A B C : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hm : Γ ⊢[PRAAx] le two m) (hz : Γ ⊢[PRAAx] separatedPowers q F R S Z m)
    (inv : Γ ⊢[PRAAx] rem (m*u) q ≐ one) (sel : Γ ⊢[PRAAx] cyclicSelector q F R S Z m B)
    (same : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      gcd (var 0) (Syn.shift m) ≐ one ⟶
      inst2 packedEvalBody (Syn.shift A) (cyclicPoint (Syn.shift q) (Syn.shift F) (Syn.shift R)
        (Syn.shift S) (Syn.shift Z) (Syn.shift m) (var 0)) ≐ Syn.shift C)) :
    Γ ⊢[PRAAx] coeffScale q F one C ≐ coeffScale q F (cyclicRead q m A B) (coeffUnit q F R S) := by
  refine cyclic_weighted_trace q F R S Z m u B _ C hq hF hR (le_trans Common.one_le_two hm)
    hz inv sel.andE₁ ?_
  have root := hz.andE₁
  ipra_enter [hi] with [hq,hF,hR,hm,root] using
    [subst_coeffMul,subst_weightedRoot,subst_coeffPower,subst_coeffUnit,pw]
  ipra_scope h sh Δ shifting [q,F,R,S,Z,m]
  have hom := cyclic_hom q' F' R' S' Z' m' h hq hF hR hm root
  refine Prf.eqTrans ?_ (coeff_map_mul _ _ _ _ _ _ _ _ _ _ _ _ hom).eqSymm
  have yes := same.allOpen.wk.impE hi
  have no := sel.andE₂.allOpen.wk.impE hi
  ipra_cases (eq_or_ne (gcd h m') one) as [ok,miss] with [yes,no]
  · exact mul_pair_congr _ _ _ _ (yes.impE ok).eqSymm (.eqRefl _)
  · have vanish := no.impE miss
    refine (mul_pair_congr _ _ _ _ (.eqRefl _) vanish).eqTrans ?_
    refine Prf.eqTrans ?_ (mul_pair_congr _ _ _ _ (.eqRefl _) vanish).eqSymm
    exact (empty_product _ _ _ _ _).eqTrans (empty_product _ _ _ _ _).eqSymm

#print axioms cyclic_selection

end LeanProofs.IPRA.Algebra.FiniteSeries
