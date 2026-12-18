import IPRADerivations.Analysis.Polynomials.Horner.MultivariateMatrices.CharacterLaws
import IPRADerivations.Analysis.Polynomials.Horner.MultivariateMatrices.Congruence

/-!
# Group-ring evaluation by powers of a character

The terms of a polynomial can also be read as (coefficient, group
element) pairs. Applying the j-th power of the character to the
group elements gives the polynomial evaluated on the j-th powers
of the coordinates. The sum codes agree exactly.
-/

set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 23000

namespace LeanProofs.IPRA.Analysis.RationalMatrixHorner.Multivariate

open_ipra
open RationalCyclicAction (power subst_power)
open RationalGreedySubspaceSelection (matSum subst_matSum)
open RationalMatrixAlgebra
open RationalMatrixFamilies (agrees sum_code_eq)

variable {n : ℕ} {Γ : List (Fm PTm n)} {m T V E P s t j : PTm n}

theorem coefficient_left (m C E T : PTm n) (ht : Γ ⊢[PRAAx] le t s) :
    Γ ⊢[PRAAx] matEq (monomial m C E T s t)
      (matMul C (prefixValue m T E s t) m m m) m m := by
  ipra_binduct_upto t using [subst_matEq,subst_matMul,subst_monomial,subst_prefixValue]
  · ipra_rw [monomial_zero,prefix_zero] using [subst_matEq,subst_matMul]
    exact matEq_symm (matMul_id_right _ _ _)
  · ipra_step [ih,hi] with [ht] using [subst_matEq,subst_matMul,subst_monomial,subst_prefixValue]
    have b := lt_of_lt_of_le hi ht
    ipra_rw [include_factor _ _ _ _ (Common.ne_of_lt b),prefix_succ _ _ _ b]
      using [subst_matEq,subst_matMul]
    exact matEq_trans (matMul_congr_left _ _ _ _ ih) (matMul_assoc _ _ _ _ _ _ _)

def groupTerm (m P T s j i : PTm n) :=
  matMul (coefficient P i) (power (character m T (exponents P i) s) m j) m m m
ipra_subst groupTerm [subst_matMul,subst_coefficient,subst_power,subst_character,subst_exponents]

def groupTerms : PTm 2 :=
  let a := fstT (var (n := 2) 1)
  let b := sndT (var (n := 2) 1)
  groupTerm (fstT a) (sndT a) (fstT b) (fstT (sndT b)) (sndT (sndT b)) (var 0)

def groupSum (m P T s d j : PTm n) := matSum groupTerms d (data m P T s j) m
ipra_subst groupSum [subst_matSum,subst_data]

theorem groupTerms_at (m P T s j i : PTm n) :
    Γ ⊢[PRAAx] inst2 groupTerms i (data m P T s j) ≐ groupTerm m P T s j i := by
  ipra_eval [groupTerms,data,subst_groupTerm]

theorem groupTerm_eq (P i : PTm n) (c : Γ ⊢[PRAAx] RationalCyclicAction.commuting T m s)
    (a : Γ ⊢[PRAAx] raised m T V s j) :
    Γ ⊢[PRAAx] matEq (groupTerm m P T s j i) (term m P V s s i) m m :=
  matEq_trans (matMul_congr_right _ _ _ _ (character_power _ c a))
    (matEq_symm (coefficient_left _ _ _ _ (le_refl _)))

theorem groupSum_eq (P d : PTm n) (c : Γ ⊢[PRAAx] RationalCyclicAction.commuting T m s)
    (a : Γ ⊢[PRAAx] raised m T V s j) :
    Γ ⊢[PRAAx] groupSum m P T s d j ≐ value m P V s d := by
  apply sum_code_eq
  unfold agrees
  ipra_enter [hi] with [c,a] using [RationalCyclicAction.subst_commuting,subst_raised,
    subst_matEq,subst_inst2,subst_data]
  ipra_rw [groupTerms_at,terms_at] using [subst_matEq]
  exact groupTerm_eq _ _ c a

#print axioms coefficient_left
#print axioms groupTerms_at
#print axioms groupTerm_eq
#print axioms groupSum_eq

end LeanProofs.IPRA.Analysis.RationalMatrixHorner.Multivariate
