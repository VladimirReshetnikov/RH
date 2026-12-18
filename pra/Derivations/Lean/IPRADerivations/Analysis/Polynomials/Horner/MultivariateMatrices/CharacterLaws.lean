import IPRADerivations.Analysis.Polynomials.Horner.MultivariateMatrices.Characters

/-!
# Powers and addition of characters

Raising the character to a power is the same as taking the same
power of every coordinate of the tuple. If the tuple has common
period N, addition of exponent vectors modulo N is taken to
multiplication, with no canonical choice of representatives.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 23000

namespace LeanProofs.IPRA.Analysis.RationalMatrixHorner.Multivariate

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open RationalCyclicAction
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {m T V E F G s t i j N : PTm n}

def raised (m T V s j : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift s) ⟶
    matEq (entry (Syn.shift V) (var 0))
      (power (entry (Syn.shift T) (var 0)) (Syn.shift m) (Syn.shift j))
      (Syn.shift m) (Syn.shift m))
ipra_subst raised [subst_matEq,subst_power,subst_entry,Syn.subst_shift,Syn.shift_subst]

theorem raised_at (h : Γ ⊢[PRAAx] raised m T V s j) (hi : Γ ⊢[PRAAx] lt i s) :
    Γ ⊢[PRAAx] matEq (entry V i) (power (entry T i) m j) m m := by
  ipra_elim h at i with [hi] using [raised,subst_matEq,subst_power,subst_entry]

private theorem prefix_raised (E : PTm n) (c : Γ ⊢[PRAAx] RationalCyclicAction.commuting T m s)
    (a : Γ ⊢[PRAAx] raised m T V s j) (ht : Γ ⊢[PRAAx] le t s) :
    Γ ⊢[PRAAx] matEq (power (prefixValue m T E s t) m j) (prefixValue m V E s t) m m := by
  ipra_binduct_upto t using [subst_matEq,subst_power,subst_prefixValue]
  · exact matEq_trans (prefix_power_zero _ _ _ _ _) (matEq_of_eq (prefix_zero _ _ _ _).eqSymm)
  · ipra_step [ih,hi] with [c,a,ht] using [RationalCyclicAction.subst_commuting,subst_raised,
      subst_matEq,subst_power,subst_prefixValue]
    have b := lt_of_lt_of_le hi ht
    refine matEq_trans (prefix_power_step _ _ c b)
      (matEq_trans (matMul_congr_left _ _ _ _ ih)
        (matEq_trans ?_ (matEq_of_eq (prefix_succ _ _ _ b).eqSymm)))
    exact matMul_congr_right _ _ _ _ (matEq_trans (power_exchange _ _ _ _)
      (matEq_symm (power_of_matEq _ (raised_at a b))))

theorem character_power (E : PTm n) (c : Γ ⊢[PRAAx] RationalCyclicAction.commuting T m s)
    (a : Γ ⊢[PRAAx] raised m T V s j) :
    Γ ⊢[PRAAx] matEq (power (character m T E s) m j) (character m V E s) m m :=
  prefix_raised E c a (le_refl _)

def sumMod (E F G N s : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift s) ⟶
    rem (entry (Syn.shift G) (var 0)) (Syn.shift N) ≐
      rem (entry (Syn.shift E) (var 0) + entry (Syn.shift F) (var 0)) (Syn.shift N))
ipra_subst sumMod [rem,subst_ap2,subst_entry,Syn.subst_shift,Syn.shift_subst]

theorem sumMod_at (a : Γ ⊢[PRAAx] sumMod E F G N s) (hi : Γ ⊢[PRAAx] lt i s) :
    Γ ⊢[PRAAx] rem (entry G i) N ≐ rem (entry E i + entry F i) N := by
  ipra_elim a at i with [hi] using [sumMod,rem,subst_ap2,subst_entry]

private theorem prefix_add (c : Γ ⊢[PRAAx] RationalCyclicAction.commuting T m s)
    (per : Γ ⊢[PRAAx] periodic T m N s) (hN : Γ ⊢[PRAAx] le one N)
    (a : Γ ⊢[PRAAx] sumMod E F G N s) (ht : Γ ⊢[PRAAx] le t s) :
    Γ ⊢[PRAAx] matEq (prefixValue m T G s t)
      (matMul (prefixValue m T E s t) (prefixValue m T F s t) m m m) m m := by
  ipra_binduct_upto t using [subst_matEq,subst_prefixValue,subst_matMul]
  · ipra_rw [prefix_zero,prefix_zero,prefix_zero] using [subst_matEq,subst_matMul]
    exact matEq_symm (matMul_id_left _ _ _)
  · ipra_step [ih,hi] with [c,per,hN,a,ht] using [RationalCyclicAction.subst_commuting,
      subst_periodic,subst_sumMod,subst_matEq,subst_prefixValue,subst_matMul]
    ipra_scope k sh _
    have b := lt_of_lt_of_le hi ht
    have e := matEq_trans (power_mod_eq hN (periodic_at per b) (sumMod_at a b)) (power_add _ _ _ _)
    ipra_rw [prefix_succ _ _ _ b,prefix_succ _ _ _ b,prefix_succ _ _ _ b] using
      [subst_matEq,subst_matMul]
    exact matEq_trans (matMul_congr_left _ _ _ _ ih) (matEq_trans (matMul_congr_right _ _ _ _ e)
      (interchange _ _ (flip (factor_commutes_prefix (sh E) (sh F) c b))))

theorem character_add (c : Γ ⊢[PRAAx] RationalCyclicAction.commuting T m s)
    (per : Γ ⊢[PRAAx] periodic T m N s) (hN : Γ ⊢[PRAAx] le one N)
    (a : Γ ⊢[PRAAx] sumMod E F G N s) :
    Γ ⊢[PRAAx] matEq (character m T G s)
      (matMul (character m T E s) (character m T F s) m m m) m m :=
  prefix_add c per hN a (le_refl _)

#print axioms raised_at
#print axioms character_power
#print axioms sumMod_at
#print axioms character_add

end LeanProofs.IPRA.Analysis.RationalMatrixHorner.Multivariate
