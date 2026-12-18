import IPRADerivations.Analysis.Polynomials.Horner.MultivariateMatrices.Characters
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalDifferenceFrobenius

/-!
# Extracting a coordinate from a character

If aE is the i-th unit vector modulo a common period N, the
a-th power of the value at E recovers the i-th matrix. Taking
i outside the index range covers the zero vector as well.
-/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 25000

namespace LeanProofs.IPRA.Analysis.RationalMatrixHorner.Multivariate

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open RationalCyclicAction
open RationalMatrixAlgebra
open RationalMatrixValuation (power_one)

variable {n : ℕ} {Γ : List (Fm PTm n)} {m T E s t k i a N : PTm n}

def unitVectorMod (E s N a i : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift s) ⟶
    rem (Syn.shift a * entry (Syn.shift E) (var 0)) (Syn.shift N) ≐
      rem (eqb (var 0) (Syn.shift i)) (Syn.shift N))
ipra_subst unitVectorMod [rem,subst_ap2,subst_entry,subst_eqb,Syn.subst_shift,Syn.shift_subst]

theorem unitVectorMod_at (d : Γ ⊢[PRAAx] unitVectorMod E s N a i)
    (hk : Γ ⊢[PRAAx] lt k s) :
    Γ ⊢[PRAAx] rem (a*entry E k) N ≐ rem (eqb k i) N := by
  ipra_elim d at k with [hk] using [unitVectorMod,rem,subst_ap2,subst_entry,subst_eqb]

private theorem factor_at (per : Γ ⊢[PRAAx] periodic T m N s) (hN : Γ ⊢[PRAAx] le one N)
    (d : Γ ⊢[PRAAx] unitVectorMod E s N a i) (hk : Γ ⊢[PRAAx] lt k s) :
    Γ ⊢[PRAAx] matEq (power (factor m E T k) m a) (power (entry T k) m (eqb k i)) m m :=
  matEq_trans (power_mul _ _ _ _) (power_mod_eq hN (periodic_at per hk) (unitVectorMod_at d hk))

private theorem skip (c : Γ ⊢[PRAAx] RationalCyclicAction.commuting T m s)
    (per : Γ ⊢[PRAAx] periodic T m N s) (hN : Γ ⊢[PRAAx] le one N)
    (d : Γ ⊢[PRAAx] unitVectorMod E s N a i)
    (hk : Γ ⊢[PRAAx] lt k s) (miss : Γ ⊢[PRAAx] neg (k ≐ i)) :
    Γ ⊢[PRAAx] matEq (power (prefixValue m T E s (succ k)) m a)
      (power (prefixValue m T E s k) m a) m m := by
  have e := factor_at per hN d hk
  ipra_rw [eqb_of_ne miss,power_zero] at e using [subst_matEq,subst_power]
  exact matEq_trans (prefix_power_step _ _ c hk)
    (matEq_trans (matMul_congr_right _ _ _ _ e) (matMul_id_right _ _ _))

theorem prefix_trivial (c : Γ ⊢[PRAAx] RationalCyclicAction.commuting T m s)
    (per : Γ ⊢[PRAAx] periodic T m N s) (hN : Γ ⊢[PRAAx] le one N)
    (d : Γ ⊢[PRAAx] unitVectorMod E s N a i)
    (ht : Γ ⊢[PRAAx] le t s) (early : Γ ⊢[PRAAx] le t i) :
    Γ ⊢[PRAAx] matEq (power (prefixValue m T E s t) m a) (identityMat m) m m := by
  ipra_binduct_upto t using [subst_matEq,subst_power,subst_prefixValue,subst_identityMat]
  · exact prefix_power_zero _ _ _ _ _
  · ipra_step [ih,hk] with [c,per,hN,d,ht,early] using [RationalCyclicAction.subst_commuting,
      subst_periodic,subst_unitVectorMod,subst_matEq,subst_power,subst_prefixValue,subst_identityMat]
    exact matEq_trans (skip c per hN d (lt_of_lt_of_le hk ht)
      (Common.ne_of_lt (lt_of_lt_of_le hk early))) ih

private theorem hit (c : Γ ⊢[PRAAx] RationalCyclicAction.commuting T m s)
    (per : Γ ⊢[PRAAx] periodic T m N s) (hN : Γ ⊢[PRAAx] le one N)
    (d : Γ ⊢[PRAAx] unitVectorMod E s N a i) (hi : Γ ⊢[PRAAx] lt i s) :
    Γ ⊢[PRAAx] matEq (power (prefixValue m T E s (succ i)) m a) (entry T i) m m := by
  have e := factor_at per hN d hi
  ipra_rw [eqb_of_eq (.eqRefl i)] at e using [subst_matEq,subst_power]
  have z := prefix_trivial c per hN d (le_of_lt hi) (le_refl _)
  exact matEq_trans (prefix_power_step _ _ c hi) (matEq_trans (matMul_congr_left _ _ _ _ z)
    (matEq_trans (matMul_id_left _ _ _) (matEq_trans e (power_one _ _))))

private theorem propagate (c : Γ ⊢[PRAAx] RationalCyclicAction.commuting T m s)
    (per : Γ ⊢[PRAAx] periodic T m N s) (hN : Γ ⊢[PRAAx] le one N)
    (d : Γ ⊢[PRAAx] unitVectorMod E s N a i) (hk : Γ ⊢[PRAAx] lt k s)
    (ih : Γ ⊢[PRAAx] lt i k ⟶ matEq (power (prefixValue m T E s k) m a) (entry T i) m m)
    (l : Γ ⊢[PRAAx] lt i (succ k)) :
    Γ ⊢[PRAAx] matEq (power (prefixValue m T E s (succ k)) m a) (entry T i) m m := by
  ipra_cases lt_or_eq_of_le (Common.le_of_lt_succ l) as [past,eq] with [c,per,hN,d,hk,ih]
  · exact matEq_trans (skip c per hN d hk (Order.ne_symm (Common.ne_of_lt past))) (ih.impE past)
  · ipra_rw [← eq] using [subst_matEq,subst_power,subst_prefixValue]
    exact hit c per hN d (lt_congr eq.eqSymm (.eqRefl _) hk)

theorem extract (c : Γ ⊢[PRAAx] RationalCyclicAction.commuting T m s)
    (per : Γ ⊢[PRAAx] periodic T m N s) (hN : Γ ⊢[PRAAx] le one N)
    (d : Γ ⊢[PRAAx] unitVectorMod E s N a i) (hi : Γ ⊢[PRAAx] lt i s) :
    Γ ⊢[PRAAx] matEq (power (character m T E s) m a) (entry T i) m m := by
  suffices aux : ∀ {t}, (Γ ⊢[PRAAx] le t s) → (Γ ⊢[PRAAx] lt i t ⟶
      matEq (power (prefixValue m T E s t) m a) (entry T i) m m) from (aux (le_refl _)).impE hi
  intro t ht
  ipra_binduct_upto t using [subst_matEq,subst_power,subst_prefixValue,subst_entry]
  · exact .impI (le_lt_absurd _ (zero_le _) Prf.hyp0)
  · ipra_step [ih,hk] with [c,per,hN,d,ht] using [RationalCyclicAction.subst_commuting,
      subst_periodic,subst_unitVectorMod,subst_matEq,subst_power,subst_prefixValue,subst_entry]
    exact .impI (propagate c.wk per.wk hN.wk d.wk (lt_of_lt_of_le hk ht).wk ih.wk Prf.hyp0)

#print axioms unitVectorMod_at
#print axioms prefix_trivial
#print axioms extract

end LeanProofs.IPRA.Analysis.RationalMatrixHorner.Multivariate
