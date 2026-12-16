import IPRADerivations.Probability.TowerCommonDen
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalClearedAverage

/-! # Clearing nonnegative rational families with the product of denominators -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6400

namespace LeanProofs.IPRA.Analysis.RationalClearedSums

open_ipra
open GaussianRationalSyntheticBounds (natCode natCode_represents subst_natCode)
open RationalConvexSecants (nonnegative naturalNumerator nonnegative_representation)
open RationalSupMetric (denominatorOf numeratorOf subst_denominatorOf subst_numeratorOf)
open RationalFiniteSum (denominator denominatorBody canonical_equal)
open RationalArithmetic (multiply multiply_guard)
open RationalRepresentations (represents_multiply)
open RationalArgmin (denominator_positive subst_rationalEq)
open RationalArithmetic (subst_multiply)
open RationalDivision (rationalEq_of_eq)
open LeanProofs.IPRA.Probability.TowerCommonDen (common_den)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def weight (q D : PTm n) := naturalNumerator q * quo D (denominatorOf q)

theorem clear_term (q D : PTm n) (h : Γ ⊢[PRAAx] nonnegative q)
    (div : Γ ⊢[PRAAx] weight q D * denominatorOf q ≐ naturalNumerator q * D) :
    Γ ⊢[PRAAx] multiply (natCode D) q ≐ natCode (weight q D) := by
  refine canonical_equal _ _ _ _ _ _ (multiply_guard _ _)
    (RationalNormalForm.normalize_well_formed _ _ (le_refl one))
    (represents_multiply _ _ _ _ _ _ (natCode_represents D) (nonnegative_representation q h))
    (natCode_represents _) (Common.one_le_mul _ _ (le_refl _) (denominator_positive _)) (le_refl _) ?_
  have e := natEq div
  apply ZT.derive
  simp only [ZT.toZ_mul,ZT.toZ_ofNat,Q.mk_one,map_one,Q.mk_mul,map_mul] at e ⊢
  rw [_root_.mul_one,_root_.one_mul,e,_root_.mul_comm]

theorem denominator_factor (F : PTm 2) {i x N : PTm n} (hi : Γ ⊢[PRAAx] lt i N) :
    let q := inst2 F i x
    let D := denominator F N x
    Γ ⊢[PRAAx] weight q D * denominatorOf q ≐ naturalNumerator q * D := by
  have pos : Γ.map Fm.shift ⊢[PRAAx] inst2 (denominatorBody F) (var 0) (Syn.shift x) ≐
      succ (pred (inst2 (denominatorBody F) (var 0) (Syn.shift x))) := by
    simp only [inst2,denominatorBody,subst_denominatorOf]
    exact Common.pos_of_one_le (denominator_positive _)
  have eq := common_den (naturalNumerator F) (denominatorBody F) pos hi
  have num : inst2 (naturalNumerator F) i x = naturalNumerator (inst2 F i x) := by
    unfold inst2 naturalNumerator
    rw [PTm.subst_monus,← subst_numeratorOf]
    rfl
  have den : inst2 (denominatorBody F) i x = denominatorOf (inst2 F i x) := subst_denominatorOf _ _
  rw [num,den] at eq
  exact eq

#print axioms clear_term
#print axioms denominator_factor

theorem subst_weight {m : ℕ} (σ : Fin n → PTm m) (q D : PTm n) :
    Syn.subst σ (weight q D) = weight (Syn.subst σ q) (Syn.subst σ D) := by
  unfold weight naturalNumerator
  rw [PTm.subst_mul,PTm.subst_monus,← subst_numeratorOf,subst_ap2,subst_denominatorOf]
  rfl

def weights (F : PTm 2) : PTm 2 :=
  weight (inst2 F (var 0) (fstT (var 1))) (sndT (var 1))

def params (F : PTm 2) (N x : PTm n) := pairT x (denominator F N x)

ipra_subst params [subst_pairT,RationalFiniteSum.subst_denominator]

theorem weights_at (F : PTm 2) (i x D : PTm n) :
    Γ ⊢[PRAAx] inst2 (weights F) i (pairT x D) ≐ weight (inst2 F i x) D := by
  change Γ ⊢[PRAAx] Syn.subst ![i,pairT x D] (weights F) ≐ _
  simp only [weights,subst_weight,subst_inst2,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_rw [fst_pair x D,snd_pair x D] using [subst_weight,subst_inst2]

theorem cleared (F : PTm 2) (N x : PTm n)
    (h : Γ ⊢[PRAAx] RationalFiniteCauchySchwarz.nonnegativeRows F N x) :
    Γ ⊢[PRAAx] clears F (weights F) (denominator F N x) N x (params F N x) := by
  unfold clears params
  ipra_enter [hi] using [subst_pairT,RationalFiniteSum.subst_denominator,subst_rationalEq,
    subst_multiply,subst_natCode,subst_inst2]
  apply rationalEq_of_eq
  refine (clear_term _ _ (h.allOpen.wk.impE hi) (denominator_factor F hi)).eqTrans ?_
  exact GaussianRationalSyntheticBounds.natCode_congr (weights_at _ _ _ _).eqSymm

#print axioms cleared

end LeanProofs.IPRA.Analysis.RationalClearedSums
