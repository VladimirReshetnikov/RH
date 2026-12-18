import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnPrimaryRamanujan
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.Invariance
import IPRADerivations.Algebra.FiniteFields.Orbits.OrbitExponentLabels
import IPRADerivations.Algebra.FiniteFields.Annihilators.Existence
import IPRADerivations.Algebra.FiniteFields.Words.Generator

/-! # Canonical labels for the primary transform

Take a generator of the first field presentation found by bounded
search. Group its powers by their full minimal polynomial. Within
each fiber the Ramanujan sum is unchanged under Frobenius. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField
  (valid subst_valid generator subst_generator size subst_size maximal subst_maximal
   power_mem first_valid cyclic)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.Minimal
  (degreeCode lowerCode subst_relation exponents indices subst_indices)
open LeanProofs.IPRA.Foundations.FiniteImageIndicators (misses)
open GRH.HeckeColengthIrreducibleSearch (firstMonicIrreducibleWord subst_firstMonicIrreducibleWord)
open Ramanujan (signed subst_signed samples samples_at signed_frobenius)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N H g i j k : PTm n}

def canonicalData (p N : PTm n) :=
  let H := firstMonicIrreducibleWord p N
  pairT H (maximal p N H)

ipra_subst canonicalData [subst_firstMonicIrreducibleWord,subst_maximal]

theorem power_admissible (h : Γ ⊢[PRAAx] valid p N H)
    (hg : Γ ⊢[PRAAx] generator p N H g) (i : PTm n) :
    Γ ⊢[PRAAx] admissible p N (inst2 degreeCode i (data p N (pairT H g)))
      (inst2 lowerCode i (data p N (pairT H g))) := by
  have t := GRH.WordField.Minimal.relation_at h g i
  have f := GRH.WordField.Minimal.field t
  have s := eq_of_dvd' (Common.pos_of_one_le f.andE₂.andE₁) (GRH.WordField.Minimal.divides t)
  have pos := OrderTactics.one_le_of_mul_right (le_congr (.eqRefl _) s h.andE₂.andE₁)
  exact .andI f (.andI (GRH.WordField.Minimal.unit t (power_mem h hg.andE₁ i).andE₂) (.andI pos s))

theorem power_components (h : Γ ⊢[PRAAx] valid p N H)
    (hg : Γ ⊢[PRAAx] generator p N H g) :
    Γ ⊢[PRAAx] components degreeCode lowerCode p N (pairT H g) := by
  unfold components
  ipra_enter [_hi] with [h,hg] using
    [subst_valid,subst_generator,subst_size,subst_admissible,subst_data,subst_inst2]
  exact power_admissible h hg _

theorem power_starts (h : Γ ⊢[PRAAx] valid p N H) (g : PTm n) :
    Γ ⊢[PRAAx] starts degreeCode lowerCode p N (pairT H g) := by
  have v := GRH.WordField.Minimal.relation_at h g zero
  ipra_rw [GRH.WordField.initial] at v using [subst_relation]
  exact GRH.WordField.Minimal.at_identity v

theorem rotation_invariant (hp : Γ ⊢[PRAAx] le two p) (hn : Γ ⊢[PRAAx] le one N)
    (step : Γ ⊢[PRAAx] inst2 exponents k (indices p N i) ≐ j) :
    Γ ⊢[PRAAx] ZT.eq (signed (size p N) i) (signed (size p N) j) := by
  have eq : Γ ⊢[PRAAx] rem (pw p k*i) (size p N) ≐ j :=
    (congrAp2 remF (mul_comm _ _) (.eqRefl _)).eqTrans
      ((GRH.WordField.Minimal.exponent_at _ _ _ _).eqSymm.eqTrans step)
  have t : Γ ⊢[PRAAx] ZT.eq (signed (size p N) (rem (pw p k*i) (size p N))) (signed (size p N) i) :=
    signed_frobenius k i hp hn
  ipra_rw [eq] at t using [ZT.subst_eq,subst_signed]
  exact Prf.eqSymm t

private theorem different (hp : Γ ⊢[PRAAx] le two p) (hn : Γ ⊢[PRAAx] le one N)
    (bad : Γ ⊢[PRAAx] neg (ZT.eq (signed (size p N) i) (signed (size p N) j))) (M : PTm n) :
    Γ ⊢[PRAAx] misses exponents M (indices p N i) j := by
  unfold misses
  ipra_enter [_hk] with [hp,hn,bad] using [subst_indices,subst_size,ZT.subst_eq,subst_signed]
  exact .impI (bad.wk.impE (rotation_invariant hp.wk hn.wk .hyp0))

theorem power_weight (h : Γ ⊢[PRAAx] valid p N H) (hg : Γ ⊢[PRAAx] generator p N H g)
    (hj : Γ ⊢[PRAAx] lt j (size p N))
    (same : Γ ⊢[PRAAx] inst2 GRH.WordField.Minimal.label i (GRH.WordField.Minimal.data p N H g) ≐
      inst2 GRH.WordField.Minimal.label j (GRH.WordField.Minimal.data p N H g)) :
    Γ ⊢[PRAAx] ZT.eq (samples.val i (size p N)) (samples.val j (size p N)) := by
  have hit := GRH.WordField.Minimal.label_hit h hg hj same
  have hp := GRH.WordField.base h
  have hn := h.andE₂.andE₁
  rw [samples_at,samples_at]
  let a := signed (size p N) i
  let b := signed (size p N) j
  ipra_cases (eq_or_ne (a.pos+b.neg) (b.pos+a.neg)) as [yes,no] with [hit,hp,hn]
  · exact yes
  · exact .botE _ (hit.impE (different hp hn (i := i) (j := j) no _))

theorem power_weights (h : Γ ⊢[PRAAx] valid p N H) (hg : Γ ⊢[PRAAx] generator p N H g) :
    Γ ⊢[PRAAx] constantOn degreeCode lowerCode samples p N (pairT H g) := by
  unfold constantOn sameWeight
  ipra_enter [_hi,hj,same] with [h,hg] using
    [subst_generator,subst_valid,subst_size,subst_data,subst_inst2,ZT.subst_eq,ZB.subst_val]
  exact power_weight h hg hj same

theorem power_labels (h : Γ ⊢[PRAAx] valid p N H) (hg : Γ ⊢[PRAAx] generator p N H g) :
    Γ ⊢[PRAAx] labels degreeCode lowerCode p N (pairT H g) :=
  .andI (power_components h hg) (.andI (power_starts h g)
    (.andI (GRH.WordField.Minimal.label_sizes h hg) (power_weights h hg)))

theorem canonical_labels (hp : Γ ⊢[PRAAx] Primes.prime p) (hn : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] labels degreeCode lowerCode p N (canonicalData p N) :=
  power_labels (first_valid hp hn) (cyclic (first_valid hp hn))

#print axioms canonical_labels

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
