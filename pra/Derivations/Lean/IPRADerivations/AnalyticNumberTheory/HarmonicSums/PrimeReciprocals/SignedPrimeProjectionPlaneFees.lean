import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeProjectionPlaneCharges
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeCombinations

/-! # Sum the integer entries of the two plane charges

All comparisons are equalities at the tested primes. The column sums
read just the numerator and denominator programs and three integers. -/

set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 25000

namespace LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight.Projection

open_ipra
open LeanProofs.IPRA.Analysis
open Fermat (subst_prime)
open GaussianRationalSyntheticBounds (natCode)
open GRH.SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open GRH.TerminalDeterminantProduct (primeMajorant)
open GRH.TerminalEmbeddingSource (fees_at)
open GRH.TerminalGainPrice (at_variable)
open Primes (prime)
open RationalDivision (reciprocal)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p y : PTm n} {Q T : PTm 1}

def columnSum (B : ZB) (m : PTm 1) : ZB :=
  let z := B.sum (scalarAt m (var 1 : PTm 2)) (pairT (var 0) (var 1))
  ⟨z.pos,z.neg⟩

theorem column_at (B : ZB) (m : PTm 1) (p y : PTm n) :
    (columnSum B m).val p y = B.sum (scalarAt m y) (pairT p y) := by
  change ZT.subst ![p,y] (B.sum (scalarAt m (var 1)) (pairT (var 0) (var 1))) = _
  simp only [ZB.subst_sum,subst_scalarAt,subst_pairT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]

theorem main_fees (c m : PTm 1) (C D : PTm 2)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le one (scalarAt Q y))
    (ht : Γ ⊢[PRAAx] le one (scalarAt T y)) :
    let r := (repeatedPlane Q T).ratio one (powerReadings (succ C) (succ D) c)
    Γ ⊢[PRAAx] ZT.eq (((finiteValues r).feeSum m).val p y)
      ((columnSum (chargeBody Q T c C D) m).val p y) := by
  intro r
  apply ZT.derive
  rw [Family.feeSum,fees_at,column_at]
  apply ZB.toZ_sum_congr
  ipra_enter [_hi] with [hp,hq,ht] using [subst_prime,subst_scalarAt]
  exact charge_entry _ c C D hp hq ht

theorem reference_fees (m : PTm 1)
    (hp : Γ ⊢[PRAAx] prime p) (ht : Γ ⊢[PRAAx] le one (scalarAt T y)) :
    let w := reciprocal (natCode (repeatTerm T))
    Γ ⊢[PRAAx] ZT.eq (((finiteValues w).feeSum m).val p y)
      ((columnSum (referenceBody T) m).val p y) := by
  intro w
  apply ZT.derive
  rw [Family.feeSum,fees_at,column_at]
  apply ZB.toZ_sum_congr
  ipra_enter [_hi] with [hp,ht] using [subst_prime,subst_scalarAt]
  exact reference_entry _ hp ht

def planeFees (Q T c : PTm 1) (C D : PTm 2) (m k : PTm 1) :=
  combine (columnSum (chargeBody Q T c C D) m) (columnSum (referenceBody T) k) one

theorem plane_fees (c m k : PTm 1) (C D : PTm 2)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le one (scalarAt Q y))
    (ht : Γ ⊢[PRAAx] le one (scalarAt T y)) :
    let r := (repeatedPlane Q T).ratio one (powerReadings (succ C) (succ D) c)
    let w := reciprocal (natCode (repeatTerm T))
    let b := combine ((finiteValues r).feeSum m) ((finiteValues w).feeSum k) one
    Γ ⊢[PRAAx] ZT.eq (b.val p y) ((planeFees Q T c C D m k).val p y) := by
  intro r w b
  apply ZT.derive
  dsimp only [b,planeFees,r,w]
  rw [ZT.toZ_eq (combine_at _ _ _ _ _),ZT.toZ_eq (combine_at _ _ _ _ _)]
  simp only [ZT.toZ_add,ZT.toZ_mul,ZT.toZ_eq (main_fees c m C D hp hq ht),
    ZT.toZ_eq (reference_fees k hp ht)]

theorem plane_columns {Δ : List (Fm PTm 1)} (c m k N : PTm 1) (C D : PTm 2)
    (hq : Δ ⊢[PRAAx] le one Q) (ht : Δ ⊢[PRAAx] le one T) :
    let r := (repeatedPlane Q T).ratio one (powerReadings (succ C) (succ D) c)
    let w := reciprocal (natCode (repeatTerm T))
    let b := combine ((finiteValues r).feeSum m) ((finiteValues w).feeSum k) one
    let f := planeFees Q T c C D m k
    Δ ⊢[PRAAx] primeMajorant (combine f f one) (combine b b one) N ⋏
      primeMajorant (combine b b one) (combine f f one) N := by
  intro r w b f
  have q : Δ ⊢[PRAAx] le one (scalarAt Q (var 0)) := by rw [at_variable]; exact hq
  have t : Δ ⊢[PRAAx] le one (scalarAt T (var 0)) := by rw [at_variable]; exact ht
  have a : Δ ⊢[PRAAx] primeMajorant f b N := by
    unfold primeMajorant
    ipra_enter [_hi,hp] with [q,t] using [subst_scalarAt]
    exact PolynomialBisection.zle_congr (ZT.toZ_eq (plane_fees c m k C D hp q t)) rfl
      (PolynomialBisection.zle_refl _)
  have z : Δ ⊢[PRAAx] primeMajorant b f N := by
    unfold primeMajorant
    ipra_enter [_hi,hp] with [q,t] using [subst_scalarAt]
    exact PolynomialBisection.zle_congr rfl (ZT.toZ_eq (plane_fees c m k C D hp q t))
      (PolynomialBisection.zle_refl _)
  exact .andI (prime_combine one a a) (prime_combine one z z)

#print axioms plane_columns
#print axioms main_fees
#print axioms reference_fees
#print axioms plane_fees

end LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight.Projection
