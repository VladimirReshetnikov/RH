import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicValuation
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimePairedEvaluation

/-! # Discharging the two possible local fees by a cyclic action

At every evaluation use the integral multiplication matrix U of
the chosen cyclic generator. Its dimension is the index used in
normalizing the determinant valuation. The number of Euler exponents
is at most two, each contributing twice the cost of I−U.
-/

set_option autoImplicit false
set_option maxHeartbeats 290000
set_option maxRecDepth 21000

namespace LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight

open_ipra
open LeanProofs.IPRA.Analysis
open GRH.SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open GRH.TerminalGainPrice (at_variable)
open Primes (prime)
open RationalBlockTriangular (zeroMat)
open RationalCenteredFrame (pred_positive)
open RationalCyclicAction (orbitSum difference difference_budget)
open RationalMatrixAlgebra (integralRect matEq)
open RationalPrimeValuation (value)
open RationalProductValues (pairedOrder discrete_bound)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open Valuation (val)

variable {n : ℕ} {Γ : List (Fm PTm n)} {ℓ q p c j z : PTm n} {a : ZT n}

namespace Evaluation

variable (d : Evaluation) (U k : PTm 2)

def observed (ℓ q p c j z : PTm n) (a : ZT n) :=
  let arg := pairT ℓ z
  let r := inst2 d.i j arg
  let E := inst2 d.E j arg
  let x := d.x.val j arg
  let y := d.y.val j arg
  let m := E*c
  let V := inst2 U j arg
  let e := inst2 k j arg
  le one r ⋏ le one E ⋏ zle (ZT.ofNat (E*r)*a) (x-y) ⋏ le e two ⋏
    integralRect ℓ V m m ⋏
    (matEq (orbitSum V m (pred q)) (zeroMat m m) m m ⋎
     matEq (orbitSum V m (pred p)) (zeroMat m m) m m) ⋏
    zle (ZT.ofNat (pw two ℓ)*(x-y))
      (ZT.ofNat m+ZT.ofNat (pw two ℓ*two*e)*value ℓ (determinant (difference V m) m))

private theorem one_side {V K E : PTm n} {x y : ZT n} (hl : Γ ⊢[PRAAx] prime ℓ)
    (hq : Γ ⊢[PRAAx] le two q)
    (int : Γ ⊢[PRAAx] integralRect ℓ V (E*c) (E*c))
    (zeroSum : Γ ⊢[PRAAx] matEq (orbitSum V (E*c) (pred q)) (zeroMat (E*c) (E*c)) (E*c) (E*c))
    (hk : Γ ⊢[PRAAx] le K two)
    (cap : Γ ⊢[PRAAx] zle (ZT.ofNat (pw two ℓ)*(x-y))
      (ZT.ofNat (E*c)+ZT.ofNat (pw two ℓ*two*K)*value ℓ (determinant (difference V (E*c)) (E*c)))) :
    Γ ⊢[PRAAx] zle (ZT.ofNat (pw two ℓ)*(x-y))
      (ZT.ofNat (E*c*(pw two ℓ*(num 4*val ℓ (pred q))+one))) := by
  have fee := difference_budget (x := x) (y := y) (T := pw two ℓ) (δ := one)
    (p := ℓ) (N := pred q) (U := V) (d := E*c) (e := K) hl (pred_positive hq) int zeroSum hk
    (by ipra_zle zsl cap)
  ipra_zle zsl fee

theorem reads_of_observed (hl : Γ ⊢[PRAAx] prime ℓ)
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (h : Γ ⊢[PRAAx] d.observed U k ℓ q p c j z a) :
    Γ ⊢[PRAAx] d.reads ℓ q p (num 4) c j z a := by
  dsimp only [observed] at h
  ipra_rcases h as ⟨hi,hE,test,hk,int,choice,cap⟩
  dsimp only [reads]
  refine .andI hi (.andI hE (.andI test ?_))
  unfold eitherCap
  refine .orE choice (.orI₁ ?_) (.orI₂ ?_)
  · exact one_side hl.wk hq.wk int.wk .hyp0 hk.wk cap.wk
  · exact one_side hl.wk hp.wk int.wk .hyp0 hk.wk cap.wk

theorem discrete (hl : Γ ⊢[PRAAx] prime ℓ)
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (h : Γ ⊢[PRAAx] d.reads ℓ q p (num 4) one j z a) :
    Γ ⊢[PRAAx] zle a (ZT.ofNat (val ℓ (pairedOrder q p (num 4)))) := by
  have v := d.read_bound hl hq hp h
  unfold allowanceAt at v
  have ht : Γ ⊢[PRAAx] lt one (pw two ℓ) := le_base_pw (le_trans Common.one_le_two hl.andE₁)
  exact discrete_bound (x := a) (y := ZT.ofNat zero) (le_refl one) (le_refl one) ht
    (by ipra_zle 0) (by ipra_zle zsl v)

def observations (t : PTm 2) (q p m N c : PTm 1) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶
    Fm.all (lt (var 0) (Syn.shift (Syn.shift N)) ⟶ prime (var 0) ⟶
      d.observed U k (var 0) (scalarAt q (var 2)) (scalarAt p (var 2))
        (scalarAt c (var 2)) (var 1) (var 2)
        (-value (var 0) (inst2 t (var 1) (pairT (var 0) (var 2))))))

theorem tests_of_observations {Δ : List (Fm PTm 1)} {q p c m N : PTm 1} {t : PTm 2}
    (hq : Δ ⊢[PRAAx] le two q) (hp : Δ ⊢[PRAAx] le two p)
    (h : Δ ⊢[PRAAx] d.observations U k t q p m N c) :
    Δ ⊢[PRAAx] d.tests t q p (num 4) m N c := by
  have hq' : Δ ⊢[PRAAx] le two (scalarAt q (var 0)) := by rw [at_variable]; exact hq
  have hp' : Δ ⊢[PRAAx] le two (scalarAt p (var 0)) := by rw [at_variable]; exact hp
  unfold tests
  ipra_enter [hj] with [hq',hp'] using [subst_scalarAt]
  have row := h.allOpen.wk.impE hj
  refine .allI (.impI (.impI ?_))
  have guard := (row.allOpen.wk.wk.impE Prf.hyp1).impE Prf.hyp0
  rw [show scalarAt (num 4) (var 2 : PTm 3) = num 4 by simp only [scalarAt,PTm.subst_num]]
  refine d.reads_of_observed (ℓ := var 0) (q := scalarAt q (var 2)) (p := scalarAt p (var 2))
    (c := scalarAt c (var 2)) (j := var 1) (z := var 2)
    (a := -value (var 0) (inst2 t (var 1) (pairT (var 0) (var 2)))) U k Prf.hyp0 ?_ ?_ guard
  · simpa only [Fm.shift,subst_le,scalarAt,Syn.subst_subst,Syn.subst_var,PTm.subst_succ,PTm.subst_zero,
      two,one,show Fin.succ (1 : Fin 2) = 2 from rfl] using hq'.shift.wk.wk
  · simpa only [Fm.shift,subst_le,scalarAt,Syn.subst_subst,Syn.subst_var,PTm.subst_succ,PTm.subst_zero,
      two,one,show Fin.succ (1 : Fin 2) = 2 from rfl] using hp'.shift.wk.wk

#print axioms reads_of_observed
#print axioms discrete
#print axioms tests_of_observations

end Evaluation
end LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight
