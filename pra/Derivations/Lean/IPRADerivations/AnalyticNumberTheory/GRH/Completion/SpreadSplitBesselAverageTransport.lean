import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselAverageKernel
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSplitUnipotentTransport

/-! # Conjugation invariance of the rational Bessel coefficient

The transport equation g j = i g avoids a convention choice for
the inverse. For pure i use its phase. Otherwise the reverse
transport shows both coefficients vanish. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 24500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open SpreadSplit.Dilation (slot subst_slot subst_phase)
open GaussianRationalHorner (qzero)
open SpreadClassMass (unitPhase subst_unitPhase)
open SpreadDualVolume (dimension upper)
open SpreadKrylov (cut_after cut_before subst_cut)
open SpreadSingular (field toGroup toGroup_read)
open Rows (pure keep_inverse transport_pure transport_phase pure_of_slot slot_of_pure rankPhase)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q r k f i j g : PTm n}

theorem rationalAt_pure (e : Γ ⊢[PRAAx] field q (dimension r k))
    (hi : Γ ⊢[PRAAx] lt i (Tuple.total q (dimension r k) f)) (h : Γ ⊢[PRAAx] pure q r k f i) :
    Γ ⊢[PRAAx] rationalAt q r k f (toGroup q (dimension r k) f i) ≐
      unitPhase q zero (rankPhase q r k f i) := by
  dsimp only [rationalAt,rankPhase]
  ipra_rw [(toGroup_read e hi).andE₂] using [subst_cut,subst_slot,subst_unitPhase,subst_phase]
  exact cut_before _ _ (slot_of_pure e.andE₁ hi h)

theorem rationalAt_miss (e : Γ ⊢[PRAAx] field q (dimension r k))
    (hi : Γ ⊢[PRAAx] lt i (Tuple.total q (dimension r k) f))
    (h : Γ ⊢[PRAAx] le (pw q (upper r k*f)) (slot q r k f (Tuple.code q (dimension r k) f i))) :
    Γ ⊢[PRAAx] rationalAt q r k f (toGroup q (dimension r k) f i) ≐ qzero := by
  dsimp only [rationalAt]
  ipra_rw [(toGroup_read e hi).andE₂] using [subst_cut,subst_slot,subst_unitPhase,subst_phase]
  exact cut_after _ _ h

private theorem unit_congr (q : PTm n) (h : Γ ⊢[PRAAx] i ≐ j) :
    Γ ⊢[PRAAx] unitPhase q zero i ≐ unitPhase q zero j := by
  ipra_rw [h] using [subst_unitPhase]

theorem rationalAt_transport (e : Γ ⊢[PRAAx] field q (dimension r k)) (hk : Γ ⊢[PRAAx] le one k)
    (a : Γ ⊢[PRAAx] Rows.accepted q r k f g)
    (hi : Γ ⊢[PRAAx] lt i (Tuple.total q (dimension r k) f))
    (hj : Γ ⊢[PRAAx] lt j (Tuple.total q (dimension r k) f))
    (tr : Γ ⊢[PRAAx] Tuple.move false q (dimension r k) f g j ≐ Tuple.move false q (dimension r k) f i g) :
    Γ ⊢[PRAAx] rationalAt q r k f (toGroup q (dimension r k) f j) ≐
      rationalAt q r k f (toGroup q (dimension r k) f i) := by
  let pos := fun x => slot q r k f (Tuple.code q (dimension r k) f x)
  let size := pw q (upper r k*f)
  ipra_cases lt_or_le (pos i) size as [hit,miss] with [e,hk,a,hi,hj,tr]
  · have b := pure_of_slot e.andE₁ hit
    have c := transport_pure e hk a hi hj tr b
    refine (rationalAt_pure e hj c).eqTrans (Prf.eqTrans ?_ (rationalAt_pure e hi b).eqSymm)
    exact unit_congr q (transport_phase e hk a hi hj tr b)
  ipra_cases lt_or_le (pos j) size as [hit,outside] with [e,hk,a,hi,hj,tr,miss]
  · have hq := e.andE₁
    have inv : _ ⊢[PRAAx] Rows.accepted q r k f (Tuple.move true q (dimension r k) f g zero) :=
      .andI (Tuple.move_lt true hq a.andE₁ (Tuple.total_pos _ _ hq)) (keep_inverse hq a.andE₁ a.andE₂)
    have back := Tuple.reverse_transport hq a.andE₁ hi hj tr
    have b := transport_pure e hk inv hj hi back (pure_of_slot hq hit)
    exact lt_irrefl _ _ (lt_of_lt_of_le (slot_of_pure hq hi b) miss)
  exact (rationalAt_miss e hj outside).eqTrans (rationalAt_miss e hi miss).eqSymm

#print axioms rationalAt_pure
#print axioms rationalAt_miss
#print axioms rationalAt_transport

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
