import IPRADerivations.Algebra.FiniteSeries.RationalPhaseKernel
import IPRADerivations.Algebra.FiniteSeries.RationalPhaseSum

/-! # The cyclic Fourier transform and its inverse phase

A transform value at i is the sum of X^(a i) times the vector at a.
Multiplication by X^(-b i) replaces a by a − b throughout this sum. -/

set_option autoImplicit false
set_option maxHeartbeats 580000
set_option maxRecDepth 8100

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open FiniteAlgebra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Combinatorics.LegendreDigits (dm)
open LeanProofs.IPRA.DiophantineNumberTheory.ModularCertificate (rem_add_congr rem_mul_congr2)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def transformBody : PTm 2 :=
  let m := fstT (fstT (var 1))
  let i := sndT (fstT (var 1))
  phaseVector m (rem (var 0 * i) m) (entry (sndT (var 1)) (var 0))

def phaseTransform (m Y i : PTm n) :=
  coordinateSum transformBody m m (pairT (pairT m i) Y)
ipra_subst phaseTransform [subst_coordinateSum]

theorem transform_term (m Y i a : PTm n) :
    Γ ⊢[PRAAx] inst2 transformBody a (pairT (pairT m i) Y) ≐
      phaseVector m (rem (a*i) m) (entry Y a) := by
  have d := fst_pair (Γ := Γ) (pairT m i) Y
  ipra_congr (phaseVector (var 0) (rem (var 1 * var 2) (var 0)) (entry (var 3) (var 1)) : PTm 4)
    with [d.fstE,.eqRefl a,d.sndE,snd_pair (pairT m i) Y]
    using [transformBody,inst2,subst_phaseVector,rem,subst_ap2,subst_entry]

def shiftedTransformBody : PTm 2 :=
  let m := fstT (fstT (var 1))
  let i := sndT (fstT (var 1))
  let b := fstT (sndT (var 1))
  let Y := sndT (sndT (var 1))
  phaseVector m (rem (frequencyGap m (var 0) b * i) m) (entry Y (var 0))

theorem shifted_transform_term (m Y i b a : PTm n) :
    Γ ⊢[PRAAx] inst2 shiftedTransformBody a (pairT (pairT m i) (pairT b Y)) ≐
      phaseVector m (rem (frequencyGap m a b * i) m) (entry Y a) := by
  have d := fst_pair (Γ := Γ) (pairT m i) (pairT b Y)
  have h := snd_pair (Γ := Γ) (pairT m i) (pairT b Y)
  ipra_congr (phaseVector (var 0) (rem (frequencyGap (var 0) (var 1) (var 2) * var 3) (var 0))
      (entry (var 4) (var 1)) : PTm 5)
    with [d.fstE,.eqRefl a,h.fstE,d.sndE,h.sndE]
    using [shiftedTransformBody,inst2,subst_phaseVector,subst_frequencyGap,rem,subst_ap2,subst_entry]

def inversePhase (m b i : PTm n) := rem (monus m b * i) m
ipra_subst inversePhase [rem,subst_ap2]

theorem phase_gap_product (m b i a : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] rem (frequencyGap m a b * i) m ≐ rem (inversePhase m b i + rem (a*i) m) m := by
  have pos := Common.pos_of_one_le hm
  refine (rem_mul_congr2 pos (Division.rem_idempotent pos) (.eqRefl (rem i m))).eqTrans ?_
  refine (congrAp2 remF ?_ (.eqRefl m)).eqTrans
    (rem_add_congr pos (Division.rem_idempotent pos).eqSymm (Division.rem_idempotent pos).eqSymm)
  ipra_ring

private theorem transform_cell (m b Y i a j : PTm n) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] entry (inst2 shiftedTransformBody a (pairT (pairT m i) (pairT b Y)))
        (rem (inversePhase m b i + j) m) ≐
      entry (inst2 transformBody a (pairT (pairT m i) Y)) j := by
  have hm := le_trans (Common.one_le_succ j) hj
  refine (entry_congr (shifted_transform_term _ _ _ _ _) (.eqRefl _)).eqTrans
    (Prf.eqTrans ?_ (entry_congr (transform_term _ _ _ _) (.eqRefl _)).eqSymm)
  ipra_rw [phase_gap_product m b i a hm] using [subst_entry,subst_phaseVector]
  exact phase_translate _ _ _ _ _ (dm (Common.pos_of_one_le hm) (a*i)).andE₂ hj

theorem inverse_phase_transform (m b Y i : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] phaseVector m (inversePhase m b i) (phaseTransform m Y i) ≐
      coordinateSum shiftedTransformBody m m (pairT (pairT m i) (pairT b Y)) := by
  refine rotate_sum _ _ _ _ _ _ _ (dm (Common.pos_of_one_le hm) (monus m b * i)).andE₂ ?_
  unfold rotatedSamples rotatedColumn
  ipra_enter [hj,_ha] using [subst_pairT,subst_inst2,subst_entry,rem,subst_ap2,subst_inversePhase]
  exact transform_cell _ _ _ _ _ _ hj

#print axioms inverse_phase_transform

end LeanProofs.IPRA.Algebra.FiniteSeries
