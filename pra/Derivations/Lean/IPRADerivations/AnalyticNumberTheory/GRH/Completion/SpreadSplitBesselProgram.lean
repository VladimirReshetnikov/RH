import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselMatrix

/-! Attach the chain dimensions, source dimension, sample
clock and remaining amplitude data to the split level. Read
each group element from the survivor enumeration. -/

set_option autoImplicit false
set_option maxHeartbeats 360000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel

open_ipra exports
open SpreadSingular (survivors subst_survivors)
open SpreadDualVolume (dimension matrices subst_dimension subst_matrices)
open LeanProofs.IPRA.Analysis
open SpreadSingular (groupWord subst_groupWord)
open SpreadDualVolume (upper subst_upper)
open Dilation (raw rawAt phase slot response subst_slot subst_phase subst_response)
open SpreadKrylov (cut cut_before cut_after subst_cut)
open GaussianRationalHorner (qzero canonical)
open GaussianRationalMetric (qsub_canonical)
open SpreadClassPairing (character character_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def packet (r k d q z : PTm n) := pairT (pairT r k) (pairT d (pairT q z))
def datum (p r k s d q z : PTm n) := input p (dimension r k) s (packet r k d q z)
def clockProgram : PTm 1 := fstT (sndT (sndT (sndT (var 0))))
def value (p r k s d x i : PTm n) :=
  response (table clockProgram) p r k s (pairT d x) (groupWord p (dimension r k) s i)
def action (U : PTm 2) : PTm 2 :=
  let x := var 1
  let a := fstT x
  let b := sndT x
  let d := fstT (sndT b)
  let v := value (fstT (fstT a)) (fstT (fstT b)) (sndT (fstT b)) (sndT a) d x (var 0)
  matrix (inst2 U (var 0) (sndT (sndT (sndT b)))) d v

ipra_subst packet
ipra_subst datum
ipra_subst value

theorem clock_at (p r k s d q z : PTm n) :
    Γ ⊢[PRAAx] inst1 clockProgram (datum p r k s d q z) ≐ q := by
  unfold datum input packet
  ipra_eval [inst1,clockProgram]

theorem action_at (U : PTm 2) (p r k s d q z i : PTm n) :
    let x := datum p r k s d q z
    Γ ⊢[PRAAx] inst2 (action U) i x ≐ matrix (inst2 U i z) d (value p r k s d x i) := by
  intro x
  change Γ ⊢[PRAAx] Syn.subst ![i,x] (action U) ≐ _
  simp only [action,subst_matrix,subst_value,subst_inst2,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  unfold x datum input packet parameters
  ipra_pair_simp using [subst_matrix,subst_value,subst_inst2]

theorem response_canonical (p r k s d x w : PTm n) :
    Γ ⊢[PRAAx] canonical (response (table clockProgram) p r k s (pairT d x) w) := by
  unfold response
  ipra_cases (lt_or_le (slot p r k s w) (pw p (upper r k*s))) as [yes,no]
  · ipra_rw [cut_before _ _ yes,table_at] using [GaussianRationalHorner.subst_canonical]
    exact qsub_canonical _ _
  · ipra_rw [cut_after _ _ no] using [GaussianRationalHorner.subst_canonical]
    exact GaussianRationalHorner.ofGaussian_canonical _ _ (le_refl _)

#print axioms clock_at
#print axioms action_at
#print axioms response_canonical

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
