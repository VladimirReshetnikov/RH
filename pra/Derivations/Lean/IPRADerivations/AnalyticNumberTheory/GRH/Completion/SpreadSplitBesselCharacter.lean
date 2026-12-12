import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselProgram

/-! The normalized matrices have the prescribed trace on
every survivor. This discharges both phase hypotheses
of the class-mean estimate for every amplitude table. -/

set_option autoImplicit false
set_option maxHeartbeats 400000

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
open GaussianRationalMetric (qsub)
open GaussianRationalNaturalScale (naturalPoint)
open GaussianPositiveRealArithmetic (positive)
open SpreadClassPairing (meanEnergy)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem character_read (U : PTm 2) (p r k s d q z i : PTm n) (hd : Γ ⊢[PRAAx] le one d) :
    let x := datum p r k s d q z
    Γ ⊢[PRAAx] inst2 (character (action U)) i (pairT d x) ≐ value p r k s d x i := by
  intro x
  refine (character_at _ _ _ _).eqTrans ?_
  ipra_rw [action_at] using [SpreadMatrixTrace.subst_tr]
  exact trace _ _ _ hd (response_canonical _ _ _ _ _ _ _)

theorem original (U : PTm 2) (p r k s d q z : PTm n) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] raw (character (action U)) (table clockProgram) p r k s
      (pairT d (datum p r k s d q z)) := by
  unfold raw rawAt
  ipra_enter [_hi] with [hd] using [subst_survivors,subst_dimension,subst_datum,
    subst_response,subst_groupWord]
  exact character_read _ _ _ _ _ _ _ _ _ hd

theorem mass (U : PTm 2) (p r k s d q z x : PTm n)
    (pr : Γ ⊢[PRAAx] Primes.prime p) (hs : Γ ⊢[PRAAx] le (two*s) (pred p))
    (hd : Γ ⊢[PRAAx] le one d) :
    let G := survivors p (dimension r k) s
    let y := pairT d (datum p r k s d q z)
    Γ ⊢[PRAAx] positive (qsub (naturalPoint two)
      (meanEnergy (character (action U)) (forLevel conjugate) G G x y)) :=
  energy _ _ p r k s d (packet r k d q z) x pr hs (law _ _ _ _ _ _ pr.andE₁)
    (original U p r k s d q z hd)

#print axioms character_read
#print axioms original
#print axioms mass

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
