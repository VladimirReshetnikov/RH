import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselParameter
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitDiagonalTests

/-! Apply the normalized chain estimate to a character
with arbitrary external matrix data. The original input
is carried unchanged through the scalar conjugations. -/

set_option autoImplicit false
set_option maxHeartbeats 430000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel

open_ipra exports
open SpreadSingular (survivors subst_survivors)
open SpreadDualVolume (dimension matrices subst_dimension subst_matrices)
open LeanProofs.IPRA.Analysis
open SpreadSingular (nonempty field groupWord subst_groupWord)
open SpreadKrylov (cut subst_cut)
open SpreadClassPairing (meanEnergy)
open GaussianRationalMetric (qsub)
open GaussianRationalSyntheticDivision (qsub_congr)
open GaussianPositiveRealArithmetic (positive positive_congr)
open GaussianRationalNaturalScale (naturalPoint)
open Dilation (key raw rawAt phase response subst_response)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem law_front (Z : PTm 2) (p y u : PTm n) (h : Γ ⊢[PRAAx] Phase.tableLaw Z p y) :
    Γ ⊢[PRAAx] Phase.tableLaw (front Z) p (pairT y u) := by
  refine .andI ((front_at _ _ _ _).eqTrans h.andE₁) (Prf.eqTrans ?_ h.andE₂)
  ipra_qsum_congr [_hi]
  exact front_at _ _ _ _

theorem raw_front (Y Z : PTm 2) (p r k s y u : PTm n) (h : Γ ⊢[PRAAx] raw Y Z p r k s y) :
    Γ ⊢[PRAAx] raw (front Y) (front Z) p r k s (pairT y u) := by
  unfold raw rawAt at h ⊢
  ipra_enter [hi] using [subst_survivors,subst_dimension,subst_response,subst_groupWord]
  have e := h.allOpen
  simp only [Syn.shift,subst_survivors,subst_dimension] at e
  refine (front_at _ _ _ _).eqTrans ((e.wk.impE hi).eqTrans ?_)
  unfold response
  ipra_rw [front_at] using [subst_cut]

theorem energy (Y Z : PTm 2) (p r k s d u x : PTm n) (pr : Γ ⊢[PRAAx] Primes.prime p)
    (hs : Γ ⊢[PRAAx] le (two*s) (pred p)) :
    let N := dimension r k
    let G := survivors p N s
    let y := pairT d (input p N s u)
    (Γ ⊢[PRAAx] Phase.tableLaw Z p y) →
    (Γ ⊢[PRAAx] raw Y Z p r k s y) →
    (Γ ⊢[PRAAx] positive (qsub (naturalPoint two)
      (meanEnergy Y (forLevel conjugate) G G x y))) := by
  intro N G y law h
  let v := normalizedInput p r k s
  have f : Γ ⊢[PRAAx] field p N := .andI pr.andE₁ (.andI (by ipra_le! using [N,dimension]) pr)
  have e := Dilation.tests (front Y) (front Z) p r k s y pr
    (law_front _ _ _ _ law) (raw_front _ _ _ _ _ _ _ _ h)
  have tr := Phase.trace _ _ _ _ _ _ _ _ pr e
  have m := trace_energy _ _ _ _ p N s x y v f tr
  have eq := (m.eqTrans (energy_level _ _ _ _ _ _ _ _)).eqTrans
    ((energy_front Y p N s G y (input p N s v)).eqTrans (energy_level Y p N s G x d u).eqSymm)
  exact positive_congr (qsub_congr (.eqRefl _) eq) (normalized_mass p r k s y pr hs)

#print axioms law_front
#print axioms raw_front
#print axioms energy

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
