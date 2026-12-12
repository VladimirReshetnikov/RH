import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadClassTableTrace

/-! Finite rational character identity for a pair of residues.
The product of the two normalized phases is the average of the
single comparison kernel over the nonzero scalar multiples of
the first residue. All identities hold in the object theory. -/

set_option autoImplicit false
set_option maxHeartbeats 520000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadClassMass

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qadd qzero)
open GaussianRationalNaturalScale (naturalPoint natScale natScale_canonical subst_natScale)
open GaussianRationalMonicReconstruction (spikeSum spike_sum spike_body_at subst_spikeData active_on)
open GaussianRationalRiemannRefinement (constantBody constant_sum)
open GaussianRationalSyntheticDivision (qadd_congr qsub_congr)
open GaussianRationalFiniteSum (sum)
open SpreadGramError (unitFraction subst_unitFraction)
open PowerResidue (res)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem swap_phase (J u v : PTm n) (hj : Γ ⊢[PRAAx] le two J) :
    Γ ⊢[PRAAx] unitPhase J u v ≐ unitPhase J v u := by
  ipra_cases (eq_or_ne v u) as [hit,miss] with [hj]
  · exact (unit_hit _ _ _ hj hit).eqTrans (unit_hit _ _ _ hj hit.eqSymm).eqSymm
  · exact (unit_miss _ _ _ miss).eqTrans
      (unit_miss _ _ _ (.impI (miss.wk.impE Prf.hyp0.eqSymm))).eqSymm

def phaseRow : PTm 2 := unitPhase (fstT (var 1)) (sndT (var 1)) (var 0)

theorem phase_row_at (J u i : PTm n) :
    Γ ⊢[PRAAx] inst2 phaseRow i (pairT J u) ≐ unitPhase J u i := by
  ipra_eval [phaseRow,subst_unitPhase]

theorem phase_complete (J u : PTm n) (hu : Γ ⊢[PRAAx] lt u J) :
    Γ ⊢[PRAAx] sum phaseRow J (pairT J u) ≐ qzero := by
  let V := unitFraction (pred J)
  have e : Γ ⊢[PRAAx] sum phaseRow J (pairT J u) ≐
      GaussianRationalMetric.qsub (spikeSum u (natScale J V) J) (sum constantBody J V) := by
    unfold spikeSum V
    ipra_qsum_congr [hi] using [subst_spikeData,subst_natScale,subst_unitFraction]
    exact (phase_row_at _ _ _).eqTrans (qsub_congr (spike_body_at _ _ _).eqSymm (.eqRefl _))
  have active := (spike_sum u _ J (natScale_canonical J V)).eqTrans (active_on _ _ _ hu)
  exact e.eqTrans ((qsub_congr active (constant_sum V J)).eqTrans (by ipra_gauss_eq))

theorem phase_omit (J u : PTm n) (hj : Γ ⊢[PRAAx] le two J) (hu : Γ ⊢[PRAAx] lt u J) :
    Γ ⊢[PRAAx] qadd (unitPhase J u zero)
      (sum (shiftBody phaseRow) (pred J) (pairT J u)) ≐ qzero := by
  have s := phase_complete J u hu
  have pos := Common.pos_of_two_le hj
  ipra_qsum_shift with [pos] at s
  exact (qadd_congr (phase_row_at _ _ _).eqSymm (.eqRefl _)).eqTrans s

theorem phase_res (J a b i : PTm n) (hj : Γ ⊢[PRAAx] le two J)
    (ha : Γ ⊢[PRAAx] gcd a J ≐ one)
    (hb : Γ ⊢[PRAAx] lt b J) (hi : Γ ⊢[PRAAx] lt i J) :
    Γ ⊢[PRAAx] unitPhase J b (rem (a*i) J) ≐ unitPhase J (res a J b) i := by
  refine Prf.eqTrans ?_ (unit_phase _ _ _ _ _ hj ha hi)
  ipra_rw [Euler.rem_small hj hb] using [subst_unitPhase, subst_phase,subst_unitFraction]

#print axioms phase_omit
#print axioms phase_res

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadClassMass
