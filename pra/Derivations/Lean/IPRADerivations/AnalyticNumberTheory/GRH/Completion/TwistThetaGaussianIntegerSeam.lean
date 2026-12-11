import IPRADerivations.Analysis.Integration.Moments.Even.GaussianFourierFrequencyCancellation
import IPRADerivations.Core.EvalTactics
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaFejerCesaro
import IPRADerivations.Analysis.Integration.Moments.Even.GaussianFourierPeriodizationTail

/-! At the literal seam, the original periodization reads the
ordinary Gaussian values at integer points, with a single endpoint. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaGaussianIntegerSeam

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit)
open GaussianFourierFrequencyCancellation (weight_cancel)
open GaussianFourierMomentCommonGrid (weight subst_weight)
open GaussianFourierPeriodization (paired paired_at pairedBody rowData subst_rowData period)
open GaussianFourierPeriodizationTail (node_decay)
open GaussianRationalFiniteSum (sum sum_shift_first)
open GaussianRationalHorner (qadd)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalSyntheticDivision (qadd_congr qsub_congr qadd_sub_cancel)
open QSumTactics (qsum_compile_add qsum_read_add)
open TwistThetaFejerCesaro (bilateral)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def data (q c d : PTm n) : PTm n := pairT q (pairT c d)
ipra_subst data

def body : PTm 2 := weight (fstT (var 1)) (var 0) one (fstT (sndT (var 1))) (sndT (sndT (var 1)))

theorem weight_at (q c d i : PTm n) :
    Γ ⊢[PRAAx] inst2 body i (data q c d) ≐ weight q i one c d := by
  have pq : Γ ⊢[PRAAx] fstT (data q c d) ≐ q := fst_pair _ _
  have pc : Γ ⊢[PRAAx] fstT (sndT (data q c d)) ≐ c := by ipra_pair_simp using [data]
  have pd : Γ ⊢[PRAAx] sndT (sndT (data q c d)) ≐ d := by ipra_pair_simp using [data]
  change Γ ⊢[PRAAx] Syn.subst ![i, data q c d] body ≐ _
  simp only [body, subst_weight, subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one,
    one, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]
  ipra_congr (weight (var 0) (var 1) one (var 2) (var 3) : PTm 4)
    with [pq, .eqRefl i, pc, pd] using [subst_weight]

private theorem pair_at_seam (q c d P k : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] paired q c d P k zero ≐
      qadd (weight q k one c d) (weight q (succ k) one c d) := by
  have first : Γ ⊢[PRAAx] weight q (k*P+zero) P c d ≐ weight q (k*P) (one*P) c d := by
    ipra_congr (weight (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
      with [.eqRefl q, add_zero _, (one_mul P).eqSymm, .eqRefl c, .eqRefl d] using [subst_weight]
  have second : Γ ⊢[PRAAx] weight q (monus (succ k*P) zero) P c d ≐ weight q (succ k*P) (one*P) c d := by
    ipra_congr (weight (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
      with [.eqRefl q, monus_zero _, (one_mul P).eqSymm, .eqRefl c, .eqRefl d] using [subst_weight]
  exact qadd_congr (first.eqTrans (weight_cancel q k one c d P (le_refl one) hd hP))
    (second.eqTrans (weight_cancel q (succ k) one c d P (le_refl one) hd hP))

private theorem seam_sum (q c d P K : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] period q c d P K zero ≐
      qadd (sum body K (data q c d)) (sum (shiftBody body) K (data q c d)) := by
  let x := data q c d
  let f := shiftBody body
  refine (?_ : Γ ⊢[PRAAx] period q c d P K zero ≐
    sum (GaussianInverseBinomialRows.pairAddBody body f) K (pairT x x)).eqTrans
    (qsum_compile_add body f K x x (.eqRefl _) (.eqRefl _)).eqSymm
  unfold period
  apply GaussianRationalFiniteSum.sum_congr_bounded
  ipra_enter [_live] with [hP, hd] using [x, Syn.shift, subst_data, subst_pairT, subst_rowData, one]
  let sh (w : PTm n) := Syn.shift w
  let k : PTm (n+1) := var 0
  let Δ := lt k (sh K) :: Γ.map Fm.shift
  let x' := data (sh q) (sh c) (sh d)
  have eq := (paired_at (Γ := Δ) (sh q) (sh c) (sh d) (sh P) k zero).eqTrans
    (pair_at_seam (sh q) (sh c) (sh d) (sh P) k hP hd)
  have first := weight_at (Γ := Δ) (sh q) (sh c) (sh d) k
  have second : Δ ⊢[PRAAx] inst2 f k x' ≐ weight (sh q) (succ k) one (sh c) (sh d) := by
    simpa only [f, inst2_shiftBody] using weight_at (Γ := Δ) (sh q) (sh c) (sh d) (succ k)
  exact eq.eqTrans (qsum_read_add body f k x' x' first second).eqSymm

/-- The original seam is the exact explicitly cut bilateral integer
sum plus one copy of the boundary Gaussian observation. -/
theorem seam_readback (q c d P N : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] period q c d P (succ N) zero ≐
      qadd (bilateral body N (data q c d)) (weight q (succ N) one c d) := by
  let x := data q c d
  let f := shiftBody body
  have first := sum_shift_first (Γ := Γ) body N x
  have last := (GaussianRationalFiniteSum.sum_succ (Γ := Γ) f N x).eqTrans
    (qadd_congr (.eqRefl _) (by simpa only [f, x, inst2_shiftBody] using weight_at (Γ := Γ) q c d (succ N)))
  exact (seam_sum q c d P (succ N) hP hd).eqTrans
    ((qadd_congr first last).eqTrans (by unfold bilateral; ipra_gauss_eq))

/-- With the original Gaussian clock paid, the one endpoint has its
reciprocal-square bound on the literal grid. -/
theorem seam_distance (q c d P N : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hc : Γ ⊢[PRAAx] le one c) (hd : Γ ⊢[PRAAx] le one d)
    (hour : Γ ⊢[PRAAx] le (two*c*(succ N*succ N)) (unit q)) :
    Γ ⊢[PRAAx] distanceBounded (period q c d P (succ N) zero)
      (bilateral body N (data q c d)) (two*d) (c*(succ N*succ N)) := by
  let A := bilateral body N (data q c d)
  let O := weight q (succ N) one c d
  let a := GaussianEulerIntegrandName.decayPoint (c*(succ N*succ N)) (d*(one*one))
  let f := GaussianGammaCanonicalExponent.constantF
  have code : Γ ⊢[PRAAx] GaussianRationalHorner.canonical O :=
    GaussianRadiusExponentialName.sample_canonical f (GaussianNameBounds.U f a) q a
  have eq := (qsub_congr (seam_readback q c d P N hP hd) (.eqRefl A)).eqTrans (qadd_sub_cancel A O code)
  have read : Γ ⊢[PRAAx] le (succ N*one) (succ N) :=
    le_congr (Common.mul_one_right _).eqSymm (.eqRefl _) (le_refl _)
  exact bound_congr eq.eqSymm (.eqRefl _) (.eqRefl _)
    (node_decay q (succ N) one c d (succ N) (succ N) (le_refl one) hc hd (Common.one_le_succ _) read (le_refl _) hour)

#print axioms seam_readback
#print axioms seam_distance

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaGaussianIntegerSeam
