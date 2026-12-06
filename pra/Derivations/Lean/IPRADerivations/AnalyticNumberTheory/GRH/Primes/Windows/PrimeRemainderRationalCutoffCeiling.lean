import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderRationalCutoffMonotonicity
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderWindowIntegerSmoothing

/-! The fractional smoothing can be compared with the actual integer
smoothing at the ceiling, with the same harmonic weights and exact
readback of both factorial denominators. -/

set_option autoImplicit false
set_option maxHeartbeats 720000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderRationalCutoffCeiling

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open GeometricPrimeCoefficientMass (coefficient_at)
open PrimeRemainderGeometricHinge (arithmeticCoefficient)
open PrimeRemainderHarmonicBound (SmoothingData smoothedBody smoothedNumerator)
open PrimeRemainderRationalCutoffMonotonicity (body body_at numerator parameters smoothing_cross_order subst_parameters)
open PrimeRemainderWindowIntegerSmoothing
  (atCutoff at_cutoff_value normalizations_at_index smoothed_body_at_cutoff)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def scaledBody (f : PTm 2) : PTm 2 :=
  fstT (var 1)*inst2 f (var 0) (sndT (var 1))

private theorem scaled_entry (f : PTm 2) (c i x : PTm n) :
    Γ ⊢[PRAAx] inst2 (scaledBody f) i (pairT c x) ≐ c*inst2 f i x := by
  change Γ ⊢[PRAAx] Syn.subst ![i,pairT c x] (scaledBody f) ≐ _
  simp only [scaledBody,PTm.subst_mul,subst_inst2,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  exact congrMul (fst_pair c x) (congrInst2 f (.eqRefl _) (snd_pair c x))

private theorem scaled_sum (f : PTm 2) (c N x : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF (scaledBody f)) N (pairT c x) ≐ c*ap2 (sumF f) N x := by
  apply sum_scale_bounded
  ipra_enter [i] using [subst_inst2,subst_pairT]
  exact scaled_entry f (Syn.shift c) (var 0) (Syn.shift x)

/-- At an integer n within the factorial coverage, the fractional
smoothing numerator at n/1 is exactly the ordinary integer smoother
after clearing the two factorials. -/
theorem integer_normalization (data : SmoothingData) (k x : PTm n)
    (hK : Γ ⊢[PRAAx] le k (scalarAt data.cutoff x)) :
    let X := scalarAt data.cutoff x
    let y := pairT k x
    Γ ⊢[PRAAx] fact k*numerator (arithmeticCoefficient data) (succ k) k one x ≐
      fact X*smoothedNumerator (atCutoff data) y := by
  intro X y
  let f := arithmeticCoefficient data
  let g := smoothedBody (atCutoff data)
  let u := parameters (fact k) k one x
  let v := pairT (fact X) y
  have rows : Γ ⊢[PRAAx] ap2 (sumF (body f)) (succ k) u ≐ ap2 (sumF (scaledBody g)) (succ k) v := by
    apply sum_congr_bounded
    ipra_enter [i] with [hK] using [subst_parameters,subst_pairT,subst_inst2,Syn.shift,fact,subst_ap2,
      one,PTm.subst_succ,PTm.subst_zero,u,v,y,X,scalarAt,Syn.subst_subst]
    let Δ := lt (var 0) (succ (Syn.shift k)) :: Γ.map Fm.shift
    let j : PTm (n+1) := var 0
    let K := Syn.shift k
    let s := Syn.shift x
    let T := scalarAt data.cutoff s
    have hj : Δ ⊢[PRAAx] le j K := Order.le_of_lt_succ i
    have read := body_at (Γ := Δ) f j (fact K) K one s
    have frac : Δ ⊢[PRAAx] fact K*(inst2 f j s*monus K (one*j)) ≐ fact K*(inst2 f j s*monus K j) :=
      congrMul (.eqRefl _) (congrMul (.eqRefl _) (congrMonus (.eqRefl _) (one_mul j)))
    have normalize := normalizations_at_index (Γ := Δ) (scalarAt data.twist s) (scalarAt data.modulus s)
      (scalarAt data.mesh s) (fact (scalarAt data.horizon s)) T K j hj hK
    have decoded := (scaled_entry (Γ := Δ) g (fact T) j (pairT K s)).eqTrans
      (congrMul (.eqRefl _) (smoothed_body_at_cutoff data K j s))
    have coef := coefficient_at data j s
    change inst2 f j s = _ at coef
    dsimp only [T] at normalize
    rw [← coef] at normalize
    simpa only [Δ,T,K,s,j,Syn.shift,scalarAt] using read.eqTrans (frac.eqTrans (normalize.eqTrans decoded.eqSymm))
  have scale := (PrimeRemainderRationalCutoffMonotonicity.scaled_sum f (succ k) (fact k) k one x).eqSymm.eqTrans
    (rows.eqTrans (scaled_sum g (fact X) (succ k) y))
  have same := congrAp2 (Γ := Γ) (sumF g) (congrSucc (at_cutoff_value data k x).eqSymm) (.eqRefl y)
  exact scale.eqTrans (congrMul (.eqRefl _) same)

/-- Compare the exact fractional smoothing with the repository's
ordinary integer smoother at any greater cutoff n, including the
ceiling. The unchanged harmonic factorial is common to both sides. -/
theorem smoothing_against_ceiling (data : SmoothingData) (a b k x : PTm n)
    (hK : Γ ⊢[PRAAx] le k (scalarAt data.cutoff x)) (hCut : Γ ⊢[PRAAx] le a (k*b)) :
    let X := scalarAt data.cutoff x
    let F := numerator (arithmeticCoefficient data) (succ k) a b x
    let G := smoothedNumerator (atCutoff data) (pairT k x)
    Γ ⊢[PRAAx] le ((k*fact k)*F) ((a*fact X)*G) := by
  intro X F G
  have h : Γ ⊢[PRAAx] le (a*one) (k*b) := le_congr (Common.mul_one_right a).eqSymm (.eqRefl _) hCut
  have step := smoothing_cross_order (arithmeticCoefficient data) (succ k) a b k one x h
  have eq := integer_normalization data k x hK
  have upper := (by ipra_ring : Γ ⊢[PRAAx]
    fact k*(a*numerator (arithmeticCoefficient data) (succ k) k one x) ≐
      a*(fact k*numerator (arithmeticCoefficient data) (succ k) k one x)).eqTrans
    ((congrMul (.eqRefl a) eq).eqTrans (by ipra_ring : Γ ⊢[PRAAx] a*(fact X*G) ≐ (a*fact X)*G))
  exact le_congr (by ipra_ring) upper (mul_le_mul_left (fact k) step)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderRationalCutoffCeiling
