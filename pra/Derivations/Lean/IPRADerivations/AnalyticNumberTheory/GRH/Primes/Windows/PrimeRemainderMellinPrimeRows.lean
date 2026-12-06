import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderDyadicCutoffBound
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderMellinHinge
import IPRADerivations.Analysis.Euler.Integration.Incomplete.IntegerValues.GaussianEulerIncompleteFactorialDenominator
import IPRADerivations.Core.BinderTactics

/-! Read the original natural prime numerator as a fixed-width
Gaussian sum of the exact clipped Mellin hinges. -/

set_option autoImplicit false
set_option maxHeartbeats 950000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderMellinPrimeRows

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open GaussianDominantPairAlgebra (radiusPoint radiusNumerator radius_congr radius_multiply radius_represents subst_radiusPoint)
open GaussianEulerIncompleteFactorialDenominator (radius_add_same radius_rescale)
open GaussianRationalHorner (qmul qzero canonical_unique ofGaussian_canonical zero_represents positive_product)
open GaussianRationalFiniteSum (sum subst_sum)
open GaussianRationalSyntheticDivision (qzero_canonical qadd_congr)
open PrimeRemainderHarmonicBound (SmoothingData)
open PrimeRemainderGeometricHinge (arithmeticCoefficient)
open PrimeRemainderRationalCutoffMonotonicity (body body_at parameters numerator)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem zero_radius (D : PTm n) (hd : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] radiusPoint zero D ≐ qzero :=
  canonical_unique _ _ (radiusNumerator zero) D (ofGaussian_canonical _ _ hd)
    qzero_canonical hd (radius_represents zero D hd) (zero_represents D)

def normalizedBody (f : PTm 2) : PTm 2 :=
  radiusPoint (inst2 f (var 0) (fstT (var 1))) (sndT (var 1))

theorem normalized_body_at (f : PTm 2) (x D i : PTm n) : Γ ⊢[PRAAx]
    inst2 (normalizedBody f) i (pairT x D) ≐ radiusPoint (inst2 f i x) D := by
  have goal : inst2 (normalizedBody f) i (pairT x D) =
      radiusPoint (inst2 f i (fstT (pairT x D))) (sndT (pairT x D)) := by
    change Syn.subst ![i,pairT x D] (normalizedBody f) = _
    simp only [normalizedBody,subst_radiusPoint,subst_inst2,subst_fstT,subst_sndT,
      Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  rw [goal]
  exact radius_congr (congrInst2 f (.eqRefl _) (fst_pair x D)) (snd_pair x D)

/-- A literal natural sum at a fixed positive denominator is the
Gaussian sum of its radius points at that denominator. -/
theorem normalize_natural_sum (f : PTm 2) (N x D : PTm n) (hd : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] sum (normalizedBody f) N (pairT x D) ≐ radiusPoint (ap2 (sumF f) N x) D := by
  let P : Fm PTm (n+1) := sum (normalizedBody f) (var 0) (pairT (Syn.shift x) (Syn.shift D)) ≐
    radiusPoint (ap2 (sumF f) (var 0) (Syn.shift x)) (Syn.shift D)
  ipra_qfind_at N with P [P,subst_sum,subst_radiusPoint]
  · exact (GaussianRationalFiniteSum.sum_zero _ _).eqTrans
      ((radius_congr (LeanProofs.IPRA.sum_zero f x) (.eqRefl D)).eqTrans (zero_radius D hd)).eqSymm
  · let i : PTm (n+1) := var 0
    let X := Syn.shift x
    let E := Syn.shift D
    let Δ := P :: Γ.map Fm.shift
    have den : Δ ⊢[PRAAx] le one E := (Order.shift_one_le hd).wk
    have prev : Δ ⊢[PRAAx] sum (normalizedBody f) i (pairT X E) ≐ radiusPoint (ap2 (sumF f) i X) E := Prf.hyp0
    exact (GaussianRationalFiniteSum.sum_succ (normalizedBody f) i (pairT X E)).eqTrans
      ((qadd_congr prev (normalized_body_at f X E i)).eqTrans
        ((radius_add_same _ _ _ den).eqTrans (radius_congr (LeanProofs.IPRA.sum_succ f i X).eqSymm (.eqRefl _))))

/-- Pad the original natural prefix to one common cutoff. All newly
included indices have exactly zero hinge. -/
theorem pad_numerator (f : PTm 2) (k X a b x : PTm n)
    (hK : Γ ⊢[PRAAx] le k X) (ha : Γ ⊢[PRAAx] le a (b*k)) :
    Γ ⊢[PRAAx] numerator f (succ X) a b x ≐ numerator f (succ k) a b x := by
  apply sum_cut_at (body f) (le_congr (by ipra_ring) (by ipra_ring) (add_le_add_right one hK))
  refine .allI ?_
  let i : PTm (n+1) := var 0
  let K := Syn.shift k
  let A := Syn.shift a
  let B := Syn.shift b
  let y := Syn.shift x
  let j := succ K+i
  let Δ := Γ.map Fm.shift
  have shiftA : Δ ⊢[PRAAx] le A (B*K) := by
    simpa only [Δ,A,B,K,Fm.shift,Syn.shift,subst_le,PTm.subst_mul] using ha.shift
  have cut : Δ ⊢[PRAAx] le A (B*j) := le_trans shiftA (mul_le_mul_left B (le_trans (le_succ_self K) (le_add_right _ _)))
  have eq := (body_at (Γ := Δ) f j one A B y).eqTrans
    ((congrMul (.eqRefl _) (mul_eq_zero_of_right cut)).eqTrans (mul_zero one))
  simpa only [A,B,K,y,j,i,Syn.shift,PrimeRemainderRationalCutoffMonotonicity.subst_parameters,PTm.subst_succ,PTm.subst_zero,one] using eq

def sourceMass (s : SmoothingData) (x : PTm n) : PTm n :=
  fact (scalarAt s.cutoff x)*fact (scalarAt s.horizon x)

def primeRow (s : SmoothingData) (i x : PTm n) : PTm n :=
  radiusPoint (i*inst2 (arithmeticCoefficient s) i x) (sourceMass s x)

def panelMass (s : SmoothingData) (a b x : PTm n) : PTm n := sourceMass s x*a*b

def normalizedPrefix (s : SmoothingData) (a b k x : PTm n) : PTm n :=
  radiusPoint (numerator (arithmeticCoefficient s) (succ k) a b x) (panelMass s a b x)

theorem source_mass_positive (s : SmoothingData) (x : PTm n) : Γ ⊢[PRAAx] le one (sourceMass s x) :=
  positive_product _ _ (GammaEulerMesh.factorial_positive _) (GammaEulerMesh.factorial_positive _)

/-- The fixed-width row fold of the cleared prime numerator uses the
same clipped weights as the dyadic remainder and its actual ceiling. -/
theorem original_prime_prefix (s : SmoothingData) (a b x : PTm n)
    (ha : Γ ⊢[PRAAx] le one a) (hb : Γ ⊢[PRAAx] le one b)
    (cover : Γ ⊢[PRAAx] le (PrimeRemainderDyadicCutoffBound.rightCutoff a b) (scalarAt s.cutoff x)) :
    Γ ⊢[PRAAx] sum (normalizedBody (body (arithmeticCoefficient s))) (succ (scalarAt s.cutoff x))
      (pairT (parameters one a b x) (panelMass s a b x)) ≐
      normalizedPrefix s a b (PrimeRemainderDyadicCutoffBound.rightCutoff a b) x :=
  (normalize_natural_sum _ _ _ _ (positive_product _ _ (positive_product _ _ (source_mass_positive s x) ha) hb)).eqTrans
    (radius_congr (pad_numerator _ _ _ _ _ _ cover
      (le_congr (.eqRefl _) (mul_comm _ _) (PrimeRemainderDyadicCutoffBound.right_cutoff_bounds a b hb).andE₂.andE₁)) (.eqRefl _))

/-- For a live positive integer index, the normalized original
coefficient times the cleared Mellin hinge is exactly its radius row. -/
theorem split_prime_row (s : SmoothingData) (a b i x : PTm n)
    (ha : Γ ⊢[PRAAx] le one a) (hb : Γ ⊢[PRAAx] le one b) (hi : Γ ⊢[PRAAx] le one i) :
    Γ ⊢[PRAAx] inst2 (normalizedBody (body (arithmeticCoefficient s))) i
        (pairT (parameters one a b x) (panelMass s a b x)) ≐
      qmul (primeRow s i x) (radiusPoint (monus a (b*i)) (a*i*b)) := by
  let F := sourceMass s x
  let c := inst2 (arithmeticCoefficient s) i x
  let H := monus a (b*i)
  let f := body (arithmeticCoefficient s)
  have hf := source_mass_positive (Γ := Γ) s x
  have hD := positive_product _ _ (positive_product _ _ hf ha) hb
  have w : Γ ⊢[PRAAx] inst2 f i (parameters one a b x) ≐ c*H :=
    (body_at _ _ _ _ _ _).eqTrans (one_mul _)
  have product := radius_multiply (i*c) F H (a*i*b) hf
    (positive_product _ _ (positive_product _ _ ha hi) hb)
  have cancel := (radius_congr (Γ := Γ) (show _ ⊢[PRAAx] i*c*H ≐ (c*H)*i by ipra_ring)
    (show _ ⊢[PRAAx] F*(a*i*b) ≐ (F*a*b)*i by ipra_ring)).eqTrans (radius_rescale _ _ i hD hi)
  exact ((normalized_body_at f (parameters one a b x) (panelMass s a b x) i).eqTrans
    (radius_congr w (.eqRefl _))).eqTrans (product.eqTrans cancel).eqSymm

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderMellinPrimeRows
