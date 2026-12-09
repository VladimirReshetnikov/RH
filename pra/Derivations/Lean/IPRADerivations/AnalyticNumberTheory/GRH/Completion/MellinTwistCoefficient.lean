import IPRADerivations.AnalyticNumberTheory.GRH.Completion.MellinBridgeClassSum
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderTwistValidity

/-!
# The twisted Mellin coefficient and the residue body

A source of the prime Mellin quadrature with twist `d` and modulus `q` carries at the integer `m`
the coefficient `primeRow s m x = twistedResidue d q m · logWeight l m`
(`PrimeRemainderMellinPrimeWeight.normalized_prime_at_euler_clock`), where

  `twistedResidue d q m = [m ≡ 1 (q)]·(1 − (m|d))`

is the window's density factor (`(m|d)` the quadratic character, `0` on multiples of `d`).

* `twisted_prime_row`: `(count q + 1)·primeRow s m x = logWeight l m · residueValue q d m`, with
  `residueValue q d m = (count q + 1)·twistedResidue d q m` (a natural number embedded as a
  Gaussian rational). No condition on `d` is used; for `d = 0` this is
  `MellinBridgeCoefficient.scaled_prime_row`.
* `residueBody`: the class-sum body `i ↦ w(i+1)·residueValue q d (i+1)` at the packed parameters
  `PrimeRemainderDirectTwistedFubini.parameters q d c x` (the same packing as the signed character
  body `weightedBody` of the twisted Fubini identity); `residue_at` reads it back.
* `residue_value_bound`: `|residueValue q d m| ≤ 2·(count q + 1)`.

Not proved here: nothing about characters; the comparison of `residueValue` with the paired
character columns is `PrimeRemainderDirectTwistedColumn.signed_column_comparison`, used in
`MellinTwistColumns`.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.MellinTwistCoefficient

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalMetric (bounded)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianReciprocalHorner (qmul_associative)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianCoefficientNameBounds (bounded_radius_mono_one)
open GeneratedExponentTables (count subst_count)
open NonprincipalExponentCoefficient (subst_naturalPoint)
open PrimeRemainderHarmonicBound (SmoothingData twistedResidue twisted_residue_le_two)
open PrimeRemainderMellinPrimeRows (primeRow)
open PrimeRemainderMellinPrimeWeight (normalized_prime_at_euler_clock)
open PrimeRemainderDirectTwistedFubini (parameters)
open RetainedEulerWeightedProduct (logWeight)
open SignedGammaWindowSelection.Grid (scalarAt)
open StandardGaussianFiniteFolds (naturalPoint)

variable {n : ℕ} {Γ : List (Fm PTm n)}

ipra_subst twistedResidue [subst_eqb,subst_inst2,subst_ap2,PTm.subst_mul,PTm.subst_monus,PTm.subst_add,
  PTm.subst_succ,PTm.subst_zero]

/-- `(count q + 1)·[m ≡ 1 (q)]·(1 − (m|d))`, as a Gaussian rational. -/
def residueValue (q d m : PTm n) : PTm n := naturalPoint (succ (count q)*twistedResidue d q m)

ipra_subst residueValue [subst_naturalPoint,subst_count,subst_twistedResidue,PTm.subst_mul,PTm.subst_succ]

private theorem standard_congr {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] naturalPoint a ≐ naturalPoint b := by
  ipra_congr (naturalPoint (var 0) : PTm 1) with [h] using [subst_naturalPoint]

private theorem residue_read (s : SmoothingData) (q d m x : PTm n)
    (twist : Γ ⊢[PRAAx] scalarAt s.twist x ≐ d) (modulus : Γ ⊢[PRAAx] scalarAt s.modulus x ≐ q) :
    Γ ⊢[PRAAx] twistedResidue (scalarAt s.twist x) (scalarAt s.modulus x) m ≐ twistedResidue d q m := by
  ipra_congr (twistedResidue (var 0) (var 1) (var 2) : PTm 3) with [twist,modulus,.eqRefl m]
    using [subst_twistedResidue]

/-- **Twisted coefficient identity.** For a source with twist `d` and modulus `q`, the Mellin
prime coefficient times `count q + 1` is `logWeight l m · residueValue q d m`. -/
theorem twisted_prime_row (s : SmoothingData) (q d l m x : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hX : Γ ⊢[PRAAx] le m (scalarAt s.cutoff x))
    (twist : Γ ⊢[PRAAx] scalarAt s.twist x ≐ d) (modulus : Γ ⊢[PRAAx] scalarAt s.modulus x ≐ q)
    (mesh : Γ ⊢[PRAAx] scalarAt s.mesh x ≐ GammaEulerConstantName.mesh l)
    (hL : Γ ⊢[PRAAx] le (GammaEulerConstantName.mesh l*m) (scalarAt s.horizon x)) :
    Γ ⊢[PRAAx] qmul (naturalPoint (succ (count q))) (primeRow s m x) ≐
      qmul (logWeight l m) (residueValue q d m) := by
  let C := succ (count q)
  let R := twistedResidue (scalarAt s.twist x) (scalarAt s.modulus x) m
  let W := logWeight l m
  have row := normalized_prime_at_euler_clock s l m x hm hX mesh hL
  have scaled : Γ ⊢[PRAAx] qmul (naturalPoint C) (GaussianRationalNaturalScale.naturalPoint R) ≐
      residueValue q d m :=
    (qmul_congr (MellinBridgeCoefficient.standard_natural C) (.eqRefl _)).eqTrans
      ((GaussianRationalNaturalScale.natural_point_mul C R).eqTrans
        ((MellinBridgeCoefficient.standard_natural (C*R)).eqSymm.eqTrans
          (standard_congr (congrMul (.eqRefl C) (residue_read s q d m x twist modulus)))))
  exact (qmul_congr (.eqRefl _) row).eqTrans
    ((qmul_associative _ _ _).eqSymm.eqTrans ((qmul_congr scaled (.eqRefl W)).eqTrans (qmul_commutative _ _)))

/-- `|residueValue q d m| ≤ 2·(count q + 1)`. -/
theorem residue_value_bound (q d m : PTm n) :
    Γ ⊢[PRAAx] bounded (residueValue q d m) (succ (count q)*two) one :=
  bounded_radius_mono_one (mul_le_mul_left _ (twisted_residue_le_two d q m))
    (CharacterPiRadius.natural_point_bounded _)

/-! ### The residue body -/

/-- The class-sum body `w(i+1)·residueValue q d (i+1)` at `parameters q d c x`. -/
def residueBody (w : PTm 2) : PTm 2 :=
  let z := var 1
  let u := fstT z
  let v := sndT z
  qmul (inst2 w (var 0) (sndT v)) (residueValue (fstT u) (sndT u) (succ (var 0)))

theorem residue_at (w : PTm 2) (q d c x i : PTm n) :
    Γ ⊢[PRAAx] inst2 (residueBody w) i (parameters q d c x) ≐
      qmul (inst2 w i x) (residueValue q d (succ i)) := by
  let z := parameters q d c x
  have l : Γ ⊢[PRAAx] fstT z ≐ pairT q d := fst_pair _ _
  have r : Γ ⊢[PRAAx] sndT z ≐ pairT c x := snd_pair _ _
  have read : Γ ⊢[PRAAx] residueValue (fstT (fstT z)) (sndT (fstT z)) (succ i) ≐ residueValue q d (succ i) := by
    ipra_congr (residueValue (var 0) (var 1) (var 2) : PTm 3)
      with [(congrFst l).eqTrans (fst_pair _ _),(congrSnd l).eqTrans (snd_pair _ _),.eqRefl _]
      using [subst_residueValue]
  have e : Syn.subst ![i,z] (Syn.subst ![var 0,sndT (sndT (var 1))] w) = inst2 w i (sndT (sndT z)) := by
    simp only [inst2,Syn.subst_subst]
    congr 1
    funext j
    fin_cases j <;> simp
  change Γ ⊢[PRAAx] Syn.subst ![i,z] (residueBody w) ≐ _
  simp only [residueBody,inst2,subst_qmul,subst_residueValue,subst_fstT,subst_sndT,
    PTm.subst_succ,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,e]
  exact qmul_congr (congrInst2 w (.eqRefl i) ((congrSnd r).eqTrans (snd_pair c x))) read

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.MellinTwistCoefficient
