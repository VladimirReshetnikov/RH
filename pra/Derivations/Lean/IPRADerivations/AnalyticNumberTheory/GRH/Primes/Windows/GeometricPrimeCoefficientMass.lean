import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderGeometricHinge
import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Core.OrderTactics

/-! Bound the sum of the original arithmetic multipliers in the geometric
prime transform on their common reciprocal and logarithm denominator. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.GeometricPrimeCoefficientMass

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.HarmonicChebyshev (wt)
open LeanProofs.IPRA.AnalyticNumberTheory.WeightedMangoldt (Lam)
open LeanProofs.IPRA.AnalyticNumberTheory.HarmonicLambda (AB AB_at lam_d0)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (dvd_fact)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open PrimeRemainderHarmonicBound
  (SmoothingData logNum twistedResidue twisted_residue_le_two harmonic_mangoldt_le)
open PrimeRemainderGeometricHinge (arithmeticCoefficient)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Read the original integer coefficient on its actual factorial. -/
theorem coefficient_at (data : SmoothingData) (i x : PTm n) :
    inst2 (arithmeticCoefficient data) i x =
      twistedResidue (scalarAt data.twist x) (scalarAt data.modulus x) i*
        Lam wt i (pairT (scalarAt data.mesh x) (fact (scalarAt data.horizon x)))*
        quo (fact (scalarAt data.cutoff x)) i := by
  change Syn.subst ![i,x] (arithmeticCoefficient data) = _
  simp only [arithmeticCoefficient,twistedResidue,subst_inst2,scalarAt,
    PTm.subst_mul,PTm.subst_monus,PTm.subst_add,subst_ap2,subst_eqb,subst_pairT,
    Syn.subst_var,Syn.subst_subst,PTm.subst_succ,PTm.subst_zero,
    Matrix.cons_val_zero,Matrix.cons_val_one]

/-- After dividing by the common factorial denominators, the original
nonnegative arithmetic multipliers weigh at most twice the harmonic
logarithm of the cutoff plus eight. -/
theorem coefficient_mass_bound (data : SmoothingData) (x : PTm n)
    (hN : Γ ⊢[PRAAx] le one (scalarAt data.cutoff x))
    (hM : Γ ⊢[PRAAx] le one (scalarAt data.mesh x))
    (hL : Γ ⊢[PRAAx] le (scalarAt data.mesh x*scalarAt data.cutoff x) (scalarAt data.horizon x))
    (hCheb : Γ ⊢[PRAAx] le (scalarAt data.mesh x*pw two (two*(two*scalarAt data.cutoff x)))
      (scalarAt data.horizon x)) :
    let N := scalarAt data.cutoff x
    let M := scalarAt data.mesh x
    let F := fact (scalarAt data.horizon x)
    Γ ⊢[PRAAx] le (ap2 (sumF (arithmeticCoefficient data)) (succ N) x)
      (two*fact N*(logNum M F N+num 4*F)) := by
  intro N M F
  let z := pairT N (pairT M F)
  have summed := sum_scaled_le_weighted_pair (Γ := Γ) (arithmeticCoefficient data) (AB wt) (AB wt)
    one two zero x z z (succ N) (by
      ipra_enter [hi] using
        [z, N, M, F, subst_pairT, subst_scalarAt, fact, subst_ap2, PTm.subst_succ, PTm.subst_zero]
      let t := Syn.shift x
      let a := scalarAt data.cutoff t
      let y := pairT (scalarAt data.mesh t) (fact (scalarAt data.horizon t))
      let L := Lam wt (var 0) y
      let q := quo (fact a) (var 0)
      let Δ := lt (var 0) (succ a) :: Γ.map Fm.shift
      rw [coefficient_at]
      change Δ ⊢[PRAAx] le (one*(twistedResidue (scalarAt data.twist t) (scalarAt data.modulus t) (var 0)*L*q))
        (two*inst2 (AB wt) (var 0) (pairT a y)+zero*inst2 (AB wt) (var 0) (pairT a y))
      have read : Δ ⊢[PRAAx] inst2 (AB wt) (var 0) (pairT a y) ≐ L*q := AB_at wt (var 0) a y
      exact le_congr (by ipra_ring) ((congrMul (.eqRefl _) read.eqSymm).eqTrans (by ipra_ring))
        (mul_le_mul_right (L*q) (twisted_residue_le_two _ _ _)))
  ipra_le! with [summed, harmonic_mangoldt_le N M (scalarAt data.horizon x) hN hM hL hCheb]

/-- A positive index in the factorial range divides exactly. -/
theorem quotient_from_factorial (j K : PTm n)
    (hj : Γ ⊢[PRAAx] j ≐ succ (pred j)) (hk : Γ ⊢[PRAAx] le j K) :
    Γ ⊢[PRAAx] fact K ≐ j*quo (fact K) j := by
  have d := dvd_congr_left hj.eqSymm (dvd_fact (le_congr hj (.eqRefl _) hk))
  exact (div_mod_at (x := fact K) hj).andE₁.eqTrans
    ((congrAdd (.eqRefl _) d).eqTrans (add_zero _))

private theorem prefix_coefficient_at (d q i M F Z X : PTm n)
    (hi : Γ ⊢[PRAAx] le i Z) (hZX : Γ ⊢[PRAAx] le Z X) :
    let L := Lam wt i (pairT M F)
    let r := twistedResidue d q i
    Γ ⊢[PRAAx] le (fact Z*(r*L*quo (fact X) i)) ((two*fact X)*(L*quo (fact Z) i)) := by
  intro L r
  ipra_rcases zero_or_succ i as h0 | hj with [hi, hZX]
  · have zeroL := lam_d0 (w := wt) (y := pairT M F) h0
    ipra_le! with [zeroL]
  · have common : _ ⊢[PRAAx] fact Z*quo (fact X) i ≐ fact X*quo (fact Z) i :=
      (congrMul (quotient_from_factorial i Z hj hi) (.eqRefl _)).eqTrans
        ((by ipra_ring : _ ⊢[PRAAx] (i*quo (fact Z) i)*quo (fact X) i ≐
          (i*quo (fact X) i)*quo (fact Z) i).eqTrans
          (congrMul (quotient_from_factorial i X hj (le_trans hi hZX)).eqSymm (.eqRefl _)))
    ipra_le! with [common, twisted_residue_le_two d q i, zero_le (L*(fact Z*quo (fact X) i))]

/-- The original arithmetic coefficients retain their full cutoff
factorial, while their partial sum is paid by the harmonic bound
at the shorter positive cutoff. -/
theorem coefficient_prefix_mass_bound (data : SmoothingData) (x Z : PTm n)
    (hZ : Γ ⊢[PRAAx] le one Z)
    (hZX : Γ ⊢[PRAAx] le Z (scalarAt data.cutoff x))
    (hM : Γ ⊢[PRAAx] le one (scalarAt data.mesh x))
    (hL : Γ ⊢[PRAAx] le (scalarAt data.mesh x*Z) (scalarAt data.horizon x))
    (hCheb : Γ ⊢[PRAAx] le (scalarAt data.mesh x*pw two (two*(two*Z))) (scalarAt data.horizon x)) :
    let X := scalarAt data.cutoff x
    let M := scalarAt data.mesh x
    let F := fact (scalarAt data.horizon x)
    Γ ⊢[PRAAx] le (ap2 (sumF (arithmeticCoefficient data)) (succ Z) x)
      (two*fact X*(logNum M F Z+num 4*F)) := by
  intro X M F
  let y := pairT Z (pairT M F)
  let K := succ Z
  let f := arithmeticCoefficient data
  have pointwise : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift K) ⟶
      le (Syn.shift (fact Z)*inst2 f (var 0) (Syn.shift x))
        (Syn.shift (two*fact X)*inst2 (AB wt) (var 0) (Syn.shift y)+
          Syn.shift zero*inst2 (AB wt) (var 0) (Syn.shift y))) := by
    ipra_enter [hi] with [hZX] using
      [K, X, M, F, y, f, subst_scalarAt, fact, subst_pairT, PTm.subst_succ, PTm.subst_zero]
    let i : PTm (n+1) := var 0
    let t := Syn.shift x
    let z := Syn.shift Z
    let d := scalarAt data.twist t
    let q := scalarAt data.modulus t
    let m := scalarAt data.mesh t
    let D := fact (scalarAt data.horizon t)
    let Δ := lt i (succ z) :: Γ.map Fm.shift
    rw [coefficient_at]
    change Δ ⊢[PRAAx] le
      (fact z*(twistedResidue d q i*Lam wt i (pairT m D)*quo (fact (scalarAt data.cutoff t)) i))
      ((two*fact (scalarAt data.cutoff t))*inst2 (AB wt) i (pairT z (pairT m D))+
        zero*inst2 (AB wt) i (pairT z (pairT m D)))
    have read := AB_at (Γ := Δ) wt i z (pairT m D)
    exact le_congr (.eqRefl _) ((congrMul (.eqRefl _) read.eqSymm).eqTrans (by ipra_ring))
      (prefix_coefficient_at d q i m D z (scalarAt data.cutoff t) (Common.le_of_lt_succ hi) hZX)
  have compared := sum_scaled_le_weighted_pair f (AB wt) (AB wt) (fact Z) (two*fact X) zero x y y K pointwise
  have cap : Γ ⊢[PRAAx] le (fact Z*ap2 (sumF f) K x) (fact Z*(two*fact X*(logNum M F Z+num 4*F))) := by
    ipra_le! with [compared, harmonic_mangoldt_le Z M (scalarAt data.horizon x) hZ hM hL hCheb,
      zero_le (fact X), zero_le (fact Z)]
  exact Common.mul_cancel_le (Order.zero_lt_of_eq_succ (Primes.fact_pos Z)) cap

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.GeometricPrimeCoefficientMass
