import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderGeometricHinge

/-! Bound the sum of the original arithmetic multipliers in the geometric
prime transform on their common reciprocal and logarithm denominator. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.GeometricPrimeCoefficientMass

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.HarmonicChebyshev (wt)
open LeanProofs.IPRA.AnalyticNumberTheory.WeightedMangoldt (Lam)
open LeanProofs.IPRA.AnalyticNumberTheory.HarmonicLambda (AB Sw AB_at)
open SignedGammaWindowSelection.Grid (scalarAt)
open PrimeRemainderHarmonicBound
  (SmoothingData logNum twistedResidue twisted_residue_le_two harmonic_mangoldt_le)
open PrimeRemainderGeometricHinge (arithmeticCoefficient)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem coefficient_at (data : SmoothingData) (i x : PTm n) :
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
    one two zero x z z (succ N) (.allI (.impI (by
      let t := Syn.shift x
      let i : PTm (n+1) := var 0
      let Δ := lt i (Syn.shift (succ N)) :: Γ.map Fm.shift
      let a := scalarAt data.cutoff t
      let y := pairT (scalarAt data.mesh t) (fact (scalarAt data.horizon t))
      let r := twistedResidue (scalarAt data.twist t) (scalarAt data.modulus t) i
      let L := Lam wt i y
      let q := quo (fact a) i
      have shifted : Syn.shift z = pairT a y := by
        simp only [z,a,y,t,N,M,F,Syn.shift,scalarAt,subst_pairT,subst_ap2,Syn.subst_subst,PTm.subst_zero]
      rw [shifted,coefficient_at,show Syn.shift (one : PTm n) = one by simp [Syn.shift],
        show Syn.shift (two : PTm n) = two by simp [Syn.shift],
        show Syn.shift (zero : PTm n) = zero by simp [Syn.shift]]
      change Δ ⊢[PRAAx] le (one*(r*L*q)) (two*inst2 (AB wt) i (pairT a y)+zero*inst2 (AB wt) i (pairT a y))
      have point : Δ ⊢[PRAAx] le (r*(L*q)) (two*(L*q)) :=
        mul_le_mul_right (L*q) (twisted_residue_le_two _ _ _)
      have read : Δ ⊢[PRAAx] inst2 (AB wt) i (pairT a y) ≐ L*q := AB_at wt i a y
      exact le_congr (by ipra_ring) ((congrMul (.eqRefl _) read.eqSymm).eqTrans (by ipra_ring)) point)))
  have mid : Γ ⊢[PRAAx] le (ap2 (sumF (arithmeticCoefficient data)) (succ N) x)
      (two*Sw wt N (pairT M F)) := le_congr (one_mul _) (by ipra_ring) summed
  exact le_trans mid (le_congr (.eqRefl _) (by ipra_ring)
    (mul_le_mul_left two (harmonic_mangoldt_le N M (scalarAt data.horizon x) hN hM hL hCheb)))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.GeometricPrimeCoefficientMass
