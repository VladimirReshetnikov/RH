import IPRADerivations.Core.BinderTactics
import IPRADerivations.Analysis.Integration.Moments.Even.GaussianFourierFrequencyRecurrence
import IPRADerivations.Analysis.Integration.Moments.Even.GaussianFourierGaussianRecurrence
import IPRADerivations.Analysis.Inequalities.Contraction.GaussianRationalApproximateRecurrence

/-! Compare the literal Fourier mass and the named Gaussian along one
finite frequency mesh. The same spatial quadrature, observation clock,
and normalization are used at every frequency. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianFourierFrequencyMesh

open_ipra
open GaussianFourierFrequencyRecurrence (mass)
open GaussianFourierGaussianRecurrence (gaussian gaussian_zero multiplier subst_gaussian subst_multiplier)
open GaussianFourierGridTelescope (subst_gridData)
open GaussianFourierMomentGrid (zeroMoment)
open GaussianRationalApproximateRecurrence (accumulated_error_at step)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalFiniteSum (subst_sum)
open GaussianRationalHorner (canonical subst_qadd subst_qmul)
open GaussianRationalMetric (bounded distanceBounded subst_bounded subst_distanceBounded)
open GaussianRationalRiemannRefinement (leftSum subst_weight)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem subst_mass {m : ℕ} (σ : Fin n → PTm m) (p R k b a C E N c d : PTm n) :
    Syn.subst σ (mass p R k b a C E N c d) =
      mass (Syn.subst σ p) (Syn.subst σ R) (Syn.subst σ k) (Syn.subst σ b) (Syn.subst σ a)
        (Syn.subst σ C) (Syn.subst σ E) (Syn.subst σ N) (Syn.subst σ c) (Syn.subst σ d) := by
  simp only [mass, zeroMoment, leftSum, subst_qadd, subst_qmul, subst_sum, subst_weight, subst_gridData]

private def massData (p R e b a C E N c d : PTm n) : PTm n := pairVector 9 ![p,R,e,b,a,C,E,N,c,d]
private def gaussianData (p e b c d Z : PTm n) : PTm n := pairVector 5 ![p,e,b,c,d,Z]
private def multiplierData (e b c d : PTm n) : PTm n := pairVector 3 ![e,b,c,d]

ipra_subst massData [pairVector, subst_pairT]
ipra_subst gaussianData [pairVector, subst_pairT]
ipra_subst multiplierData [pairVector, subst_pairT]

private def massRow : PTm 11 := mass (var 1) (var 2) (var 3*var 0) (var 4) (var 5) (var 6) (var 7)
  (var 8) (var 9) (var 10)
private def gaussianRow : PTm 7 := gaussian (var 1) (var 2*var 0) (var 3) (var 4) (var 5) (var 6)
private def multiplierRow : PTm 5 := multiplier (var 1*var 0) (var 1) (var 2) (var 3) (var 4)

private def massBody : PTm 2 := Syn.subst (Matrix.vecCons (var 0) (pairVectorField 9 (var 1))) massRow
private def gaussianBody : PTm 2 := Syn.subst (Matrix.vecCons (var 0) (pairVectorField 5 (var 1))) gaussianRow
private def multiplierBody : PTm 2 := Syn.subst (Matrix.vecCons (var 0) (pairVectorField 3 (var 1))) multiplierRow

private theorem mass_at (i p R e b a C E N c d : PTm n) :
    Γ ⊢[PRAAx] inst2 massBody i (massData p R e b a C E N c d) ≐ mass p R (e*i) b a C E N c d := by
  simpa [inst2, massBody, massData, massRow, subst_mass] using
    subst_pairVector_eq (Γ := Γ) massRow i ![p,R,e,b,a,C,E,N,c,d]

private theorem gaussian_at (i p e b c d Z : PTm n) :
    Γ ⊢[PRAAx] inst2 gaussianBody i (gaussianData p e b c d Z) ≐ gaussian p (e*i) b c d Z := by
  simpa [inst2, gaussianBody, gaussianData, gaussianRow, subst_gaussian] using
    subst_pairVector_eq (Γ := Γ) gaussianRow i ![p,e,b,c,d,Z]

private theorem multiplier_at (i e b c d : PTm n) :
    Γ ⊢[PRAAx] inst2 multiplierBody i (multiplierData e b c d) ≐ multiplier (e*i) e b c d := by
  simpa [inst2, multiplierBody, multiplierData, multiplierRow, subst_multiplier] using
    subst_pairVector_eq (Γ := Γ) multiplierRow i ![e,b,c,d]

/-- The three literal frequency-step estimates on the mesh. The
numerators `U`, `V` and denominator `D` are independent of the row. -/
def meshSteps (F p R e b a C E N c d Z U V D : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift F) ⟶
    let i := var 0
    let sh (t : PTm n) := Syn.shift t
    let w := multiplier (sh e*i) (sh e) (sh b) (sh c) (sh d)
    let f (j : PTm (n+1)) := mass (sh p) (sh R) (sh e*j) (sh b) (sh a) (sh C) (sh E) (sh N) (sh c) (sh d)
    let g (j : PTm (n+1)) := gaussian (sh p) (sh e*j) (sh b) (sh c) (sh d) (sh Z)
    bounded w one one ⋏ (distanceBounded (f (succ i)) (GaussianRationalHorner.qmul w (f i)) (sh U) (sh D) ⋏
      distanceBounded (g (succ i)) (GaussianRationalHorner.qmul w (g i)) (sh V) (sh D)))

ipra_subst meshSteps [Syn.subst_shift, Syn.shift_subst, subst_mass, one, PTm.subst_succ, PTm.subst_zero]

private theorem compiled_steps (F p R e b a C E N c d Z U V D : PTm n)
    (rows : Γ ⊢[PRAAx] meshSteps F p R e b a C E N c d Z U V D) :
    Γ ⊢[PRAAx] step massBody gaussianBody multiplierBody F (massData p R e b a C E N c d)
      (gaussianData p e b c d Z) (multiplierData e b c d) U V D := by
  ipra_enter [hi] using [step, subst_massData, subst_gaussianData, subst_multiplierData]
  let sh (t : PTm n) := Syn.shift t
  let i : PTm (n+1) := var 0
  let Δ := lt i (sh F) :: Γ.map Fm.shift
  have shifted : Δ ⊢[PRAAx] meshSteps (sh F) (sh p) (sh R) (sh e) (sh b) (sh a) (sh C) (sh E)
      (sh N) (sh c) (sh d) (sh Z) (sh U) (sh V) (sh D) := by
    have lifted := rows.shift
    exact (show Γ.map Fm.shift ⊢[PRAAx] meshSteps (sh F) (sh p) (sh R) (sh e) (sh b) (sh a) (sh C) (sh E)
      (sh N) (sh c) (sh d) (sh Z) (sh U) (sh V) (sh D) by
        simpa only [Fm.shift, subst_meshSteps, sh, Syn.shift] using lifted).wk
  have rule : Δ ⊢[PRAAx] lt i (sh F) ⟶
      let w := multiplier (sh e*i) (sh e) (sh b) (sh c) (sh d)
      let f (j : PTm (n+1)) := mass (sh p) (sh R) (sh e*j) (sh b) (sh a) (sh C) (sh E) (sh N) (sh c) (sh d)
      let g (j : PTm (n+1)) := gaussian (sh p) (sh e*j) (sh b) (sh c) (sh d) (sh Z)
      bounded w one one ⋏ (distanceBounded (f (succ i)) (GaussianRationalHorner.qmul w (f i)) (sh U) (sh D) ⋏
        distanceBounded (g (succ i)) (GaussianRationalHorner.qmul w (g i)) (sh V) (sh D)) := by
    simpa only [meshSteps, Fm.subst_imp, Fm.subst_and, subst_mass, subst_gaussian, subst_multiplier,
      subst_qmul, subst_bounded, subst_distanceBounded, subst_lt, PTm.subst_mul, PTm.subst_succ,
      Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift, one, PTm.subst_zero] using shifted.allE i
  have old := rule.impE hi
  have w := multiplier_at (Γ := Δ) i (sh e) (sh b) (sh c) (sh d)
  have f (i : PTm (n+1)) := mass_at (Γ := Δ) i (sh p) (sh R) (sh e) (sh b) (sh a) (sh C) (sh E)
    (sh N) (sh c) (sh d)
  have g (i : PTm (n+1)) := gaussian_at (Γ := Δ) i (sh p) (sh e) (sh b) (sh c) (sh d) (sh Z)
  exact .andI (GaussianRationalReciprocal.bound_congr w.eqSymm (.eqRefl _) (.eqRefl _) old.andE₁)
    (.andI (distance_congr (f (succ i)).eqSymm (GaussianRationalSyntheticDivision.qmul_congr w (f i)).eqSymm
      (.eqRefl _) (.eqRefl _) old.andE₂.andE₁)
      (distance_congr (g (succ i)).eqSymm (GaussianRationalSyntheticDivision.qmul_congr w (g i)).eqSymm
        (.eqRefl _) (.eqRefl _) old.andE₂.andE₂))

/-- Paid local errors on the finite mesh give the original Gaussian
comparison at every retained prefix. -/
theorem finite_fourier_frequency_prefix (F i p R e b a C E N c d Z T U V D : PTm n)
    (hi : Γ ⊢[PRAAx] le i F) (hb : Γ ⊢[PRAAx] le one b) (hc : Γ ⊢[PRAAx] le one c) (hz : Γ ⊢[PRAAx] canonical Z)
    (hD : Γ ⊢[PRAAx] le one D)
    (initial : Γ ⊢[PRAAx] distanceBounded (mass p R zero b a C E N c d) Z T D)
    (rows : Γ ⊢[PRAAx] meshSteps F p R e b a C E N c d Z U V D) :
    Γ ⊢[PRAAx] distanceBounded (mass p R (e*i) b a C E N c d) (gaussian p (e*i) b c d Z) (T+i*(U+V)) D := by
  let x := massData p R e b a C E N c d
  let y := gaussianData p e b c d Z
  let z := multiplierData e b c d
  have f := mass_at (Γ := Γ) zero p R e b a C E N c d
  have g := gaussian_at (Γ := Γ) zero p e b c d Z
  have f0 : Γ ⊢[PRAAx] mass p R (e*zero) b a C E N c d ≐ mass p R zero b a C E N c d := by
    ipra_congr (mass (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) (var 8) (var 9) : PTm 10)
      with [.eqRefl p, .eqRefl R, mul_zero e, .eqRefl b, .eqRefl a, .eqRefl C, .eqRefl E, .eqRefl N,
        .eqRefl c, .eqRefl d] using [subst_mass]
  have g0 : Γ ⊢[PRAAx] gaussian p (e*zero) b c d Z ≐ gaussian p zero b c d Z := by
    ipra_congr (gaussian (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
      with [.eqRefl p, mul_zero e, .eqRefl b, .eqRefl c, .eqRefl d, .eqRefl Z]
  have start : Γ ⊢[PRAAx] distanceBounded (inst2 massBody zero x) (inst2 gaussianBody zero y) T D :=
    distance_congr (f.eqTrans f0).eqSymm ((g.eqTrans g0).eqTrans (gaussian_zero p b c d Z hb hc hz)).eqSymm
      (.eqRefl _) (.eqRefl _) initial
  have near := accumulated_error_at massBody gaussianBody multiplierBody F i x y z T U V D hi hD start
    (compiled_steps F p R e b a C E N c d Z U V D rows)
  exact distance_congr (mass_at i p R e b a C E N c d) (gaussian_at i p e b c d Z) (.eqRefl _) (.eqRefl _) near

theorem finite_fourier_frequency_mesh (F p R e b a C E N c d Z T U V D : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hc : Γ ⊢[PRAAx] le one c) (hz : Γ ⊢[PRAAx] canonical Z)
    (hD : Γ ⊢[PRAAx] le one D)
    (initial : Γ ⊢[PRAAx] distanceBounded (mass p R zero b a C E N c d) Z T D)
    (rows : Γ ⊢[PRAAx] meshSteps F p R e b a C E N c d Z U V D) :
    Γ ⊢[PRAAx] distanceBounded (mass p R (e*F) b a C E N c d) (gaussian p (e*F) b c d Z) (T+F*(U+V)) D :=
  finite_fourier_frequency_prefix F F p R e b a C E N c d Z T U V D (le_refl F) hb hc hz hD initial rows

#print axioms finite_fourier_frequency_mesh

end LeanProofs.IPRA.Analysis.GaussianFourierFrequencyMesh
