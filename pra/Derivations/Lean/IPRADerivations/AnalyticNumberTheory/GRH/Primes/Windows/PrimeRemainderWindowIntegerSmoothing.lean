import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderWindowPointwiseGrowth
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderWindowFloorLog

/-! Reuse the ordinary smoothed prime program at the integer floor
of a selected original geometric cutoff. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderWindowIntegerSmoothing

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.HarmonicChebyshev (wt)
open LeanProofs.IPRA.AnalyticNumberTheory.HarmonicLambda (lam_d0)
open LeanProofs.IPRA.AnalyticNumberTheory.WeightedMangoldt (Lam)
open CenteredGeometricPrimeMass (largePower prime_body_prefix_sum)
open CenteredGeometricPrimeMoment (Data common hData)
open GeometricPrimeCoefficientMass (coefficient_at coefficient_prefix_mass_bound quotient_from_factorial)
open PrimeRemainderGeometricHinge (arithmeticCoefficient hingeMatrix lastCutoff)
open PrimeRemainderHarmonicBound (SmoothingData logNum smoothedBody smoothedNumerator smoothed_body_formula twistedResidue)
open PrimeRemainderRationalHinge (originalHinge)
open PrimeRemainderWindowPointwiseGrowth (original_hinge_cell_readback original_hinge_zero_suffix)
open PrimeRemainderWindowRowCutoff (cutoff_kernel_floor large rowCutoff row_cutoff_bounds small)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Keep the original arithmetic fields, with the integer cutoff
now read from the first coordinate of the packed input. -/
def atCutoff (data : SmoothingData) : SmoothingData :=
  { twist := scalarAt data.twist (sndT (var 0))
    modulus := scalarAt data.modulus (sndT (var 0))
    cutoff := fstT (var 0)
    mesh := scalarAt data.mesh (sndT (var 0))
    horizon := scalarAt data.horizon (sndT (var 0)) }

private theorem subst_scalarAt {m : ℕ} (σ : Fin n → PTm m) (f : PTm 1) (x : PTm n) :
    Syn.subst σ (scalarAt f x) = scalarAt f (Syn.subst σ x) := by
  simp only [scalarAt, Syn.subst_subst]

/-- The other fields of the ordinary prime program keep the original input. -/
theorem at_cutoff_field (f : PTm 1) (k x : PTm n) :
    Γ ⊢[PRAAx] scalarAt (scalarAt f (sndT (var 0))) (pairT k x) ≐ scalarAt f x := by
  have read : scalarAt (scalarAt f (sndT (var 0))) (pairT k x) = scalarAt f (sndT (pairT k x)) := by
    simp only [scalarAt, Syn.subst_subst, subst_sndT, Syn.subst_var]
  rw [read]
  exact Prf.eqCongr f (fun _ => snd_pair k x)

theorem at_cutoff_value (data : SmoothingData) (k x : PTm n) :
    Γ ⊢[PRAAx] scalarAt (atCutoff data).cutoff (pairT k x) ≐ k := by
  simpa only [atCutoff, scalarAt, subst_fstT, Syn.subst_var] using (fst_pair (Γ := Γ) k x)

/-- The ordinary finite integer smoothing on the same original
harmonic factorial and progression/twist coefficients. -/
def integerSmoothed (data : Data) (i x : PTm n) : PTm n :=
  smoothedNumerator (atCutoff data.arithmetic) (pairT (rowCutoff data.grid i x) x)

private theorem smoothed_body_at_cutoff (data : SmoothingData) (k j x : PTm n) :
    let F := fact (scalarAt data.horizon x)
    Γ ⊢[PRAAx] inst2 (smoothedBody (atCutoff data)) j (pairT k x) ≐
      twistedResidue (scalarAt data.twist x) (scalarAt data.modulus x) j*
        Lam wt j (pairT (scalarAt data.mesh x) F)*monus (k*quo (fact k) j) (fact k) := by
  intro F
  rw [smoothed_body_formula]
  let y := pairT k x
  let d := scalarAt (atCutoff data).twist y
  let q := scalarAt (atCutoff data).modulus y
  let m := scalarAt (atCutoff data).mesh y
  let t := fact (scalarAt (atCutoff data).horizon y)
  let N := scalarAt (atCutoff data).cutoff y
  have dk : Γ ⊢[PRAAx] d ≐ scalarAt data.twist x := at_cutoff_field data.twist k x
  have qk : Γ ⊢[PRAAx] q ≐ scalarAt data.modulus x := at_cutoff_field data.modulus k x
  have mk : Γ ⊢[PRAAx] m ≐ scalarAt data.mesh x := at_cutoff_field data.mesh k x
  have tk : Γ ⊢[PRAAx] t ≐ F := congrAp2 factF (at_cutoff_field data.horizon k x) (.eqRefl zero)
  have nk : Γ ⊢[PRAAx] N ≐ k := at_cutoff_value data k x
  have residue : Γ ⊢[PRAAx] twistedResidue d q j ≐
      twistedResidue (scalarAt data.twist x) (scalarAt data.modulus x) j := by
    ipra_congr (twistedResidue (var 0) (var 1) (var 2) : PTm 3) with [dk,qk,.eqRefl j]
      using [twistedResidue, subst_eqb, subst_inst2, subst_ap2, PTm.subst_add, PTm.subst_monus,
        PTm.subst_succ, PTm.subst_zero]
  have coeff : Γ ⊢[PRAAx] Lam wt j (pairT m t) ≐ Lam wt j (pairT (scalarAt data.mesh x) F) :=
    congrAp2 (sumF _) (.eqRefl (succ j)) (congrPairT (.eqRefl j) (congrPairT mk tk))
  have fac := congrAp2 factF nk (.eqRefl zero)
  exact congrMul (congrMul residue coeff) (congrMonus (congrMul nk (congrAp2 quoF fac (.eqRefl j))) fac)

private theorem normalizations_at_index (d q M F X Z j : PTm n)
    (hj : Γ ⊢[PRAAx] le j Z) (hnX : Γ ⊢[PRAAx] le Z X) :
    let w := twistedResidue d q j*Lam wt j (pairT M F)
    let c := w*quo (fact X) j
    let s := w*monus (Z*quo (fact Z) j) (fact Z)
    Γ ⊢[PRAAx] fact Z*(c*monus Z j) ≐ fact X*s := by
  intro w c s
  refine .orE (zero_or_succ j) ?_ ?_
  · let Δ := (j ≐ zero) :: Γ
    have lam : Δ ⊢[PRAAx] Lam wt j (pairT M F) ≐ zero := lam_d0 wt Prf.hyp0
    have gone : Δ ⊢[PRAAx] w ≐ zero :=
      (congrMul (.eqRefl _) lam).eqTrans (mul_zero _)
    exact (congrMul (.eqRefl _) (congrMul (congrMul gone (.eqRefl _)) (.eqRefl _))).eqTrans
      ((by ipra_ring : Δ ⊢[PRAAx] fact Z*(zero*quo (fact X) j*monus Z j) ≐ fact X*(zero*monus (Z*quo (fact Z) j) (fact Z))).eqTrans
        (congrMul (.eqRefl _) (congrMul gone.eqSymm (.eqRefl _))))
  · let Δ := (j ≐ succ (pred j)) :: Γ
    let qn := quo (fact Z) j
    let qX := quo (fact X) j
    let k := monus Z j
    have jp : Δ ⊢[PRAAx] j ≐ succ (pred j) := Prf.hyp0
    have a := quotient_from_factorial j Z jp hj.wk
    have b := quotient_from_factorial j X jp (le_trans hj.wk hnX.wk)
    have x : Δ ⊢[PRAAx] fact Z*qX ≐ fact X*qn :=
      (congrMul a (.eqRefl qX)).eqTrans ((by ipra_ring : Δ ⊢[PRAAx] (j*qn)*qX ≐ (j*qX)*qn).eqTrans
        (congrMul b.eqSymm (.eqRefl qn)))
    have cut : Δ ⊢[PRAAx] Z*qn ≐ fact Z+k*qn :=
      (congrMul (eq_add_of_le hj.wk) (.eqRefl qn)).eqTrans
        ((add_mul j k qn).eqTrans (congrAdd a.eqSymm (.eqRefl _)))
    have shave : Δ ⊢[PRAAx] monus (Z*qn) (fact Z) ≐ k*qn := Common.monus_of_eq cut
    exact (by unfold c; ipra_ring : Δ ⊢[PRAAx] fact Z*(c*k) ≐ (fact Z*qX)*(w*k)).eqTrans
      ((congrMul x (.eqRefl _)).eqTrans
        (((by ipra_ring : Δ ⊢[PRAAx] (fact X*qn)*(w*k) ≐ fact X*(w*(k*qn)))).eqTrans
          (congrMul (.eqRefl _) (congrMul (.eqRefl _) shave.eqSymm))))

/-- Each literal rational hinge cell and the usual integer-smoothed
cell differ by at most one original arithmetic coefficient after
clearing their common cutoff factors. -/
theorem integer_smoothing_cell_bounds (data : Data) (i j x : PTm n)
    (hS : Γ ⊢[PRAAx] le one (scalarAt data.grid.denominator x))
    (hi : Γ ⊢[PRAAx] le i (scalarAt data.horizon x))
    (hj : Γ ⊢[PRAAx] le j (rowCutoff data.grid i x)) :
    let n := rowCutoff data.grid i x
    let X := scalarAt (lastCutoff data.grid data.horizon) x
    let W := largePower data x
    let cell := inst3 (hingeMatrix (originalHinge data.grid data.horizon (hData data))) i j x
    let c := inst2 (arithmeticCoefficient (hData data)) j x
    let s := inst2 (smoothedBody (atCutoff data.arithmetic)) j (pairT n x)
    Γ ⊢[PRAAx] le ((fact X*W)*s) ((n*fact n)*cell) ⋏
      le ((n*fact n)*cell) ((fact X*W)*s+(fact n*W)*c) := by
  intro n X W cell c s
  let N := scalarAt data.horizon x
  let u := large data.grid x
  let v := small data.grid x
  let B := pw u i
  let H := pw v i
  let T := pw u (monus N i)
  let k := monus n j
  let g := monus B (j*H)
  let d := scalarAt data.arithmetic.twist x
  let q := scalarAt data.arithmetic.modulus x
  let M := scalarAt data.arithmetic.mesh x
  let F := fact (scalarAt data.arithmetic.horizon x)
  have raw : Γ ⊢[PRAAx] cell ≐ (c*T)*g := original_hinge_cell_readback data i j x
  have baseRead : W = pw u N := by
    simp only [W, largePower, u, large, N, PrimeRemainderGeometricHinge.primeHinge, scalarAt, pw,
      subst_ap2, PTm.subst_succ, PTm.subst_num]
  have wn : Γ ⊢[PRAAx] T*B ≐ W := by
    rw [baseRead]
    exact ((pw_add u (monus N i) i).eqSymm).eqTrans
      (congrAp2 powF ((add_comm (monus N i) i).eqTrans (eq_add_of_le hi).eqSymm) (.eqRefl u))
  have hH : Γ ⊢[PRAAx] le one H := pw_one_le (pw_one_le hS _) i
  have cut := cutoff_kernel_floor B H j hH hj
  have cap := row_cutoff_bounds data.grid data.horizon i x hS hi
  have readC : c = twistedResidue d q j*Lam wt j (pairT M F)*quo (fact X) j :=
    coefficient_at (hData data) j x
  have readS := smoothed_body_at_cutoff (Γ := Γ) data.arithmetic n j x
  have ratio : Γ ⊢[PRAAx] fact n*(c*k) ≐ fact X*s := by
    rw [readC]
    exact (normalizations_at_index d q M F X n j hj cap.andE₂).eqTrans
      (congrMul (.eqRefl _) readS.eqSymm)
  have scaled : Γ ⊢[PRAAx] ((n*fact n)*cell) ≐ ((fact n*c)*T)*(n*g) :=
    (congrMul (.eqRefl _) raw).eqTrans (by ipra_ring)
  have readBudget : Γ ⊢[PRAAx] ((fact n*c)*T)*(B*k) ≐ (fact X*W)*s := by
    have collect : Γ ⊢[PRAAx] ((fact n*c)*T)*(B*k) ≐ (T*B)*(fact n*(c*k)) := by ipra_ring
    exact collect.eqTrans ((congrMul wn ratio).eqTrans (by ipra_ring))
  have readError : Γ ⊢[PRAAx] ((fact n*c)*T)*B ≐ (fact n*W)*c :=
    (mul_assoc _ _ _).eqTrans ((congrMul (.eqRefl _) wn).eqTrans (by ipra_ring))
  have upper : Γ ⊢[PRAAx] ((fact n*c)*T)*(B*(k+one)) ≐ (fact X*W)*s+(fact n*W)*c :=
    (by ipra_ring : Γ ⊢[PRAAx] ((fact n*c)*T)*(B*(k+one)) ≐ ((fact n*c)*T)*(B*k)+((fact n*c)*T)*B).eqTrans
      (congrAdd readBudget readError)
  exact .andI (le_congr readBudget scaled.eqSymm (mul_le_mul_left ((fact n*c)*T) cut.andE₂.andE₁))
    (le_congr scaled.eqSymm upper (mul_le_mul_left ((fact n*c)*T) cut.andE₂.andE₂))

private theorem subst_rowCutoff {m : ℕ} (σ : Fin n → PTm m) (data : Data) (i x : PTm n) :
    Syn.subst σ (rowCutoff data.grid i x) = rowCutoff data.grid (Syn.subst σ i) (Syn.subst σ x) := by
  simp only [rowCutoff, small, large, pw, quo, subst_ap2, PTm.subst_num, PTm.subst_succ, subst_scalarAt]

/-- Compare the complete literal prime sum to the ordinary smoothed
sum at the integer floor. The only rounding term is the original
arithmetic mass restricted to that same prefix. -/
theorem integer_smoothing_sum_bounds (data : Data) (i x : PTm n)
    (hS : Γ ⊢[PRAAx] le one (scalarAt data.grid.denominator x))
    (hi : Γ ⊢[PRAAx] le i (scalarAt data.horizon x)) :
    let N := rowCutoff data.grid i x
    let X := scalarAt (lastCutoff data.grid data.horizon) x
    let W := largePower data x
    let Q := ap2 (sumF (arithmeticCoefficient (hData data))) (succ N) x
    let P := inst2 (CenteredGeometricPrimeSource.primeBody data) i x
    let S := integerSmoothed data i x
    Γ ⊢[PRAAx] le ((fact X*W)*S) ((N*fact N)*P) ⋏
      le ((N*fact N)*P) ((fact X*W)*S+(fact N*W)*Q) := by
  intro N X W Q P S
  let h := originalHinge data.grid data.horizon (hData data)
  let a := rowB (hingeMatrix h)
  let b := smoothedBody (atCutoff data.arithmetic)
  let c := arithmeticCoefficient (hData data)
  let K := succ N
  let y := pairT i x
  let z := pairT N x
  let L := fact X*W
  let R := N*fact N
  let E := fact N*W
  have pointwise : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift K) ⟶
    le (Syn.shift L*inst2 b (var 0) (Syn.shift z)) (Syn.shift R*inst2 a (var 0) (Syn.shift y)) ⋏
    le (Syn.shift R*inst2 a (var 0) (Syn.shift y))
      (Syn.shift L*inst2 b (var 0) (Syn.shift z)+Syn.shift E*inst2 c (var 0) (Syn.shift x))) := by
    ipra_enter [hj] with [hS,hi] using [K,N,L,R,E,X,W,y,z,largePower,subst_rowCutoff,subst_scalarAt,subst_pairT,
      fact, pw, subst_ap2, PTm.subst_zero, PTm.subst_succ]
    let j : PTm (n+1) := var 0
    let u := Syn.shift i
    let v := Syn.shift x
    let D := rowCutoff data.grid u v
    let Δ := lt j (succ D) :: Γ.map Fm.shift
    have bounds := integer_smoothing_cell_bounds data u j v hS hi (Common.le_of_lt_succ hj)
    have aRead : Δ ⊢[PRAAx] inst2 a j (pairT u v) ≐ inst3 (hingeMatrix h) u j v := by
      change Δ ⊢[PRAAx] inst2 (rowB (hingeMatrix h)) j (pairT u v) ≐ _
      rw [inst2_rowB]
      exact congrInst3 (hingeMatrix h) (fst_pair u v) (.eqRefl j) (snd_pair u v)
    have mulRead := congrMul (.eqRefl (D*fact D)) aRead
    exact .andI (le_congr (.eqRefl _) mulRead.eqSymm bounds.andE₁)
      (le_congr mulRead.eqSymm (.eqRefl _) bounds.andE₂)
  have comparisonLow := sum_scaled_le_weighted_pair (Γ := Γ) b a a L R zero z y y K (by
    refine .allI (.impI ?_)
    have atRow := (Prf.impE (Prf.allOpen pointwise).wk Prf.hyp0).andE₁
    have zeroTerm : lt (var 0) (Syn.shift K) :: Γ.map Fm.shift ⊢[PRAAx]
        Syn.shift R*inst2 a (var 0) (Syn.shift y) ≐
          Syn.shift R*inst2 a (var 0) (Syn.shift y)+Syn.shift zero*inst2 a (var 0) (Syn.shift y) := by
      simp only [Syn.shift, PTm.subst_zero]
      ipra_ring
    exact le_congr (.eqRefl _) zeroTerm atRow)
  have comparisonHigh := sum_scaled_le_weighted_pair (Γ := Γ) a b c R L E y z x K (by
    refine .allI (.impI ?_)
    exact (Prf.impE (Prf.allOpen pointwise).wk Prf.hyp0).andE₂)
  have cap := row_cutoff_bounds data.grid data.horizon i x hS hi
  have readP : Γ ⊢[PRAAx] P ≐ ap2 (sumF a) K y :=
    prime_body_prefix_sum data i K x (Order.succ_le_succ cap.andE₂) (original_hinge_zero_suffix data i x hS)
  have readS : Γ ⊢[PRAAx] S ≐ ap2 (sumF b) K z :=
    congrAp2 (sumF b) (congrSucc (at_cutoff_value data.arithmetic N x)) (.eqRefl z)
  have low : Γ ⊢[PRAAx] le (L*ap2 (sumF b) K z) (R*ap2 (sumF a) K y) :=
    le_congr (.eqRefl _) (by ipra_ring) comparisonLow
  exact .andI (le_congr (congrMul (.eqRefl L) readS.eqSymm) (congrMul (.eqRefl R) readP.eqSymm) low)
    (le_congr (congrMul (.eqRefl R) readP.eqSymm)
      (congrAdd (congrMul (.eqRefl L) readS.eqSymm) (.eqRefl _)) comparisonHigh)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderWindowIntegerSmoothing
