import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Mangoldt.HarmonicLambda
import IPRADerivations.AnalyticNumberTheory.PrimeNumberTheorem.Moduli.HarmonicChebyshev
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quadratic.QuadraticCharacter
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.SignedGammaWindowSelection

/-! Harmonic bounds for the nonnegative prime-remainder weights, at the
same mesh as the logarithm and with factorial reciprocal denominators. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderHarmonicBound

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Harmonic (S hB)
open LeanProofs.IPRA.AnalyticNumberTheory.HarmonicChebyshev (wt harmonic_lw S_mono psi_le)
open LeanProofs.IPRA.AnalyticNumberTheory.WeightedMangoldt (Lam Lw lamB)
open LeanProofs.IPRA.AnalyticNumberTheory.HarmonicLambda (AB Sw harmonic_sandwich)
open LeanProofs.IPRA.AnalyticNumberTheory.FactorialLambda (lw_fact_zero lw_fact_succ)
open LeanProofs.IPRA.Analysis.Products (fact)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The numerator of the harmonic logarithm at the mesh `M` and denominator `F`. -/
def logNum (M F N : PTm n) : PTm n := monus (S (M*N) F) (S M F)

private theorem subst_logNum {m : ℕ} (σ : Fin n → PTm m) (M F N : PTm n) :
    Syn.subst σ (logNum M F N) = logNum (Syn.subst σ M) (Syn.subst σ F) (Syn.subst σ N) := by
  simp only [logNum, PTm.subst_monus, subst_ap2, PTm.subst_mul]

private theorem factorial_weight_bound (N M L : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hM : Γ ⊢[PRAAx] le one M)
    (hL : Γ ⊢[PRAAx] le (M*N) L) :
    Γ ⊢[PRAAx] le (Lw wt (fact N) (pairT M (fact L))) (N*logNum M (fact L) N) := by
  let F := fact L
  let C := logNum M F N
  let P : Fm PTm (n+1) :=
    le (Lw wt (fact (var 0)) (pairT (Syn.shift M) (Syn.shift F))) (var 0*Syn.shift C)
  have hC : Γ ⊢[PRAAx] S M F+C ≐ S (M*N) F := by
    have h := mul_le_mul_left M hN
    have interval : Γ ⊢[PRAAx] le M (M*N) := le_congr (Common.mul_one_right M) (.eqRefl _) h
    exact (eq_add_of_le (S_mono F interval)).eqSymm
  have cap : Γ ⊢[PRAAx] P.subst (Syn.inst N) := by
    refine qfIndUpTo N (le_QF _ _) ?_ ?_
    · simp only [P, subst_le, subst_ap2, PTm.subst_succ, PTm.subst_zero, subst_pairT, PTm.subst_mul, Syn.subst_var,
        Syn.inst_zero, Syn.subst_inst_shift]
      exact le_congr (lw_fact_zero wt (pairT M F)).eqSymm (.eqRefl _) (zero_le _)
    · simp only [P, subst_le, subst_ap2, PTm.subst_succ, PTm.subst_zero, subst_pairT, PTm.subst_mul, Syn.subst_var,
        Syn.repl_zero, subst_repl_shift]
      refine .impI ?_
      let Δ := lt (var 0) (Syn.shift N) :: P :: Γ.map Fm.shift
      let m := succ (var (0 : Fin (n+1)))
      let M' := Syn.shift M
      let L' := Syn.shift L
      let N' := Syn.shift N
      let z := pairT M' (Syn.shift F)
      have hm : Δ ⊢[PRAAx] le m N' := Prf.hyp0
      have shiftedL : Δ ⊢[PRAAx] le (M'*N') L' := by
        simpa only [M',N',L',Syn.shift,PTm.subst_mul] using (Order.shift_le hL).wk.wk
      have mh := mul_le_mul_left M' hm
      have realBound := harmonic_lw (M := M') (L := L') (Common.one_le_succ (Γ := Δ) _)
        (Order.shift_one_le hM).wk.wk (le_trans mh shiftedL)
      have eq : Δ ⊢[PRAAx] S M' (fact L')+Syn.shift C ≐ S (M'*N') (fact L') := by
        simpa only [C,F,M',N',L',Syn.shift,PTm.subst_add,subst_ap2,PTm.subst_mul,PTm.subst_zero,subst_logNum] using
          (Order.shift_eq hC).wk.wk
      have row : Δ ⊢[PRAAx] le (Lw wt m z) (Syn.shift C) := by
        rw [show z = pairT M' (fact L') from congrArg (pairT M') (HarmonicLambda.shift_fact L)]
        have vs := le_trans realBound (S_mono (fact L') mh)
        exact le_of_add_le_add_right (le_congr (.eqRefl _) (eq.eqSymm.eqTrans (add_comm _ _)) vs)
      have ih : Δ ⊢[PRAAx] le (Lw wt (fact (var 0)) z) (var 0*Syn.shift C) := by
        simpa only [P,z,M',L',F,Syn.shift,subst_ap2,PTm.subst_zero] using
          (show Δ ⊢[PRAAx] P from Prf.hyp1)
      have sum := add_le_add₂ ih row
      change Δ ⊢[PRAAx] le (Lw wt (fact m) z) (m*Syn.shift C)
      exact le_congr (lw_fact_succ wt (var 0) z).eqSymm (succ_mul _ _).eqSymm sum
  simpa only [P,subst_le,subst_ap2,PTm.subst_succ,PTm.subst_zero,subst_pairT,PTm.subst_mul,Syn.subst_var,Syn.inst_zero,
    Syn.subst_inst_shift] using cap

/-- For the harmonic-logarithm Mangoldt weights, the reciprocal sum at
`N!` is at most the normalized harmonic logarithm of `N` plus four.
All logarithms here are finite harmonic sums. -/
theorem harmonic_mangoldt_le (N M L : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hM : Γ ⊢[PRAAx] le one M)
    (hL : Γ ⊢[PRAAx] le (M*N) L)
    (hCheb : Γ ⊢[PRAAx] le (M*pw two (two*(two*N))) L) :
    Γ ⊢[PRAAx] le (Sw wt N (pairT M (fact L)))
      (fact N*(logNum M (fact L) N+num 4*fact L)) := by
  let z := pairT M (fact L)
  have bound := (harmonic_sandwich (Γ := Γ) wt N z).andE₂
  have first := factorial_weight_bound N M L hN hM hL
  have second := psi_le (N := N) (M := M) (L := L) hM hCheb
  have add := mul_le_mul_left (fact N) (add_le_add₂ first second)
  exact mul_le_cancel_at (Common.pos_of_one_le hN)
    (le_trans bound (le_congr (.eqRefl _) (by ipra_ring) add))

open SignedGammaWindowSelection.Grid (scalarAt)

/-- The factor `1-χ_d(j)` on the residue class of one modulo `q`.
The two natural character columns are the existing quadratic encoding. -/
def twistedResidue (d q j : PTm n) : PTm n :=
  eqb (rem j q) (rem one q) * (monus one (inst2 quadP j d)+inst2 quadM j d)

/-- The restriction to one residue class preserves the quadratic twist bound. -/
theorem twisted_residue_le_two (d q j : PTm n) :
    Γ ⊢[PRAAx] le (twistedResidue d q j) two := by
  have positive : Γ ⊢[PRAAx] le (inst2 quadM j d) one :=
    le_trans (le_add_left _ _) (le_congr (qc_quad_split j d).eqSymm (.eqRefl _)
      (Common.eqb_le_one (gcd j d) one))
  have first : Γ ⊢[PRAAx] le (monus one (inst2 quadP j d)) one := Common.monus_le_self _ _
  have second := add_le_add₂ first positive
  exact le_congr (.eqRefl _) (by ipra_ring)
    (Common.mul_le_mul (Common.eqb_le_one (rem j q) (rem one q)) second)

/-- Primitive-recursive data shared by the summands for a single integer
cutoff. Each scalar term reads the same packed input. -/
structure SmoothingData where
  twist : PTm 1
  modulus : PTm 1
  cutoff : PTm 1
  mesh : PTm 1
  horizon : PTm 1

private def row (d q N M F j : PTm n) : PTm n :=
  twistedResidue d q j * Lam wt j (pairT M F) * monus (N*quo (fact N) j) (fact N)

/-- The summand of the weighted prime sum with the cutoff and the reciprocal
denominators cleared. Its two indices are the summation index and input. -/
def smoothedBody (data : SmoothingData) : PTm 2 :=
  row (scalarAt data.twist (var 1)) (scalarAt data.modulus (var 1)) (scalarAt data.cutoff (var 1))
    (scalarAt data.mesh (var 1)) (fact (scalarAt data.horizon (var 1))) (var 0)

/-- The smoothed prime remainder's nonnegative prime sum at integer
cutoff `N`, with common denominator `N*N!*L!`. -/
def smoothedNumerator (data : SmoothingData) (x : PTm n) : PTm n :=
  ap2 (sumF (smoothedBody data)) (succ (scalarAt data.cutoff x)) x

private theorem smoothedBody_at (data : SmoothingData) (i x : PTm n) :
    inst2 (smoothedBody data) i x =
      row (scalarAt data.twist x) (scalarAt data.modulus x) (scalarAt data.cutoff x)
        (scalarAt data.mesh x) (fact (scalarAt data.horizon x)) i := by
  change Syn.subst ![i, x] (smoothedBody data) = _
  simp only [smoothedBody, row, twistedResidue, subst_inst2, scalarAt,
    PTm.subst_mul, PTm.subst_monus, PTm.subst_add, subst_ap2, subst_eqb, subst_pairT,
    Syn.subst_var, Syn.subst_subst, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero,
    Matrix.cons_val_zero, Matrix.cons_val_one]

/-- Expose the usual smoothed summand on its exact local factorial
and harmonic denominator. -/
theorem smoothed_body_formula (data : SmoothingData) (j x : PTm n) :
    let N := scalarAt data.cutoff x
    let M := scalarAt data.mesh x
    let F := fact (scalarAt data.horizon x)
    inst2 (smoothedBody data) j x =
      twistedResidue (scalarAt data.twist x) (scalarAt data.modulus x) j*
        Lam wt j (pairT M F)*monus (N*quo (fact N) j) (fact N) := by
  intro N M F
  rw [smoothedBody_at]
  rfl

/-- The clipped smoothing factor is bounded by its first reciprocal
term. Together with the quadratic and progression bits this bounds
the actual row by twice the original harmonic Mangoldt row. -/
private theorem smoothed_row_le (d q N M F j : PTm n) :
    Γ ⊢[PRAAx] le (row d q N M F j) (two*N*inst2 (AB wt) j (pairT N (pairT M F))) := by
  let B := fact N
  have smooth : Γ ⊢[PRAAx] le (monus (N*quo B j) B) (N*quo B j) := Common.monus_le_self _ _
  have balance : Γ ⊢[PRAAx] (two*Lam wt j (pairT M F))*(N*quo B j) ≐
      (two*N)*(Lam wt j (pairT M F)*quo B j) := by ipra_ring
  have rhs := balance.eqTrans
    (congrMul (.eqRefl (two*N)) (HarmonicLambda.AB_at wt j N (pairT M F)).eqSymm)
  exact le_congr (.eqRefl _) rhs
    (Common.mul_le_mul (mul_le_mul_right (Lam wt j (pairT M F)) (twisted_residue_le_two d q j)) smooth)

/-- The actual finite numerator of the weighted smoothed prime sum
is bounded by twice the harmonic Mangoldt estimate at the same mesh. -/
theorem smoothed_numerator_le (data : SmoothingData) (x : PTm n)
    (hN : Γ ⊢[PRAAx] le one (scalarAt data.cutoff x))
    (hM : Γ ⊢[PRAAx] le one (scalarAt data.mesh x))
    (hL : Γ ⊢[PRAAx] le (scalarAt data.mesh x*scalarAt data.cutoff x) (scalarAt data.horizon x))
    (hCheb : Γ ⊢[PRAAx] le (scalarAt data.mesh x*pw two (two*(two*scalarAt data.cutoff x)))
      (scalarAt data.horizon x)) :
    let N := scalarAt data.cutoff x
    let M := scalarAt data.mesh x
    let F := fact (scalarAt data.horizon x)
    Γ ⊢[PRAAx] le (smoothedNumerator data x) (two*N*fact N*(logNum M F N+num 4*F)) := by
  intro N M F
  let z := pairT N (pairT M F)
  let a := two*N
  have summed := sum_scaled_le_weighted_pair (Γ := Γ) (smoothedBody data) (AB wt) (AB wt)
    one a zero x z z (succ N) (.allI (.impI (by
      have readback (s : PTm 1) : Syn.shift (scalarAt s x) = scalarAt s (Syn.shift x) := by
        simp only [scalarAt,Syn.shift,Syn.subst_subst]
      have factFShift : Syn.shift F = fact (scalarAt data.horizon (Syn.shift x)) := by
        simp only [F, Syn.shift, scalarAt, Syn.subst_subst, subst_ap2, ConciseIPRA.PTm.subst_zero]
      rw [smoothedBody_at, show Syn.shift z = pairT (Syn.shift N) (pairT (Syn.shift M) (Syn.shift F))
        by simp only [z,Syn.shift,subst_pairT]]
      have atRow := smoothed_row_le (Γ := lt (var 0) (Syn.shift (succ N)) :: Γ.map Fm.shift)
        (scalarAt data.twist (Syn.shift x)) (scalarAt data.modulus (Syn.shift x))
        (Syn.shift N) (Syn.shift M) (Syn.shift F) (var 0)
      rw [show Syn.shift N = scalarAt data.cutoff (Syn.shift x) from readback _,
        show Syn.shift M = scalarAt data.mesh (Syn.shift x) from readback _,factFShift] at atRow
      have ha : Syn.shift a = two*scalarAt data.cutoff (Syn.shift x) := by
        simp only [a,Syn.shift,PTm.subst_mul,two,one,ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero]
        exact congrArg (fun u => two*u) (readback _)
      rw [ha,show Syn.shift N = scalarAt data.cutoff (Syn.shift x) from readback _,
        show Syn.shift M = scalarAt data.mesh (Syn.shift x) from readback _,factFShift,
        show Syn.shift (one : PTm n) = one by simp [Syn.shift],
        show Syn.shift (zero : PTm n) = zero by simp [Syn.shift]]
      exact le_congr (one_mul _).eqSymm (by ipra_ring) atRow)))
  have mid : Γ ⊢[PRAAx] le (smoothedNumerator data x) (a*Sw wt N (pairT M F)) :=
    le_congr (one_mul _) (by ipra_ring) summed
  exact le_trans mid (le_congr (.eqRefl _) (by unfold a; ipra_ring)
    (mul_le_mul_left a (harmonic_mangoldt_le N M (scalarAt data.horizon x) hN hM hL hCheb)))

open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)

/-- The denominator for the centered remainder, including the totient in
the logarithm term. The supplied signed center has denominator `L!`. -/
def remainderDen (data : SmoothingData) (x : PTm n) : PTm n :=
  let N := scalarAt data.cutoff x
  phi (scalarAt data.modulus x)*N*fact N*fact (scalarAt data.horizon x)

/-- The nonnegative prime sum and the negative part of the center. -/
def remainderPos (data : SmoothingData) (x cneg : PTm n) : PTm n :=
  let N := scalarAt data.cutoff x
  let q := scalarAt data.modulus x
  phi q*(smoothedNumerator data x+N*fact N*cneg)

/-- The logarithm term and the positive part of the center. -/
def remainderNeg (data : SmoothingData) (x cpos : PTm n) : PTm n :=
  let N := scalarAt data.cutoff x
  let q := scalarAt data.modulus x
  let M := scalarAt data.mesh x
  let F := fact (scalarAt data.horizon x)
  N*fact N*(logNum M F N+phi q*cpos)

/-- The two signed numerators of the centered prime remainder satisfy
the linear growth bound after clearing the grid denominator `T`.
Here `v/T` bounds the finite harmonic logarithm of the cutoff. -/
theorem remainder_linear_growth (data : SmoothingData) (x cpos cneg C T v : PTm n)
    (hN : Γ ⊢[PRAAx] le one (scalarAt data.cutoff x))
    (hM : Γ ⊢[PRAAx] le one (scalarAt data.mesh x))
    (hL : Γ ⊢[PRAAx] le (scalarAt data.mesh x*scalarAt data.cutoff x) (scalarAt data.horizon x))
    (hCheb : Γ ⊢[PRAAx] le (scalarAt data.mesh x*pw two (two*(two*scalarAt data.cutoff x)))
      (scalarAt data.horizon x))
    (hPhi : Γ ⊢[PRAAx] le one (phi (scalarAt data.modulus x)))
    (hlog : Γ ⊢[PRAAx] le (T*logNum (scalarAt data.mesh x) (fact (scalarAt data.horizon x))
      (scalarAt data.cutoff x)) (v*fact (scalarAt data.horizon x)))
    (hcenter : Γ ⊢[PRAAx] le (cpos+cneg) (C*fact (scalarAt data.horizon x))) :
    let P := remainderPos data x cneg
    let M := remainderNeg data x cpos
    let W := remainderDen data x*((num 8+C)*(T+v))
    Γ ⊢[PRAAx] le (T*P) (T*M+W) ⋏ le (T*M) (T*P+W) := by
  intro P M W
  let N := scalarAt data.cutoff x
  let F := fact (scalarAt data.horizon x)
  let B := N*fact N
  let Q := phi (scalarAt data.modulus x)
  let D := remainderDen data x
  let L := logNum (scalarAt data.mesh x) F N
  have stem := smoothed_numerator_le data x hN hM hL hCheb
  have qp : Γ ⊢[PRAAx] le (T*Q*smoothedNumerator data x) (D*(two*v+num 8*T)) := by
    have expanded : Γ ⊢[PRAAx] le (T*Q*smoothedNumerator data x)
        (two*Q*B*(T*L)+D*(num 8*T)) :=
      le_congr (.eqRefl _) (by dsimp only [D,remainderDen,B,Q,N,F,L]; ipra_ring) (mul_le_mul_left (T*Q) stem)
    have paid := add_le_add_right (D*(num 8*T)) (mul_le_mul_left (two*Q*B) hlog)
    exact le_trans expanded (le_congr (.eqRefl _) (by dsimp only [D,remainderDen,Q,B,N,F]; ipra_ring) paid)
  have logPaid : Γ ⊢[PRAAx] le (T*B*L) (D*v) := by
    have head : Γ ⊢[PRAAx] le (T*B*L) (B*(T*L)) := le_congr (by ipra_ring) (.eqRefl _) (le_refl _)
    have low := mul_le_mul_right (B*(v*F)) hPhi
    exact le_trans head (le_trans (mul_le_mul_left B hlog)
      (le_congr (one_mul _) (by dsimp only [D,remainderDen,Q,B,N,F]; ipra_ring) low))
  have centerPart (c : PTm n) (hc : Γ ⊢[PRAAx] le c (cpos+cneg)) :
      Γ ⊢[PRAAx] le (T*Q*B*c) (D*(T*C)) := by
    exact le_congr (.eqRefl _) (by dsimp only [D,remainderDen,Q,B,N,F]; ipra_ring)
      (mul_le_mul_left (T*Q*B) (le_trans hc hcenter))
  have upper : Γ ⊢[PRAAx] le (T*P) (D*(two*v+num 8*T+T*C)) :=
    le_congr (by dsimp only [P,remainderPos,Q,B,N]; ipra_ring) (by ipra_ring)
      (add_le_add₂ qp (centerPart cneg (le_add_left _ _)))
  have lower : Γ ⊢[PRAAx] le (T*M) (D*(v+T*C)) :=
    le_congr (by dsimp only [M,remainderNeg,Q,B,N,F,L]; ipra_ring) (by ipra_ring)
      (add_le_add₂ logPaid (centerPart cpos (le_add_right _ _)))
  have upPay : Γ ⊢[PRAAx] le (D*(two*v+num 8*T+T*C)) W := by
    unfold W
    ipra_le 𝔞 D * (6+𝔞 C) * 𝔞 v
  have downPay : Γ ⊢[PRAAx] le (D*(v+T*C)) W := by
    unfold W
    ipra_le 𝔞 D * (8*𝔞 T+(7+𝔞 C)*𝔞 v)
  exact .andI (le_trans upper (le_trans upPay (le_add_left _ _)))
    (le_trans lower (le_trans downPay (le_add_left _ _)))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderHarmonicBound
