import IPRADerivations.AnalyticNumberTheory.GRH.Completion.NodeCoefficientsPrefix
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalGainClassSmooth

/-! Transfer the three canonical smoothed sums at independent
harmonic log clocks without changing their cutoffs or quadratic rows. -/

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSmoothedMesh

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.HarmonicChebyshev (wt)
open LeanProofs.IPRA.AnalyticNumberTheory.WeightedMangoldt (Lam lamB)
open LeanProofs.IPRA.AnalyticNumberTheory.FactorialLambda (lam_zero)
open LeanProofs.IPRA.Signum (sg sg_zero sg_succ)
open LeanProofs.IPRA.SumTactics (sum_const_of)
open NodeCoefficientsMesh (meshError)
open PrimeRemainderHarmonicBound
  (SmoothingData smoothedBody smoothedNumerator smoothed_body_formula twistedResidue twisted_residue_le_two)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def withMesh (s : SmoothingData) (M L : PTm 1) : SmoothingData := { s with mesh := M, horizon := L }

private def kernel (d q N j : PTm n) :=
  twistedResidue d q j*monus (N*quo (fact N) j) (fact N)

ipra_subst kernel [twistedResidue,subst_inst2,subst_eqb,fact,quo,rem,subst_ap2]

def errorBody (s : SmoothingData) : PTm 2 :=
  sg (var 0)*kernel (scalarAt s.twist (var 1)) (scalarAt s.modulus (var 1)) (scalarAt s.cutoff (var 1)) (var 0)

theorem error_at (s : SmoothingData) (j y : PTm n) :
    inst2 (errorBody s) j y =
      sg j*kernel (scalarAt s.twist y) (scalarAt s.modulus y) (scalarAt s.cutoff y) j := by
  simp only [errorBody,inst2,PTm.subst_mul,sg,PTm.subst_monus,PTm.subst_succ,PTm.subst_zero,subst_kernel,subst_scalarAt,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]

private theorem subst_meshError {m : ℕ} (σ : Fin n → PTm m) (A B F G N : PTm n) :
    Syn.subst σ (meshError A B F G N) =
      meshError (Syn.subst σ A) (Syn.subst σ B) (Syn.subst σ F) (Syn.subst σ G) (Syn.subst σ N) := by
  simp only [meshError,PTm.subst_mul,PTm.subst_add]

private theorem row (s : SmoothingData) (M L : PTm 1) (j y : PTm n)
    (hM : Γ ⊢[PRAAx] le one (scalarAt s.mesh y)) (hM' : Γ ⊢[PRAAx] le one (scalarAt M y))
    (inside : Γ ⊢[PRAAx] le j (scalarAt s.cutoff y)) :
    let N := scalarAt s.cutoff y
    let a := scalarAt s.mesh y
    let b := scalarAt M y
    let F := fact (scalarAt s.horizon y)
    let G := fact (scalarAt L y)
    let E := meshError a b F G N
    Γ ⊢[PRAAx] le ((a*b*G)*inst2 (smoothedBody s) j y)
      ((a*b*F)*inst2 (smoothedBody (withMesh s M L)) j y+E*inst2 (errorBody s) j y) := by
  intro N a b F G E
  rw [smoothed_body_formula,smoothed_body_formula,error_at]
  let d := scalarAt s.twist y
  let q := scalarAt s.modulus y
  let c := kernel d q N j
  let X := Lam wt j (pairT a F)
  let Y := Lam wt j (pairT b G)
  let H := scalarAt s.horizon y
  let L' := scalarAt L y
  have atLeft : Γ ⊢[PRAAx] a*b*G*
      (twistedResidue d q j*X*monus (N*quo (fact N) j) (fact N)) ≐ (a*b*(X*G))*c := by
    dsimp only [c,kernel]
    ipra_ring
  have atRight : Γ ⊢[PRAAx] a*b*F*
      (twistedResidue d q j*Y*monus (N*quo (fact N) j) (fact N)) ≐ (a*b*(Y*F))*c := by
    dsimp only [c,kernel]
    ipra_ring
  ipra_rw [atLeft,atRight]
  refine .orE (zero_or_succ j) ?_ ?_
  · ipra_branch atZero
    have observed := congrAp2 (sumF (lamB wt)) (congrSucc atZero) (congrPairT atZero (.eqRefl (pairT a F)))
    have off : (j ≐ zero)::Γ ⊢[PRAAx] X ≐ zero := observed.eqTrans (lam_zero wt (pairT a F))
    exact le_congr (by ipra_rw [off]; ipra_ring) (.eqRefl _) (zero_le _)
  · ipra_branch positive with [inside,hM,hM']
    have bit := (Common.congrSg positive).eqTrans (sg_succ (pred j))
    have cmp := (NodeCoefficientsPrefix.lam_close a b H L' j N hM hM' inside).andE₁
    ipra_rw [bit,one_mul]
    exact le_congr (.eqRefl _) (by ipra_ring) (mul_le_mul_right c cmp)

/-- The comparison of complete native smoothed numerators pays the
finite unweighted smoothing kernel at the identical cutoff. -/
theorem numerator_le (s : SmoothingData) (M L : PTm 1) (y : PTm n)
    (hM : Γ ⊢[PRAAx] le one (scalarAt s.mesh y)) (hM' : Γ ⊢[PRAAx] le one (scalarAt M y)) :
    let N := scalarAt s.cutoff y
    let a := scalarAt s.mesh y
    let b := scalarAt M y
    let F := fact (scalarAt s.horizon y)
    let G := fact (scalarAt L y)
    let E := meshError a b F G N
    Γ ⊢[PRAAx] le ((a*b*G)*smoothedNumerator s y)
      ((a*b*F)*smoothedNumerator (withMesh s M L) y+E*ap2 (sumF (errorBody s)) (succ N) y) := by
  intro N a b F G E
  unfold smoothedNumerator
  refine sum_scaled_le_weighted_pair _ _ _ _ _ _ _ _ _ _ ?_
  ipra_enter [inside] with [hM,hM'] using [N,a,b,F,G,E,subst_scalarAt,fact,subst_ap2,subst_meshError]
  exact row s M L (var 0) (Syn.shift y) hM hM' (Common.le_of_lt_succ inside)

private theorem error_row_le (s : SmoothingData) (j y : PTm n) :
    let N := scalarAt s.cutoff y
    Γ ⊢[PRAAx] le (inst2 (errorBody s) j y) (two*N*fact N) := by
  intro N
  rw [error_at]
  refine .orE (zero_or_succ j) ?_ ?_
  · ipra_branch atZero
    have maskOff := (Common.congrSg atZero).eqTrans sg_zero
    exact le_congr (mul_eq_zero_of_left maskOff).eqSymm (.eqRefl _) (zero_le _)
  · ipra_branch positive
    have maskOn := (Common.congrSg positive).eqTrans (sg_succ (pred j))
    have reciprocal := Division.quo_le_self (x := fact N) positive
    have smoothing := le_trans (Common.monus_le_self (N*quo (fact N) j) (fact N))
      (mul_le_mul_left N reciprocal)
    ipra_rw [maskOn,one_mul]
    unfold kernel
    exact le_congr (.eqRefl _) (by ipra_ring)
      (Common.mul_le_mul (twisted_residue_le_two (scalarAt s.twist y) (scalarAt s.modulus y) j) smoothing)

/-- The unweighted error sum costs at most twice the cutoff per row
on the common reciprocal factorial scale. -/
theorem error_mass_le (s : SmoothingData) (y : PTm n) :
    let N := scalarAt s.cutoff y
    Γ ⊢[PRAAx] le (ap2 (sumF (errorBody s)) (succ N) y) (succ N*(two*N*fact N)) := by
  intro N
  let C := two*N*fact N
  let constant : PTm 2 := var 1
  have bound := sum_le_params (Γ := Γ) (errorBody s) constant y C (succ N) (by
    ipra_enter [_inside] using [N,C,subst_scalarAt,fact,subst_ap2]
    simpa only [constant,inst2,Syn.subst_var,Matrix.cons_val_one,Matrix.cons_val_zero,Matrix.head_cons,Syn.shift,fact,two,one] using
      (error_row_le s (var 0) (Syn.shift y)))
  have fold := sum_const_of (Γ := Γ) constant (succ N) C C (by
    ipra_enter [_inside]
    exact .eqRefl _)
  exact le_congr (.eqRefl _) fold bound

/-- On enlarged meshes, the normalized smoothed sum changes by at
most eight times the number of rows divided by the comparison clock. -/
theorem paid (s : SmoothingData) (M L : PTm 1) (y V : PTm n)
    (hM : Γ ⊢[PRAAx] le one (scalarAt s.mesh y)) (hM' : Γ ⊢[PRAAx] le one (scalarAt M y))
    (vM : Γ ⊢[PRAAx] le V (scalarAt s.mesh y)) (vM' : Γ ⊢[PRAAx] le V (scalarAt M y))
    (fac : Γ ⊢[PRAAx] le (succ (scalarAt s.cutoff y)*scalarAt s.mesh y*V) (fact (scalarAt s.horizon y)))
    (fac' : Γ ⊢[PRAAx] le (succ (scalarAt s.cutoff y)*scalarAt M y*V) (fact (scalarAt L y))) :
    let N := scalarAt s.cutoff y
    let F := fact (scalarAt s.horizon y)
    let G := fact (scalarAt L y)
    Γ ⊢[PRAAx] le ((V*G)*smoothedNumerator s y)
      ((V*F)*smoothedNumerator (withMesh s M L) y+num 8*(F*G)*(succ N*(N*fact N))) := by
  intro N F G
  let a := scalarAt s.mesh y
  let b := scalarAt M y
  let E := meshError a b F G N
  let P := ap2 (sumF (errorBody s)) (succ N) y
  have cap₁ : Γ ⊢[PRAAx] le (V*(b*N+b)) G := le_congr (by ipra_ring) (.eqRefl _) fac'
  have cap₂ : Γ ⊢[PRAAx] le (V*(a*N+a)) F := le_congr (by ipra_ring) (.eqRefl _) fac
  have pay : Γ ⊢[PRAAx] le (V*E) (num 4*(a*b)*(F*G)) := by
    ipra_le! with [mul_le_mul_right (a*b*F) cap₁,mul_le_mul_right (a*b*G) cap₂,
      mul_le_mul_right (a*F*G) vM',mul_le_mul_right (b*F*G) vM] using [E,meshError]
  have mass : Γ ⊢[PRAAx] le P (succ N*(two*N*fact N)) := error_mass_le s y
  have cmp := numerator_le s M L y hM hM'
  apply Common.mul_cancel_le (c := a*b) (Common.one_le_mul _ _ hM hM')
  ipra_le! with [mul_le_mul_left V cmp,Common.mul_le_mul pay mass]

#print axioms paid
#print axioms error_mass_le
#print axioms numerator_le

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSmoothedMesh
