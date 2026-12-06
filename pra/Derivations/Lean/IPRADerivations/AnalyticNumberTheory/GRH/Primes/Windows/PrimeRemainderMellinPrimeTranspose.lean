import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderMellinPrimeRows
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderMellinHingeFold
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderDyadicLaplaceQuadrature
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.GaussianRationalFubini
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Mangoldt.FactorialLambda

/-! Switch the actual prime part of the original dyadic Mellin grid
from cutoff-first summation to the individual prime hinge panels. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option linter.unusedSimpArgs false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderMellinPrimeTranspose

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.WeightedMangoldt (Lam)
open LeanProofs.IPRA.AnalyticNumberTheory.HarmonicChebyshev (wt)
open GaussianCoefficientNameBounds (unit_positive)
open GaussianDominantPairAlgebra (radius_congr)
open GaussianEulerPowerIncrement (point)
open GaussianGammaEulerHeadShift (shifted)
open GaussianRationalFiniteSum (sum multiplyBody multiply_body_at sum_multiply sum_shift_first sum_canonical)
open GaussianRationalFubini (row column row_entry column_entry rowFirst columnFirst)
open GaussianRationalHorner (qmul qzero positive_product)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalSyntheticDivision (qmul_congr qadd_congr qzero_add)
open GaussianReciprocalHorner (qmul_associative)
open PrimeRemainderDyadicLaplaceQuadrature (Grid nodeNum nodeDen)
open PrimeRemainderDyadicCutoffBound (rightCutoff)
open PrimeRemainderGeometricHinge (arithmeticCoefficient)
open PrimeRemainderHarmonicBound (SmoothingData twistedResidue)
open PrimeRemainderMellinHinge (hingePanel)
open PrimeRemainderMellinHingeFold (hingeBody hingeFold hinge_body_at)
open PrimeRemainderMellinPrimeRows
  (primeRow sourceMass source_mass_positive normalizedBody normalized_body_at panelMass normalizedPrefix
    zero_radius original_prime_prefix split_prime_row)
open PrimeRemainderRationalCutoffMonotonicity (body body_at parameters)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem subst_scalarAt {m : ℕ} (σ : Fin n → PTm m) (p : PTm 1) (x : PTm n) :
    Syn.subst σ (scalarAt p x) = scalarAt p (Syn.subst σ x) := by
  simp only [scalarAt,Syn.subst_subst]

private theorem arithmetic_zero (s : SmoothingData) (x : PTm n) :
    Γ ⊢[PRAAx] inst2 (arithmeticCoefficient s) zero x ≐ zero := by
  let y := pairT (scalarAt s.mesh x) (fact (scalarAt s.horizon x))
  have h : Γ ⊢[PRAAx] Lam wt zero y ≐ zero := FactorialLambda.lam_zero wt y
  change Γ ⊢[PRAAx] Syn.subst ![zero,x] (arithmeticCoefficient s) ≐ zero
  simp only [arithmeticCoefficient,PTm.subst_mul,subst_scalarAt,subst_ap2,subst_pairT,subst_inst2,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,PTm.subst_succ,PTm.subst_zero]
  exact mul_eq_zero_of_left (mul_eq_zero_of_right h)

private theorem first_radius_zero (s : SmoothingData) (a b x : PTm n)
    (ha : Γ ⊢[PRAAx] le one a) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] inst2 (normalizedBody (body (arithmeticCoefficient s))) zero
        (pairT (parameters one a b x) (panelMass s a b x)) ≐ qzero := by
  let f := arithmeticCoefficient s
  let D := panelMass s a b x
  let X := parameters one a b x
  have hD : Γ ⊢[PRAAx] le one D := positive_product _ _ (positive_product _ _ (source_mass_positive s x) ha) hb
  have e : Γ ⊢[PRAAx] inst2 (body f) zero X ≐ zero :=
    (body_at f zero one a b x).eqTrans
      (mul_eq_zero_of_right (mul_eq_zero_of_left (arithmetic_zero s x)))
  exact (normalized_body_at (body f) X D zero).eqTrans
    ((radius_congr e (.eqRefl _)).eqTrans (zero_radius D hD))

def entry (g : Grid) (p z B : PTm 1) (i j x : PTm n) : PTm n :=
  qmul (primeRow g.source (succ j) x)
    (hingePanel (scalarAt p x) (scalarAt z x) (scalarAt B x) (succ j) (nodeNum g i x) (nodeDen g x))

def matrix (g : Grid) (p z B : PTm 1) : PTm 3 := entry g p z B (var 0) (var 1) (var 2)

theorem matrix_entry (g : Grid) (p z B : PTm 1) (i j x : PTm n) :
    inst3 (matrix g p z B) i j x = entry g p z B i j x := by
  simp [inst3,matrix,entry,primeRow,sourceMass,hingePanel,point,subst_scalarAt,nodeDen,nodeNum]

def nodePrime (g : Grid) (p z B : PTm 1) (i x : PTm n) : PTm n :=
  let a := nodeNum g i x
  let b := nodeDen g x
  qmul (point (scalarAt p x) (shifted (scalarAt z x) (scalarAt B x)) (scalarAt B x) a b)
    (normalizedPrefix g.source a b (rightCutoff a b) x)

/-- The row at an actual dyadic node is the original normalized
prime numerator multiplied by the sampled Mellin kernel. -/
theorem row_readback (g : Grid) (p z B : PTm 1) (i x : PTm n)
    (cover : Γ ⊢[PRAAx] le (rightCutoff (nodeNum g i x) (nodeDen g x)) (scalarAt g.source.cutoff x)) :
    Γ ⊢[PRAAx] row (matrix g p z B) i (scalarAt g.source.cutoff x) x ≐ nodePrime g p z B i x := by
  let N := scalarAt g.source.cutoff x
  let a := nodeNum g i x
  let b := nodeDen g x
  let v := point (scalarAt p x) (shifted (scalarAt z x) (scalarAt B x)) (scalarAt B x) a b
  let f := normalizedBody (body (arithmeticCoefficient g.source))
  let X := pairT (parameters one a b x) (panelMass g.source a b x)
  have hb : Γ ⊢[PRAAx] le one b := unit_positive _
  have ha : Γ ⊢[PRAAx] le one a := le_trans hb (le_add_right _ _)
  have rowEq : Γ ⊢[PRAAx] row (matrix g p z B) i N x ≐ sum (multiplyBody (shiftBody f)) N (pairT v X) := by
    apply GaussianRationalFiniteSum.sum_congr_bounded
    refine .allI (.impI ?_)
    let j : PTm (n+1) := var 0
    let y := Syn.shift x
    let t := Syn.shift i
    let A := Syn.shift a
    let D := Syn.shift b
    let V := Syn.shift v
    let E := Syn.shift X
    let Δ := lt j (Syn.shift N) :: Γ.map Fm.shift
    have hA : Δ ⊢[PRAAx] le one A := (Order.shift_one_le ha).wk
    have hD : Δ ⊢[PRAAx] le one D := (Order.shift_one_le hb).wk
    have shiftedIndex : Δ ⊢[PRAAx] le one (succ j) := Common.one_le_succ _
    have read := row_entry (Γ := Δ) (matrix g p z B) t j y
    rw [matrix_entry] at read
    have exactRow := split_prime_row (Γ := Δ) g.source A D (succ j) y hA hD shiftedIndex
    have kernel := (multiply_body_at (Γ := Δ) (shiftBody f) V j E)
    rw [inst2_shiftBody] at kernel
    have rowKernel : Δ ⊢[PRAAx] entry g p z B t j y ≐ qmul V (inst2 f (succ j) E) := by
      have h := (qmul_associative (Γ := Δ) (primeRow g.source (succ j) y)
        (GaussianDominantPairAlgebra.radiusPoint (monus A (D*succ j)) (A*succ j*D)) V).eqSymm.eqTrans
          ((qmul_commutative _ _).eqTrans (qmul_congr (.eqRefl _) exactRow.eqSymm))
      simpa [entry,hingePanel,A,D,V,E,a,b,v,X,Syn.shift,t,y,f,one,nodeNum,nodeDen,point,subst_scalarAt,panelMass,sourceMass] using h
    simpa [Δ,j,t,y,V,E,Syn.shift] using read.eqTrans (rowKernel.eqTrans kernel.eqSymm)
  have first := first_radius_zero (Γ := Γ) g.source a b x ha hb
  have cut := (sum_shift_first f N X).eqTrans
    ((qadd_congr first (.eqRefl _)).eqTrans (qzero_add _ (sum_canonical _ _ _)))
  exact rowEq.eqTrans ((sum_multiply _ _ _ _).eqTrans
    (qmul_congr (.eqRefl _) (cut.eqSymm.eqTrans (original_prime_prefix g.source a b x ha hb cover))))

/-- The same matrix column is an original prime-mass factor times the
literal finite hinge fold. -/
theorem column_readback (g : Grid) (p z B : PTm 1) (N j x : PTm n) :
    Γ ⊢[PRAAx] column (matrix g p z B) j N x ≐
      qmul (primeRow g.source (succ j) x)
        (hingeFold (scalarAt p x) (scalarAt z x) (scalarAt B x) (succ j) (nodeNum g zero x) (nodeDen g x) N) := by
  let a := nodeNum g zero x
  let b := nodeDen g x
  let m := succ j
  let U := primeRow g.source m x
  let X := pairT m (PrimeRemainderMellinPowerSum.data (scalarAt p x) (scalarAt z x) (scalarAt B x) a b)
  refine (show Γ ⊢[PRAAx] column (matrix g p z B) j N x ≐ sum (multiplyBody hingeBody) N (pairT U X) from ?_).eqTrans
    (sum_multiply _ _ _ _)
  apply GaussianRationalFiniteSum.sum_congr_bounded
  refine .allI (.impI ?_)
  let i : PTm (n+1) := var 0
  let y := Syn.shift x
  let J := Syn.shift j
  let P := scalarAt p y
  let Z := scalarAt z y
  let V := scalarAt B y
  let A := nodeNum g zero y
  let D := nodeDen g y
  let M := succ J
  let W := primeRow g.source M y
  let E := pairT M (PrimeRemainderMellinPowerSum.data P Z V A D)
  let Δ := lt i (Syn.shift N) :: Γ.map Fm.shift
  have read := column_entry (Γ := Δ) (matrix g p z B) i J y
  rw [matrix_entry] at read
  have atPanel : Δ ⊢[PRAAx] nodeNum g i y ≐ A+i := by dsimp only [nodeNum,A]; ipra_ring
  have slide : Δ ⊢[PRAAx] hingePanel P Z V M (nodeNum g i y) D ≐ hingePanel P Z V M (A+i) D := by
    ipra_congr (hingePanel (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6) with
      [.eqRefl P,.eqRefl Z,.eqRefl V,.eqRefl M,atPanel,.eqRefl D] using [hingePanel,point]
  have target := (multiply_body_at (Γ := Δ) hingeBody W i E).eqTrans
    (qmul_congr (.eqRefl _) (hinge_body_at P Z V M A D i))
  have eq := read.eqTrans ((qmul_congr (.eqRefl W) slide).eqTrans target.eqSymm)
  simpa [Δ,i,y,J,P,Z,V,A,D,M,W,E,U,X,a,b,m,entry,primeRow,sourceMass,Syn.shift,nodeNum,nodeDen,subst_scalarAt] using eq

def nodeBody (g : Grid) (p z B : PTm 1) : PTm 2 :=
  nodePrime g p z B (var 0) (var 1)

theorem node_body_at (g : Grid) (p z B : PTm 1) (i x : PTm n) :
    inst2 (nodeBody g p z B) i x = nodePrime g p z B i x := by
  simp [inst2,nodeBody,nodePrime,nodeNum,nodeDen,normalizedPrefix,
    PrimeRemainderRationalCutoffMonotonicity.numerator,panelMass,sourceMass,point,
    PrimeRemainderDyadicCutoffBound.rightCutoff,subst_scalarAt]

def covers (g : Grid) (N x : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift N) ⟶
    le (rightCutoff (nodeNum g (var 0) (Syn.shift x)) (nodeDen g (Syn.shift x)))
      (scalarAt g.source.cutoff (Syn.shift x)))

/-- The actual cutoff-first prime quadrature now equals the switched
columns of the same finite matrix. -/
theorem prime_quadrature_transposed (g : Grid) (p z B : PTm 1) (N x : PTm n)
    (h : Γ ⊢[PRAAx] covers g N x) :
    Γ ⊢[PRAAx] sum (nodeBody g p z B) N x ≐ columnFirst (matrix g p z B) N (scalarAt g.source.cutoff x) x := by
  let M := matrix g p z B
  let Z := scalarAt g.source.cutoff x
  refine (show Γ ⊢[PRAAx] sum (nodeBody g p z B) N x ≐ rowFirst M N Z x from ?_).eqTrans (GaussianRationalFubini.fubini M N Z x)
  apply GaussianRationalFiniteSum.sum_congr_bounded
  refine .allI (.impI ?_)
  let i : PTm (n+1) := var 0
  let y := Syn.shift x
  let Δ := lt i (Syn.shift N) :: Γ.map Fm.shift
  have cov : Δ ⊢[PRAAx] le (rightCutoff (nodeNum g i y) (nodeDen g y)) (scalarAt g.source.cutoff y) :=
    h.allOpen.wk.impE Prf.hyp0
  have e := (GaussianRationalFubini.row_sum_at (Γ := Δ) M i (scalarAt g.source.cutoff y) y).eqTrans
    (row_readback g p z B i y cov)
  simpa only [node_body_at,Δ,M,Z,i,y,Syn.shift,subst_pairT,subst_scalarAt] using e.eqSymm

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderMellinPrimeTranspose
