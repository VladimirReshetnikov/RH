import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.RightLine.PrincipalRightUnitArithmetic
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Taylor.PrincipalTaylorCommonRowError
import IPRADerivations.AnalyticNumberTheory.GRH.Euler.PrimePowers.RetainedVaryingEulerLogCutoff

/-! The actual principal Euler and Dirichlet prefixes at a variable
rational real part, with the exact finite convolution for every pair of
logarithmic orders. -/

set_option autoImplicit false
set_option maxHeartbeats 750000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRightVaryingConvolution

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA (shiftBody inst2_shiftBody)
open LeanProofs.IPRA.Signum (sg_zero sg_succ)
open LeanProofs.IPRA.Foundations.BoundedFormulas (at1 at1_subst)
open LeanProofs.IPRA.Foundations.BoundedSyntax (pack projections projections_pack subst_pack)
open GaussianRationalHorner (qmul qzero subst_qmul)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_left)
open GaussianRationalFiniteSum (sum subst_sum)
open GaussianDominantPairAlgebra (radiusPoint radius_congr)
open RetainedGaussianDirichletHyperbola (cell cellBody cell_body_at factorBody
  positive_divisor_row_of_zero_first divisor_convolution_as_hyperbola)
open RetainedPrimePowerConvolution (divisorBit subst_divisorBit)
open RetainedEulerWeightedProduct (logWeight subst_logWeight)
open RetainedVaryingEulerLogCutoff (weightedBody weighted_body_at orderData)
open GaussianRationalReciprocal (power)
open ComplexPhase (logSample)
open StandardGaussianFiniteFolds (naturalPoint)
open NonprincipalExponentCoefficient (subst_naturalPoint)
open PrincipalRightUnitArithmetic (unitDirichletRow subst_unitDirichletRow)
open PrincipalTaylorCommonHead (unitTable unit_table_at subst_unitTable)
open PrincipalTaylorCommonRowError (rawHead)
open CorrectedCharacterScheduledTail (body_at subst_tableData)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def data (q l K p a b u v den : PTm n) : PTm n := pack ![q,l,K,p,a,b,u,v,den]

ipra_subst data [subst_pack]

private def field (i : Fin 9) (x : PTm n) : PTm n := at1 (projections 9 i) x

private theorem subst_field {m : ℕ} (i : Fin 9) (σ : Fin n → PTm m) (x : PTm n) :
    Syn.subst σ (field i x) = field i (Syn.subst σ x) := at1_subst _ _ _

/-- The original principal unit mask, root weight and phase at the
variable rational real coordinate a/b. -/
def dirichletBody : PTm 2 :=
  let x := var 1
  unitDirichletRow (field 0 x) (field 2 x) (field 3 x) (var 0) (field 4 x)
    (field 5 x) (field 6 x) (field 7 x) (field 8 x)

theorem dirichlet_body_at (q l K p a b u v den t : PTm n) :
    Γ ⊢[PRAAx] inst2 dirichletBody t (data q l K p a b u v den) ≐
      unitDirichletRow q K p t a b u v den := by
  let xs : Fin 9 → PTm n := ![q,l,K,p,a,b,u,v,den]
  let x := data q l K p a b u v den
  have get (i : Fin 9) : Γ ⊢[PRAAx] field i x ≐ xs i := projections_pack xs i
  simp only [dirichletBody,inst2,subst_unitDirichletRow,subst_field,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  have read : Γ ⊢[PRAAx] unitDirichletRow (field 0 x) (field 2 x) (field 3 x) t
      (field 4 x) (field 5 x) (field 6 x) (field 7 x) (field 8 x) ≐
      unitDirichletRow (xs 0) (xs 2) (xs 3) t (xs 4) (xs 5) (xs 6) (xs 7) (xs 8) := by
    ipra_congr (unitDirichletRow (var 0) (var 1) (var 2) (var 3) (var 4)
      (var 5) (var 6) (var 7) (var 8) : PTm 9)
      with [get 0,get 2,get 3,.eqRefl _,get 4,get 5,get 6,get 7,get 8] using [subst_unitDirichletRow]
  simpa [xs] using read

def eulerBody : PTm 2 := qmul (logWeight (field 1 (var 1)) (var 0)) dirichletBody

theorem euler_body_at (q l K p a b u v den t : PTm n) :
    Γ ⊢[PRAAx] inst2 eulerBody t (data q l K p a b u v den) ≐
      qmul (logWeight l t) (unitDirichletRow q K p t a b u v den) := by
  let xs : Fin 9 → PTm n := ![q,l,K,p,a,b,u,v,den]
  let x := data q l K p a b u v den
  have hl : Γ ⊢[PRAAx] field 1 x ≐ l := projections_pack xs 1
  have read : Γ ⊢[PRAAx] logWeight (field 1 x) t ≐ logWeight l t := by
    ipra_congr (logWeight (var 0) (var 1) : PTm 2) with [hl,.eqRefl t] using [subst_logWeight]
  change Γ ⊢[PRAAx] inst2 eulerBody t x ≐ _
  simp only [eulerBody,inst2,subst_qmul,subst_logWeight,subst_field,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  exact qmul_congr read (dirichlet_body_at q l K p a b u v den t)

/-- Exact readback into the original raw principal Dirichlet prefix. -/
theorem dirichlet_prefix_eq (q l K p a b u v den X : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] sum (shiftBody dirichletBody) X (data q l K p a b u v den) ≐
      rawHead X q K p a b u v den := by
  unfold rawHead
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
  simp only [Syn.shift,subst_tableData,subst_unitTable,subst_data]
  rw [inst2_shiftBody]
  let sh (w : PTm n) := Syn.shift w
  let i : PTm (n+1) := var 0
  let Δ := lt i (sh X)::Γ.map Fm.shift
  have qPos := Common.pos_of_one_le ((Order.shift_one_le hq).wk (ψ := lt i (sh X)))
  have read := (body_at (Γ := Δ) (unitTable (sh q)) (sh q) (sh K) (sh p) (sh a) (sh b) (sh u) (sh v) (sh den) i).eqTrans
    (qmul_congr (unit_table_at (sh q) (succ i) qPos) (.eqRefl _))
  exact (dirichlet_body_at (Γ := Δ) (sh q) (sh l) (sh K) (sh p) (sh a) (sh b) (sh u) (sh v) (sh den)
    (succ i)).eqTrans read.eqSymm

/-- Use the same divisor bit as the principal arithmetic convolution.
It makes the zero divisor vanish even for an arbitrary weighted body. -/
def divisorRow (e f : PTm 2) (m d x : PTm n) : PTm n :=
  qmul (naturalPoint (divisorBit m d)) (qmul (inst2 e d x) (inst2 f (quo m d) x))

ipra_subst divisorRow [subst_divisorBit,subst_naturalPoint,subst_qmul,subst_inst2,subst_ap2]

def divisorBody (e f : PTm 2) : PTm 2 := divisorRow e f (fstT (var 1)) (var 0) (sndT (var 1))

theorem divisor_body_at (e f : PTm 2) (m d x : PTm n) :
    Γ ⊢[PRAAx] inst2 (divisorBody e f) d (pairT m x) ≐ divisorRow e f m d x := by
  simp only [divisorBody,inst2,subst_divisorRow,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_congr (divisorRow e f (var 0) (var 1) (var 2) : PTm 3)
    with [fst_pair m x,.eqRefl d,snd_pair m x] using [subst_divisorRow]

def convolution (e f : PTm 2) (m x : PTm n) : PTm n :=
  sum (divisorBody e f) (succ m) (pairT m x)

ipra_subst convolution [subst_sum,subst_pairT,PTm.subst_succ]

def convolutionBody (e f : PTm 2) : PTm 2 := convolution e f (succ (var 0)) (var 1)

theorem convolution_body_at (e f : PTm 2) (i x : PTm n) :
    inst2 (convolutionBody e f) i x = convolution e f (succ i) x := by
  simp only [convolutionBody,inst2,subst_convolution,PTm.subst_succ,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]

/-- Preserve exactly the positive hyperbolic cutoff of the two original
finite prefixes. This identity works at every pair of orders. -/
theorem convolution_as_hyperbola (e f : PTm 2) (X x : PTm n) :
    Γ ⊢[PRAAx] sum (convolutionBody e f) X x ≐ sum (factorBody e f) X (pairT X x) := by
  refine divisor_convolution_as_hyperbola e f (convolutionBody e f) X x (.allI (.impI ?_))
  let y := Syn.shift x
  let i : PTm (n+1) := var 0
  let Δ := lt i (Syn.shift X)::Γ.map Fm.shift
  let m := succ i
  let z := pairT m y
  have zeroBit : Δ ⊢[PRAAx] divisorBit m zero ≐ zero := mul_eq_zero_of_left sg_zero
  have zeroValue := (qmul_congr (radius_congr zeroBit (.eqRefl one)) (.eqRefl
    (qmul (inst2 e zero y) (inst2 f (quo m zero) y)))).eqTrans (qmul_zero_left _)
  have first := (divisor_body_at (Γ := Δ) e f m zero y).eqTrans zeroValue
  rw [convolution_body_at]
  exact (positive_divisor_row_of_zero_first e f (divisorBody e f) i y z first (.allI (.impI (by
    let sh (u : PTm (n+1)) := Syn.shift u
    let j : PTm (n+2) := var 0
    let Ξ := lt j (succ (sh i))::Δ.map Fm.shift
    let m' := succ (sh i)
    let d := succ j
    have mask : Ξ ⊢[PRAAx] divisorBit m' d ≐ eqb (rem m' d) zero :=
      (congrMul (sg_succ j) (.eqRefl _)).eqTrans (one_mul _)
    have eq : Ξ ⊢[PRAAx] divisorRow e f m' d (sh y) ≐ cell e f m' d (sh y) :=
      qmul_congr (radius_congr mask (.eqRefl one)) (.eqRefl _)
    simpa only [Ξ,j,z,d,m,m',sh,Syn.shift,subst_pairT,PTm.subst_succ,cell_body_at] using
      (divisor_body_at (Γ := Ξ) e f m' d (sh y)).eqTrans eq)))).eqSymm

abbrev eulerOrderBody : PTm 2 := weightedBody true eulerBody
abbrev dirichletOrderBody : PTm 2 := weightedBody false dirichletBody

theorem weighted_euler_body_at (q l K p a b u v den r s t : PTm n) :
    Γ ⊢[PRAAx] inst2 eulerOrderBody t (orderData l r s (data q l K p a b u v den)) ≐
      qmul (power (logSample l t) r) (qmul (logWeight l t) (unitDirichletRow q K p t a b u v den)) :=
  (weighted_body_at true eulerBody l r s _ t).eqTrans
    (qmul_congr (.eqRefl _) (euler_body_at q l K p a b u v den t))

theorem weighted_dirichlet_body_at (q l K p a b u v den r s t : PTm n) :
    Γ ⊢[PRAAx] inst2 dirichletOrderBody t (orderData l r s (data q l K p a b u v den)) ≐
      qmul (power (logSample l t) s) (unitDirichletRow q K p t a b u v den) :=
  (weighted_body_at false dirichletBody l r s _ t).eqTrans
    (qmul_congr (.eqRefl _) (dirichlet_body_at q l K p a b u v den t))

/-- Exact finite convolution of the original principal moment rows at
the common variable real part, with any two logarithmic orders. -/
theorem weighted_convolution_as_hyperbola (q l K p a b u v den r s X : PTm n) :
    let z := orderData l r s (data q l K p a b u v den)
    Γ ⊢[PRAAx] sum (convolutionBody eulerOrderBody dirichletOrderBody) X z ≐
      sum (factorBody eulerOrderBody dirichletOrderBody) X (pairT X z) :=
  convolution_as_hyperbola eulerOrderBody dirichletOrderBody _ _

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRightVaryingConvolution
