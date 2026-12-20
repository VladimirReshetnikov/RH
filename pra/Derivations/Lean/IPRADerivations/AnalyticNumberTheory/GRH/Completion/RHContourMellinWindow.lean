import IPRADerivations.Analysis.FiniteOperations.FiniteSums.GaussianPositiveRadiusFiniteSum
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourLaplaceWindow
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.WindowBridgeSum

/-! The fixed dyadic Mellin window. The prime prefix already carries
the factor 1/b, so the polynomial uses −s as its Laplace variable.
The barrier, logarithm and centre are sampled before choosing s.
A separate real sum allows a majorant for a signed initial segment. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 2000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourMellinWindow

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianRationalFiniteSum (sum sum_index_congr)
open GaussianRationalHorner (qadd qmul evaluate)
open GaussianRationalMetric (qsub bounded)
open GaussianPositiveRadiusFiniteSum (boundBy)
open GaussianRationalPolynomialExponential (scalarBody)
open GaussianRationalReciprocal (reciprocal qone)
open GaussianRationalSyntheticDivision (qmul_congr)
open PrimeRemainderDyadicLaplaceLogNode (logPoint)
open PrimeRemainderDyadicLaplaceQuadrature (Grid nodeNum nodeDen meshScale)
open PrimeRemainderPositiveLaplaceExponentialRepresentative (sample)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open WindowBridgeSum (prefixBody)

variable {n : ℕ} {Γ : List (Fm PTm n)} (g : Grid)

ipra_subst PrimeRemainderPositiveLaplaceExponentialRepresentative.sample
  [PrimeRemainderPositiveLaplaceExponentialRepresentative.data,
   PrimeRemainderPositiveLaplaceRationalExponential.subst_data]
ipra_subst PrimeRemainderDyadicLaplaceQuadrature.nodeDen [subst_scalarAt]
ipra_subst PrimeRemainderDyadicLaplaceQuadrature.nodeNum [subst_scalarAt]

def logNode (i x : PTm n) :=
  logPoint (nodeNum g i x) (nodeDen g x) (meshScale g x) (scalarAt g.source.horizon x)

def realKernel (i x p C E : PTm n) :=
  sample p (nodeNum g i x) (nodeDen g x) (two*C+one) (two*E)

def weight (i x p C E K κ f : PTm n) :=
  let bar := sample p (nodeNum g i x) (nodeDen g x) (monus E C) E
  let main := qadd (qadd (qmul K bar) (qmul (reciprocal f) (logNode g i x))) κ
  qsub (qmul (radiusPoint one (nodeDen g x)) main) (inst2 (prefixBody g) i x)

ipra_subst logNode [meshScale,subst_scalarAt,PrimeRemainderDyadicCutoffBound.meshFactor,
  logPoint,PrimeRemainderFractionalHarmonicLog.fractionalLog]
ipra_subst realKernel
ipra_subst weight

/-- A positive majorant and a numerical bound on each signed Mellin weight. -/
def weights (μ : PTm 2) (N x p C E K κ f W y : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift N) ⟶
    let w := weight g (var 0) (Syn.shift x) (Syn.shift p) (Syn.shift C) (Syn.shift E)
      (Syn.shift K) (Syn.shift κ) (Syn.shift f)
    boundBy w (inst2 μ (var 0) (Syn.shift y)) ⋏ bounded w (Syn.shift W) (nodeDen g (Syn.shift x)))

ipra_subst weights [Syn.shift_subst,Syn.subst_shift]

def scaleData (x p C E y : PTm n) := pairT (pairT x p) (pairT (pairT C E) y)
def data (x p C E K κ f : PTm n) := scaleData x p C E (pairT K (pairT κ f))

ipra_subst scaleData
ipra_subst data

def scaled (μ : PTm 2) : PTm 2 :=
  let a := fstT (var 1)
  let b := fstT (sndT (var 1))
  qmul (inst2 μ (var 0) (sndT (sndT (var 1))))
    (realKernel g (var 0) (fstT a) (sndT a) (fstT b) (sndT b))

def realSum (μ : PTm 2) (N x p C E y : PTm n) :=
  sum (scaled g μ) N (scaleData x p C E y)

ipra_subst realSum

theorem scaled_at (μ : PTm 2) (i x p C E y : PTm n) :
    Γ ⊢[PRAAx] inst2 (scaled g μ) i (scaleData x p C E y) ≐
      qmul (inst2 μ i y) (realKernel g i x p C E) := by
  change Γ ⊢[PRAAx] Syn.subst ![i,scaleData x p C E y] (scaled g μ) ≐ _
  simp only [scaled,scaleData,subst_realKernel,GaussianRationalHorner.subst_qmul,subst_inst2,
    subst_fstT,subst_sndT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_rw [fst_pair,snd_pair,fst_pair,snd_pair,fst_pair,snd_pair,fst_pair,snd_pair]

def weightBody : PTm 2 :=
  let a := fstT (var 1)
  let b := fstT (sndT (var 1))
  let c := sndT (sndT (var 1))
  weight g (var 0) (fstT a) (sndT a) (fstT b) (sndT b) (fstT c) (fstT (sndT c)) (sndT (sndT c))

def logBody : PTm 2 := logNode g (var 0) (fstT (fstT (var 1)))

theorem weight_at (i x p C E K κ f : PTm n) :
    Γ ⊢[PRAAx] inst2 (weightBody g) i (data x p C E K κ f) ≐ weight g i x p C E K κ f := by
  simp only [weightBody,data,scaleData,inst2,subst_weight,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_rw [fst_pair,snd_pair,fst_pair,snd_pair,fst_pair,snd_pair,fst_pair,snd_pair,
    fst_pair,snd_pair,fst_pair,snd_pair]

theorem log_at (i x p C E K κ f : PTm n) :
    Γ ⊢[PRAAx] inst2 (logBody g) i (data x p C E K κ f) ≐ logNode g i x := by
  simp only [logBody,data,scaleData,inst2,subst_logNode,subst_fstT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_rw [fst_pair,fst_pair]

def polynomial (d N x p C E K κ f r0 : PTm n) :=
  RHContourLaplaceWindow.polynomial (weightBody g) (logBody g) d N (data x p C E K κ f) (qsub r0 qone)

def body := RHContourLaplaceWindow.body (weightBody g) (logBody g)

def rowData (d x p C E K κ f r0 z : PTm n) :=
  RHContourLaplaceWindow.data d (data x p C E K κ f) (qsub r0 qone) z

def value (N d x p C E K κ f r0 z : PTm n) := sum (body g) N (rowData d x p C E K κ f r0 z)

ipra_subst polynomial
ipra_subst rowData
ipra_subst value

theorem polynomial_length (d N x p C E K κ f r0 : PTm n) :
    Γ ⊢[PRAAx] length (polynomial g d N x p C E K κ f r0) ≐ succ d :=
  RHContourLaplaceWindow.polynomial_length _ _ _ _ _ _

theorem evaluation (d N x p C E K κ f r0 z : PTm n) :
    Γ ⊢[PRAAx] evaluate (polynomial g d N x p C E K κ f r0) z ≐ value g N d x p C E K κ f r0 z :=
  RHContourLaplaceWindow.evaluation _ _ _ _ _ _ _

theorem row_at (i d x p C E K κ f r0 z : PTm n) :
    Γ ⊢[PRAAx] inst2 (body g) i (rowData d x p C E K κ f r0 z) ≐
      qmul (weight g i x p C E K κ f)
        (sum scalarBody (succ d) (qmul (qsub r0 z) (logNode g i x))) := by
  have arg : Γ ⊢[PRAAx] qsub qone (qsub z (qsub r0 qone)) ≐ qsub r0 z := by ipra_gauss_eq
  exact (RHContourLaplaceWindow.row_at (weightBody g) (logBody g) i d (data x p C E K κ f)
    (qsub r0 qone) z).eqTrans (qmul_congr (weight_at _ _ _ _ _ _ _ _ _)
      (sum_index_congr _ (.eqRefl _) (qmul_congr arg (log_at _ _ _ _ _ _ _ _ _))))

#print axioms scaled_at
#print axioms polynomial_length
#print axioms evaluation
#print axioms row_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourMellinWindow
